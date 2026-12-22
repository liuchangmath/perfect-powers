import CyclotomicForms.Section2.Applications
import CyclotomicForms.Section9.ComplexCover
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Section 9. The four conjugate triples as an algebraic envelope

We take one pair of square roots for each primitive fifth root. Every
embedding permutes these roots of unity and preserves the two squares.
Changing the signs of the two square roots either fixes or inverts the
ratio, so at most eight ratios are needed.
-/

namespace CyclotomicForms.Section9

open OAI.NumberTheory.Beal.Cyclic Real Section2
open scoped Classical

noncomputable section

variable {X y z : ℤ} {q ε : ℕ} {w t : Qbar}

private def fifthU (X y : ℤ) (ε : ℕ) (t : Qbar) : Qbar :=
  -(t * (1 + t) * ((X : Qbar) + y * t^2) / (1 - t)^ε)

private def fifthV (X y : ℤ) (ε : ℕ) (t : Qbar) : Qbar :=
  -t * ((X : Qbar) + y * t^3) / (1 - t)^ε

private def theta (w : Qbar) (i : Fin 4) : Qbar := w ^ (i.val + 1)

private theorem theta_primitive (hw : IsPrimitiveRoot w 5) (i : Fin 4) :
    IsPrimitiveRoot (theta w i) 5 :=
  hw.pow_of_coprime _ (by fin_cases i <;> decide)

private theorem fifth_nz (hs : IsSolution 5 X y z ε q) (ht : t^5 = 1) :
    (X : Qbar) + y * t ≠ 0 := by
  have h : X^5 + y^5 ≠ 0 := by
    rw [← add_mul_F hs.hodd, hs.heq]
    exact mul_ne_zero hs.add_ne_zero (mul_ne_zero
      (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hs.z_ne_zero))
  have hu : (X : Qbar)^5 + (y : Qbar)^5 ≠ 0 := by exact_mod_cast h
  intro he
  apply hu
  have he' : (X : Qbar) = -(y * t) := eq_neg_of_add_eq_zero_left he
  rw [he', (by decide : Odd 5).neg_pow, mul_pow, ht, mul_one, neg_add_cancel]

private theorem good_quotient {u v : Qbar} (hs : IsSolution 5 X y z ε q)
    (ht : IsPrimitiveRoot t 5) (hu : u^2 = fifthU X y ε t) (hv : v^2 = fifthV X y ε t) :
    (v + u) / (v - u) ≠ 0 ∧ (v + u) / (v - u) ≠ 1 ∧ (v + u) / (v - u) ≠ -1 := by
  have ht0 : t ≠ 0 := ht.ne_zero (by decide)
  have hplus : 1 + t ≠ 0 := by
    intro h
    have he : t = -1 := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    have ht5 := ht.pow_eq_one
    rw [he] at ht5
    norm_num at ht5
  have hd : (1 - t)^ε ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (ht.ne_one (by decide)).symm)
  have hn (j : ℕ) : (X : Qbar) + y * t^j ≠ 0 :=
    fifth_nz hs (by rw [← pow_mul, Nat.mul_comm, pow_mul, ht.pow_eq_one, one_pow])
  have hu0 : u ≠ 0 := by
    have hne : u^2 ≠ 0 := by
      rw [hu, fifthU]
      exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero ht0 hplus) (hn 2)) hd)
    exact fun he => hne (by simp [he])
  have hv0 : v ≠ 0 := by
    have hne : v^2 ≠ 0 := by
      rw [hv, fifthV]
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht0) (hn 3)) hd
    exact fun he => hne (by simp [he])
  have hprod : (v + u) * (v - u) =
      t^2 * ((X : Qbar) + y * t) / (1 - t)^ε := by
    rw [← sq_sub_sq, hu, hv, fifthU, fifthV]
    simp only [div_eq_mul_inv]
    ring
  have hp : (v + u) * (v - u) ≠ 0 := by
    rw [hprod]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ ht0) (fifth_nz hs ht.pow_eq_one)) hd
  have hb := right_ne_zero_of_mul hp
  refine ⟨div_ne_zero (left_ne_zero_of_mul hp) hb, fun he => hu0 ?_, fun he => hv0 ?_⟩
  · have hh := (div_eq_one_iff_eq hb).mp he
    linear_combination hh / 2
  · have hh := (div_eq_iff hb).mp he
    linear_combination hh / 2

private def ratios (u v : Fin 4 → Qbar) (i : Fin 4) : Qbar :=
  (v i + u i) / (v i - u i)

private def ratioSet (r : Fin 4 → Qbar) : Finset Qbar :=
  Finset.univ.image r ∪ Finset.univ.image (fun i => (r i)⁻¹)

private theorem ratioSet_card (r : Fin 4 → Qbar) : (ratioSet r).card ≤ 8 := by
  apply (Finset.card_union_le _ _).trans
  exact (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by simp)

private theorem ratio_mem (r : Fin 4 → Qbar) (i : Fin 4) : r i ∈ ratioSet r :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ _))

private theorem mem_ratioSet {r : Fin 4 → Qbar} {a : Qbar} (ha : a ∈ ratioSet r) :
    (∃ i, r i = a) ∨ (∃ i, (r i)⁻¹ = a) := by
  simpa [ratioSet] using ha

private theorem inv_mem {r : Fin 4 → Qbar} {a : Qbar} (ha : a ∈ ratioSet r) :
    a⁻¹ ∈ ratioSet r := by
  rcases mem_ratioSet ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => (r j)⁻¹)
      (Finset.mem_univ i))
  · rw [inv_inv]
    exact ratio_mem r i

private theorem ratioSet_good {r : Fin 4 → Qbar}
    (h : ∀ i, r i ≠ 0 ∧ r i ≠ 1 ∧ r i ≠ -1) :
    ∀ a ∈ ratioSet r, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 := by
  intro a ha
  rcases mem_ratioSet ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact h i
  refine ⟨inv_ne_zero (h i).1, fun he => (h i).2.1 ?_, fun he => (h i).2.2 ?_⟩
  · simpa using congrArg Inv.inv he
  · simpa using congrArg Inv.inv he


private theorem ratioSet_stable {u v : Fin 4 → Qbar} (hw : IsPrimitiveRoot w 5)
    (hu : ∀ i, (u i)^2 = fifthU X y ε (theta w i))
    (hv : ∀ i, (v i)^2 = fifthV X y ε (theta w i)) (w₀ : Qbar) :
    inverseStable w₀ (ratioSet (ratios u v)) := by
  intro a ha σ
  have hmem (i : Fin 4) : σ (ratios u v i) ∈ ratioSet (ratios u v) := by
    have hσ : IsPrimitiveRoot (σ (theta w i)) 5 :=
      (theta_primitive hw i).map_of_injective σ.injective
    obtain ⟨n, hn, he⟩ := hw.eq_pow_of_pow_eq_one hσ.pow_eq_one
    have hn0 : n ≠ 0 := by
      intro h
      apply hσ.ne_one (by decide)
      rw [← he, h, pow_zero]
    let j : Fin 4 := ⟨n - 1, by omega⟩
    have hθ : σ (theta w i) = theta w j := by
      change σ (theta w i) = w ^ (n - 1 + 1)
      rw [show n - 1 + 1 = n by omega]
      exact he.symm
    have hu' : (σ (u i))^2 = (u j)^2 := by
      rw [← map_pow, hu i, hu j]
      simp only [fifthU, map_neg, map_div₀, map_mul, map_add, map_sub, map_one, map_pow,
        map_intCast, hθ]
    have hv' : (σ (v i))^2 = (v j)^2 := by
      rw [← map_pow, hv i, hv j]
      simp only [fifthV, map_neg, map_div₀, map_mul, map_add, map_sub, map_one, map_pow,
        map_intCast, hθ]
    have hr : σ (ratios u v i) = ratios u v j ∨ σ (ratios u v i) = (ratios u v j)⁻¹ := by
      simp only [ratios, map_div₀, map_add, map_sub, inv_div]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv' with h₁ | h₁ <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu' with h₂ | h₂ <;> rw [h₁, h₂]
      · exact .inl rfl
      · exact .inr (by rw [sub_neg_eq_add, sub_eq_add_neg])
      · right
        rw [show -v j + u j = -(v j - u j) by ring, show -v j - u j = -(v j + u j) by ring,
          neg_div_neg_eq]
      · left
        rw [show -v j + -u j = -(v j + u j) by ring,
          show -v j - -u j = -(v j - u j) by ring, neg_div_neg_eq]
    rcases hr with hr | hr <;> rw [hr]
    · exact ratio_mem _ _
    · exact inv_mem (ratio_mem _ _)
  have hs : σ a ∈ ratioSet (ratios u v) := by
    rcases mem_ratioSet ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hmem i
    · rw [map_inv₀]
      exact inv_mem (hmem i)
  exact ⟨fun _ => hs, fun _ => inv_mem hs⟩

private theorem arch_ratio {u v : Qbar} (hy : |y| < X) (ht : IsPrimitiveRoot t 5)
    (hu : u^2 = fifthU X y ε t) (hv : v^2 = fifthV X y ε t) (σ : Qbar →+* ℂ) :
    log (‖σ (v + u)‖ ^ ((2 : ℝ) / Shape.hex.n) + ‖σ (v - u)‖ ^ ((2 : ℝ) / Shape.hex.n)) ≤
      max 9 (log 2 + (log (31 / 10) + log X) / 3) := by
  rw [map_add, map_sub, show (Shape.hex.n : ℝ) = 3 by norm_num [Shape.n]]
  refine (arch_fifth (u := σ u) (v := σ v) (ε := ε) hy (ht.map_of_injective σ.injective)
    ?_ ?_).trans (le_max_right ..)
  · rw [← map_pow, hu]
    simp only [fifthU, map_neg, map_div₀, map_mul, map_add, map_sub, map_one, map_pow, map_intCast]
  · rw [← map_pow, hv]
    simp only [fifthV, map_neg, map_div₀, map_mul, map_add, map_sub, map_one, map_pow, map_intCast]

/-- The four conjugates and their reciprocal ratios give the eight-element bound.
All finite-place information is isolated in the hypothesis on the chosen square roots. -/
theorem fifth_envelope {X y z : ℤ} {q ε : ℕ} {G : ℕ → ℝ}
    (hs : IsSolution 5 X y z ε q) (hy : |y| < X)
    (hfin : ∀ (w : Qbar) (u v : Fin 4 → Qbar), IsPrimitiveRoot w 5 →
      (∀ i, let t := w ^ (i.val+1);
            (u i)^2 = -(t * (1+t) * ((X:Qbar)+y*t^2) / (1-t)^ε)) →
      (∀ i, let t := w ^ (i.val+1);
            (v i)^2 = -t * ((X:Qbar)+y*t^3) / (1-t)^ε) →
      AtFinite .hex (row q).T (primes G) (fun _ => 0) (fun i => v i + u i) (fun i => v i - u i)) :
    Envelope .hex (row q).T (max 9 (log 2 + (log (31 / 10) + log X) / 3)) (primes G) 8 := by
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 5
  choose u hu using (fun i : Fin 4 =>
    IsAlgClosed.exists_pow_nat_eq (fifthU X y ε (theta w i)) (by decide : 0 < 2))
  choose v hv using (fun i : Fin 4 =>
    IsAlgClosed.exists_pow_nat_eq (fifthV X y ε (theta w i)) (by decide : 0 < 2))
  obtain ⟨w₀, hw₀⟩ := Section3.hex_root
  refine ⟨w₀, ratioSet (ratios u v), Fin 4, inferInstance, inferInstance,
    fun i => v i + u i, fun i => v i - u i, 0, hw₀,
    ratioSet_card _, ratioSet_stable hw hu hv w₀,
    ratioSet_good (r := ratios u v) (fun i => good_quotient hs (theta_primitive hw i) (hu i) (hv i)),
    ratio_mem (ratios u v), ?_, ?_, ?_, hfin w u v hw hu hv⟩
  · simp [Function.HasFiniteSupport]
  · simp [primeSum]
  · intro i σ
    exact arch_ratio hy (theta_primitive hw i) (hu i) (hv i) σ

end
end CyclotomicForms.Section9
