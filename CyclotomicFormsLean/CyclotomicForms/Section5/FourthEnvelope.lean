import CyclotomicForms.Section2.Applications
import CyclotomicForms.Section9.FifthOrbit
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# §5. Fourth powers at p = 5

Four conjugates and four relative rotations produce sixteen ratios.
For a fixed square root of -1, changing its sign is accounted for by
inversion and negating the relative rotation. Thus the Galois-stable
envelope has at most thirty-two elements.
-/

namespace CyclotomicForms.Section5

open OAI.NumberTheory.Beal.Cyclic Real Section2 Section9
open scoped Classical

noncomputable section

variable {X y z : ℤ} {w t I u v : Qbar}

private def fourthU (X y : ℤ) (t : Qbar) : Qbar :=
  -(t * (1 + t) * ((X : Qbar) + y * t^2))

private def fourthV (X y : ℤ) (t : Qbar) : Qbar :=
  -t * ((X : Qbar) + y * t^3)

private theorem I_nonzero (hI : I^2 = -1) : I ≠ 0 := by
  intro h
  simp [h] at hI

private theorem four_rotate (hI : I^2 = -1) (n : ℕ) (a : Qbar) :
    (I^n * a)^4 = a^4 := by
  have h4 : I^4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hI]; norm_num
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, h4, one_pow, one_mul]

private theorem fourth_sign {a b : Qbar} (hI : I^2 = -1) (h : a^4 = b^4) :
    ∃ j : Fin 4, a = I^j.val * b := by
  rw [show 4 = 2 * 2 by decide, pow_mul, pow_mul] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨2, by change a = I^2 * b; rw [hI, neg_one_mul, h]⟩
  rw [show -(b^2) = (I * b)^2 by rw [mul_pow, hI, neg_one_mul]] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨1, by simpa using h⟩
  · exact ⟨3, by change a = I^3 * b; rw [pow_succ, hI, neg_one_mul, neg_mul, h]⟩

private def fRatio (I u v : Qbar) : Qbar := I * (v + u) / (v - u)

private theorem ratio_scale {a b c d : Qbar} (h : a*d = c*b) (hb : b ≠ 0) (hd : d ≠ 0) :
    fRatio I a b = fRatio I c d := by
  unfold fRatio
  rw [← mul_div_mul_right (I * (b + a)) (b - a) hd, ← mul_div_mul_right (I * (d + c)) (d - c) hb,
    mul_assoc, mul_assoc, add_mul, add_mul, sub_mul, sub_mul, h, mul_comm b d]

private theorem ratio_flip (hI : I^2 = -1) (a b : Qbar) :
    fRatio (-I) a b = (fRatio I (-a) b)⁻¹ := by
  unfold fRatio
  rw [inv_div, sub_neg_eq_add, ← sub_eq_add_neg,
    ← mul_div_mul_left (b + a) (I * (b - a)) (neg_ne_zero.mpr (I_nonzero hI)),
    ← mul_assoc, neg_mul I I, ← sq, hI, neg_neg, one_mul]

private theorem fifth_add (hs : IsSolution 5 X y z 0 4) (ht : IsPrimitiveRoot t 5) :
    (X : Qbar) + y * t ≠ 0 := by
  have hp := prod_five ht hs
  have h : (∏ i : Fin 4, ((X : Qbar) + y * orb t i)) ≠ 0 := by
    rw [hp, pow_zero, one_mul]
    exact pow_ne_zero _ (by exact_mod_cast hs.z_ne_zero)
  simpa [orb] using (Finset.prod_ne_zero_iff.mp h 0 (Finset.mem_univ _))

private theorem fourth_ne (hs : IsSolution 5 X y z 0 4) (ht : IsPrimitiveRoot t 5)
    (hu : u^4 = fourthU X y t) (hv : v^4 = fourthV X y t) : v^4 ≠ u^4 := by
  have he : v^4 - u^4 = t^2 * ((X : Qbar) + y*t) := by
    rw [hu, hv, fourthU, fourthV]
    ring
  apply sub_ne_zero.mp
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (ht.ne_zero (by decide))) (fifth_add hs ht)

private theorem fourthV_nz (hs : IsSolution 5 X y z 0 4) (ht : IsPrimitiveRoot t 5)
    (hv : v^4 = fourthV X y t) : v ≠ 0 := by
  have hh : v^4 ≠ 0 := hv.symm ▸ mul_ne_zero
    (neg_ne_zero.mpr (ht.ne_zero (by decide))) (fifth_add hs (orb_three ht))
  exact fun he => hh (by simp [he])

private theorem ratio_good (hI : I^2 = -1) (hne : v^4 ≠ u^4) :
    fRatio I u v ≠ 0 ∧ fRatio I u v ≠ 1 ∧ fRatio I u v ≠ -1 := by
  have hs : v + u ≠ 0 := by
    intro h
    apply hne
    rw [eq_neg_of_add_eq_zero_left h, neg_pow, show (-1 : Qbar)^4 = 1 by norm_num, one_mul]
  have hd := sub_ne_zero.mpr (show v ≠ u from fun h => hne (by rw [h]))
  have hh : (fRatio I u v)^2 ≠ 1 := by
    intro he
    rw [fRatio, div_pow, div_eq_one_iff_eq (pow_ne_zero _ hd), mul_pow, hI] at he
    apply hne
    have ht : v^2 = -(u^2) := by linear_combination -he / 2
    rw [show 4 = 2 * 2 by decide, pow_mul, pow_mul, ht, neg_sq]
  exact ⟨div_ne_zero (mul_ne_zero (I_nonzero hI) hs) hd,
    fun h => hh (by simp [h]), fun h => hh (by simp [h])⟩

private def ratios (I : Qbar) (u v : Fin 4 → Qbar) (k : Fin 4 × Fin 4) : Qbar :=
  fRatio I (I^k.2.val * u k.1) (v k.1)

private def ratioSet (r : Fin 4 × Fin 4 → Qbar) : Finset Qbar :=
  Finset.univ.image r ∪ Finset.univ.image (fun i => (r i)⁻¹)

private theorem ratioSet_card (r : Fin 4 × Fin 4 → Qbar) : (ratioSet r).card ≤ 32 := by
  apply (Finset.card_union_le _ _).trans
  exact (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by simp)

private theorem ratio_mem (r : Fin 4 × Fin 4 → Qbar) (i : Fin 4 × Fin 4) : r i ∈ ratioSet r :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ _))

private theorem mem_ratioSet {r : Fin 4 × Fin 4 → Qbar} {a : Qbar} (ha : a ∈ ratioSet r) :
    (∃ i, r i = a) ∨ (∃ i, (r i)⁻¹ = a) := by
  simpa [ratioSet] using ha

private theorem inv_mem {r : Fin 4 × Fin 4 → Qbar} {a : Qbar} (ha : a ∈ ratioSet r) :
    a⁻¹ ∈ ratioSet r := by
  rcases mem_ratioSet ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => (r j)⁻¹)
      (Finset.mem_univ i))
  · rw [inv_inv]
    exact ratio_mem r i

private theorem ratioSet_good {r : Fin 4 × Fin 4 → Qbar}
    (h : ∀ i, r i ≠ 0 ∧ r i ≠ 1 ∧ r i ≠ -1) :
    ∀ a ∈ ratioSet r, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 := by
  intro a ha
  rcases mem_ratioSet ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact h i
  refine ⟨inv_ne_zero (h i).1, fun he => (h i).2.1 ?_, fun he => (h i).2.2 ?_⟩
  · simpa using congrArg Inv.inv he
  · simpa using congrArg Inv.inv he

private theorem ratioSet_stable {u v : Fin 4 → Qbar} (hs : IsSolution 5 X y z 0 4)
    (hw : IsPrimitiveRoot w 5) (hI : I^2 = -1)
    (hu : ∀ i, (u i)^4 = fourthU X y (orb w i))
    (hv : ∀ i, (v i)^4 = fourthV X y (orb w i)) (w₀ : Qbar) :
    inverseStable w₀ (ratioSet (ratios I u v)) := by
  intro a ha σ
  have hI' : σ I = I ∨ σ I = -I := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hI, map_neg, map_one]
  have hmem (k : Fin 4 × Fin 4) : σ (ratios I u v k) ∈ ratioSet (ratios I u v) := by
    obtain ⟨j, hj⟩ := orb_all hw ((orb_prim hw k.1).map_of_injective σ.injective)
    let A := σ (I^k.2.val * u k.1)
    let B := σ (v k.1)
    have hA : A^4 = (u j)^4 := by
      unfold A
      rw [← map_pow, four_rotate hI, hu, hu]
      simp only [fourthU, map_neg, map_mul, map_add, map_one, map_pow, map_intCast, ← hj]
    have hB : B^4 = (v j)^4 := by
      unfold B
      rw [← map_pow, hv, hv]
      simp only [fourthV, map_neg, map_mul, map_add, map_pow, map_intCast, ← hj]
    have hvj := fourthV_nz hs (orb_prim hw j) (hv j)
    have hb : B ≠ 0 := fun he => pow_ne_zero 4 hvj (by rw [← hB, he]; norm_num)
    have rotation (a : Qbar) (h : a^4 = (u j)^4) :
        fRatio I a B ∈ ratioSet (ratios I u v) := by
      have hr : (a * v j)^4 = (u j * B)^4 := by rw [mul_pow, mul_pow, h, hB]
      obtain ⟨n, hn⟩ := fourth_sign hI hr
      rw [← mul_assoc] at hn
      rw [ratio_scale hn hb hvj]
      exact ratio_mem (ratios I u v) (j, n)
    have hmap : σ (ratios I u v k) = fRatio (σ I) A B := by
      simp only [ratios, fRatio, A, B, map_div₀, map_mul, map_add, map_sub]
    rw [hmap]
    rcases hI' with hI' | hI' <;> rw [hI']
    · exact rotation A hA
    · rw [ratio_flip hI]
      exact inv_mem (rotation (-A) (by rw [neg_pow, hA]; norm_num))
  have hs' : σ a ∈ ratioSet (ratios I u v) := by
    rcases mem_ratioSet ha with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hmem k
    · rw [map_inv₀]
      exact inv_mem (hmem k)
  exact ⟨fun _ => hs', fun _ => inv_mem hs'⟩

private theorem fourth_log {a b m X : ℝ} (hx : 0 < X) (hm : 0 < m) (hm4 : m^4 ≤ 4 * X)
    (ha : 0 ≤ a) (hb : 0 < b) (ha' : a ≤ 2 * m) (hb' : b ≤ 2 * m) :
    log (a ^ (2 / 3 : ℝ) + b ^ (2 / 3 : ℝ)) ≤ log X / 6 + 9 := by
  have h1 := log_le_log (pow_pos hm 4) hm4
  rw [log_pow, log_mul (by norm_num) hx.ne'] at h1
  have hsum : a ^ (2 / 3 : ℝ) + b ^ (2 / 3 : ℝ) ≤ 2 * (2 * m) ^ (2 / 3 : ℝ) := by
    rw [two_mul]
    exact add_le_add (rpow_le_rpow ha ha' (by norm_num)) (rpow_le_rpow hb.le hb' (by norm_num))
  have h2 := log_le_log (add_pos_of_nonneg_of_pos (rpow_nonneg ha _)
    (rpow_pos_of_pos hb _)) hsum
  rw [log_mul (by norm_num) (by positivity), log_rpow (by positivity),
    log_mul (by norm_num) hm.ne'] at h2
  push_cast at h1
  linarith only [h1, h2, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

private theorem fourth_arch (hy : |y| < X) (hI : I^2 = -1) (ht : IsPrimitiveRoot t 5)
    (hu : u^4 = fourthU X y t) (hv : v^4 = fourthV X y t) (hne : v^4 ≠ u^4)
    (hv0 : v ≠ 0) (σ : Qbar →+* ℂ) :
    log (‖σ (I * (v + u))‖ ^ ((2 : ℝ) / Shape.hex.n) +
      ‖σ (v - u)‖ ^ ((2 : ℝ) / Shape.hex.n)) ≤ log X / 6 + 9 := by
  have hx : 0 < (X : ℝ) := by exact_mod_cast (abs_nonneg y).trans_lt hy
  have hy' : |(y : ℝ)| < X := by exact_mod_cast hy
  have ht' : ‖σ t‖ = 1 := (ht.map_of_injective σ.injective).norm'_eq_one (by decide)
  have hI' : ‖σ I‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← norm_pow, ← map_pow, hI, map_neg, map_one, norm_neg, norm_one, one_pow]
  have hxy (k : ℕ) : ‖(X : ℂ) + y * σ t ^ k‖ ≤ 2 * X := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_pow, ht', one_pow, mul_one, Complex.norm_intCast, Complex.norm_intCast,
      abs_of_pos hx]
    linarith only [hy']
  have h1 : ‖1 + σ t‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_one, ht']
    norm_num
  have hu4 : ‖σ u‖ ^ 4 ≤ 4 * X := by
    rw [← norm_pow, ← map_pow, hu]
    simp only [fourthU, map_neg, map_mul, map_add, map_one, map_intCast, map_pow, norm_neg]
    rw [norm_mul, norm_mul, ht', one_mul]
    exact (mul_le_mul h1 (hxy 2) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hv4 : ‖σ v‖ ^ 4 ≤ 4 * X := by
    rw [← norm_pow, ← map_pow, hv]
    simp only [fourthV, map_neg, map_mul, map_add, map_intCast, map_pow]
    rw [norm_mul, norm_neg, ht', one_mul]
    linarith only [hxy 3, hx]
  let m := max ‖σ v‖ ‖σ u‖
  have hm : 0 < m := lt_of_lt_of_le (norm_pos_iff.mpr ((map_ne_zero σ).mpr hv0)) (le_max_left ..)
  have hm4 : m^4 ≤ 4 * X := by
    unfold m
    rcases le_total ‖σ v‖ ‖σ u‖ with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hadd : ‖σ v‖ + ‖σ u‖ ≤ 2 * m := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hd : 0 < ‖σ (v - u)‖ :=
    norm_pos_iff.mpr ((map_ne_zero σ).mpr (sub_ne_zero.mpr (fun h => hne (by rw [h]))))
  rw [show (Shape.hex.n : ℝ) = 3 by norm_num [Shape.n]]
  refine fourth_log hx hm hm4 (norm_nonneg _) hd ?_ ?_
  · rw [map_mul, map_add, norm_mul, hI', one_mul]
    exact (norm_add_le _ _).trans hadd
  · rw [map_sub]
    exact (norm_sub_le _ _).trans hadd

/-- The fourth-power envelope from the finite-place estimates for
the four rotations of each of the four conjugate triples. -/
theorem fourth_envelope {X y z : ℤ} {G : ℕ → ℝ}
    (hs : IsSolution 5 X y z 0 4) (hy : |y| < X)
    (hfin : ∀ (w I : Qbar) (u v : Fin 4 → Qbar), IsPrimitiveRoot w 5 → I^2 = -1 →
      (∀ i, let t := orb w i; (u i)^4 = -(t * (1+t) * ((X:Qbar)+y*t^2))) →
      (∀ i, let t := orb w i; (v i)^4 = -t * ((X:Qbar)+y*t^3)) →
      AtFinite .hex 4 (primes G) (fun _ => 0)
        (fun k : Fin 4 × Fin 4 => I * (v k.1 + I^k.2.val * u k.1))
        (fun k : Fin 4 × Fin 4 => v k.1 - I^k.2.val * u k.1)) :
    Envelope .hex 4 (log (X : ℝ) / 6 + 9) (primes G) 32 := by
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 5
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) (by decide : 0 < 2)
  choose u hu using (fun i : Fin 4 =>
    IsAlgClosed.exists_pow_nat_eq (fourthU X y (orb w i)) (by decide : 0 < 4))
  choose v hv using (fun i : Fin 4 =>
    IsAlgClosed.exists_pow_nat_eq (fourthV X y (orb w i)) (by decide : 0 < 4))
  have hrot (k : Fin 4 × Fin 4) : (I^k.2.val * u k.1)^4 = fourthU X y (orb w k.1) :=
    (four_rotate hI _ _).trans (hu k.1)
  have hne (k : Fin 4 × Fin 4) : (v k.1)^4 ≠ (I^k.2.val * u k.1)^4 :=
    fourth_ne hs (orb_prim hw _) (hrot k) (hv k.1)
  obtain ⟨w₀, hw₀⟩ := Section3.hex_root
  refine ⟨w₀, ratioSet (ratios I u v), Fin 4 × Fin 4, inferInstance, inferInstance,
    fun k => I * (v k.1 + I^k.2.val * u k.1), fun k => v k.1 - I^k.2.val * u k.1, 0,
    hw₀, ratioSet_card _, ratioSet_stable hs hw hI hu hv w₀,
    ratioSet_good (r := ratios I u v) (fun k => ratio_good hI (hne k)),
    ratio_mem (ratios I u v), ?_, ?_, ?_, hfin w I u v hw hI hu hv⟩
  · simp [Function.HasFiniteSupport]
  · have hx : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by have := abs_nonneg y; omega)
    have hl := log_nonneg hx
    simp [primeSum]
    all_goals linarith
  · intro k σ
    exact fourth_arch hy hI (orb_prim hw _) (hrot k) (hv k.1) (hne k)
      (fourthV_nz hs (orb_prim hw _) (hv k.1)) σ

end
end CyclotomicForms.Section5
