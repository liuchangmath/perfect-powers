import CyclotomicForms.Section3.OddEnvelope

/-!
# Section 3.2. The square-cover envelope

The two conjugate ratios r and 1/r form an inverse-stable set. Both square
roots are real at every complex embedding. The sole possible positive content
is bounded at the prime 2 in the finite-place hypothesis.
-/

namespace CyclotomicForms.Section3

open OAI.NumberTheory.Beal.Cyclic
open Real
open scoped Classical

noncomputable section

def squareContent (ℓ : ℕ) : ℝ := if ℓ = 2 then 2 / 3 else 0

def squareRatios (r : Qbar) : Finset Qbar := {r, r⁻¹}

def SquareLocal (p : ℕ) (x y : ℤ) : Prop :=
  ∃ s t : Qbar, s^2 = (x : Qbar)^p + (y : Qbar)^p ∧ t^2 = (x : Qbar)^p ∧
    Section2.AtFinite .hex (squareT p) (Section2.primes (squareGain p x y))
      (Section2.primes squareContent) (fun _ : Unit => s + t) (fun _ => s - t)

theorem square_roots (p : ℕ) (x y : ℤ) :
    ∃ s t : Qbar, s^2 = (x : Qbar)^p + (y : Qbar)^p ∧ t^2 = (x : Qbar)^p := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((x : Qbar)^p + (y : Qbar)^p)
    (by decide : 0 < 2)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq ((x : Qbar)^p) (by decide : 0 < 2)
  exact ⟨s, t, hs, ht⟩

theorem SquareLocal.of_forall {p : ℕ} {x y : ℤ}
    (h : ∀ s t : Qbar, s^2 = (x : Qbar)^p + (y : Qbar)^p → t^2 = (x : Qbar)^p →
      Section2.AtFinite .hex (squareT p) (Section2.primes (squareGain p x y))
        (Section2.primes squareContent) (fun _ : Unit => s + t) (fun _ => s - t)) :
    SquareLocal p x y := by
  obtain ⟨s, t, hs, ht⟩ := square_roots p x y
  exact ⟨s, t, hs, ht, h s t hs ht⟩

theorem square_content_outside {ℓ : ℕ} (h : ℓ ∉ ({2} : Finset ℕ)) : squareContent ℓ = 0 :=
  ite_eq_right (by simpa using h)

theorem square_content_sum :
    primeSum (Section2.primes squareContent) = 2 / 3 * log 2 := by
  rw [Section2.prime_sum (S := {2}) (by simp [Nat.prime_two]) square_content_outside]
  norm_num [squareContent]

theorem square_ratios_card (r : Qbar) : (squareRatios r).card ≤ 2 :=
  (Finset.card_insert_le _ _).trans (by simp)

theorem square_ratios_inv {r t : Qbar} (ht : t ∈ squareRatios r) : t⁻¹ ∈ squareRatios r := by
  simp only [squareRatios, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;> simp [squareRatios]

theorem square_ratios_stable {p : ℕ} {x y : ℤ} {s t : Qbar}
    (hs : s^2 = (x : Qbar)^p + (y : Qbar)^p) (ht : t^2 = (x : Qbar)^p) (w : Qbar) :
    inverseStable w (squareRatios ((s + t) / (s - t))) := by
  intro r hr σ
  have hs' : (σ s)^2 = s^2 := by
    rw [← map_pow, hs, map_add, map_pow, map_pow, map_intCast, map_intCast]
  have ht' : (σ t)^2 = t^2 := by
    rw [← map_pow, ht, map_pow, map_intCast]
  have hv : σ ((s + t) / (s - t)) ∈ squareRatios ((s + t) / (s - t)) := by
    rw [map_div₀, map_add, map_sub]
    simp only [squareRatios, Finset.mem_insert, Finset.mem_singleton, inv_div]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs' with hs' | hs' <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht' with ht' | ht' <;> rw [hs', ht']
    · exact .inl rfl
    · exact .inr (by rw [sub_neg_eq_add, sub_eq_add_neg])
    · right
      rw [show -s + t = -(s - t) by ring, show -s - t = -(s + t) by ring, neg_div_neg_eq]
    · left
      rw [show -s + -t = -(s + t) by ring, show -s - -t = -(s - t) by ring, neg_div_neg_eq]
  have hσ : σ r ∈ squareRatios ((s + t) / (s - t)) := by
    simp only [squareRatios, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hv
    · rw [map_inv₀]
      exact square_ratios_inv hv
  exact ⟨fun _ => hσ, fun _ => square_ratios_inv hσ⟩

theorem square_ratios_good {p ε : ℕ} {x y z : ℤ} {s t : Qbar}
    (h : IsSolution p x y z ε 2)
    (hs : s^2 = (x : Qbar)^p + (y : Qbar)^p) (ht : t^2 = (x : Qbar)^p) :
    ∀ r ∈ squareRatios ((s + t) / (s - t)), r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 := by
  have hx : (x : Qbar) ≠ 0 := by exact_mod_cast h.x_ne_zero
  have hy : (y : Qbar) ≠ 0 := by exact_mod_cast h.y_ne_zero
  have hs0 : s ≠ 0 := by
    have hu : x^p + y^p ≠ 0 := by
      rw [← add_mul_F h.hodd, h.heq]
      exact mul_ne_zero h.add_ne_zero
        (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h.hp.ne_zero)) (pow_ne_zero _ h.z_ne_zero))
    have hv : (x : Qbar)^p + (y : Qbar)^p ≠ 0 := by exact_mod_cast hu
    exact fun he => hv (hs.symm.trans (by simp [he]))
  have ht0 : t ≠ 0 := fun he => (pow_ne_zero p hx) (ht.symm.trans (by simp [he]))
  have hp : (s + t) * (s - t) ≠ 0 := by
    rw [← sq_sub_sq, hs, ht, add_sub_cancel_left]
    exact pow_ne_zero p hy
  have ha := left_ne_zero_of_mul hp
  have hb := right_ne_zero_of_mul hp
  have hgood : (s + t) / (s - t) ≠ 0 ∧ (s + t) / (s - t) ≠ 1 ∧
      (s + t) / (s - t) ≠ -1 := by
    refine ⟨div_ne_zero ha hb, fun he => ht0 ?_, fun he => hs0 ?_⟩
    · have hv := (div_eq_one_iff_eq hb).mp he
      linear_combination hv / 2
    · have hv := (div_eq_iff hb).mp he
      linear_combination hv / 2
  intro r hr
  simp only [squareRatios, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact hgood
  refine ⟨inv_ne_zero hgood.1, fun he => hgood.2.1 ?_, fun he => hgood.2.2 ?_⟩
  · simpa using congrArg Inv.inv he
  · simpa using congrArg Inv.inv he

private theorem real_root {a : ℂ} {u : ℝ} (hu : 0 ≤ u) (ha : a^2 = (u : ℂ)) :
    ∃ v : ℝ, v^2 = u ∧ a = (v : ℂ) := by
  have hs : a^2 = (↑(√u) : ℂ)^2 := by rw [← Complex.ofReal_pow, sq_sqrt hu, ha]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · exact ⟨√u, sq_sqrt hu, he⟩
  · exact ⟨-√u, by rw [neg_sq, sq_sqrt hu], by rw [Complex.ofReal_neg, he]⟩

theorem square_cover_archimedean {p : ℕ} {x y : ℤ} {s t : Qbar}
    (hy : |y| < x) (hs : s^2 = (x : Qbar)^p + (y : Qbar)^p) (ht : t^2 = (x : Qbar)^p)
    (σ : Qbar →+* ℂ) :
    log (‖σ (s + t)‖ ^ ((2 : ℝ) / Shape.hex.n) + ‖σ (s - t)‖ ^ ((2 : ℝ) / Shape.hex.n)) ≤
      (p : ℝ) / 3 * log (max |x| |y| : ℤ) + 4 / 3 * log 2 := by
  have hx := (abs_nonneg y).trans_lt hy
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hy' : |(y : ℝ)| < x := by exact_mod_cast hy
  have hu : 0 ≤ (x : ℝ)^p + (y : ℝ)^p := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hy'.le p
    rw [← abs_pow] at hh
    linarith only [(neg_le_abs _).trans hh]
  have hs' : (σ s)^2 = ((↑((x : ℝ)^p + (y : ℝ)^p)) : ℂ) := by
    rw [← map_pow, hs, map_add, map_pow, map_pow, map_intCast, map_intCast]
    push_cast
    rfl
  have ht' : (σ t)^2 = ((↑((x : ℝ)^p)) : ℂ) := by
    rw [← map_pow, ht, map_pow, map_intCast]
    push_cast
    rfl
  obtain ⟨s₀, hs₀, he⟩ := real_root hu hs'
  obtain ⟨t₀, ht₀, hf⟩ := real_root (pow_nonneg hx'.le _) ht'
  rw [map_add, map_sub, he, hf, ← Complex.ofReal_add, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    show (Shape.hex.n : ℝ) = 3 by norm_num [Shape.n], abs_of_nonneg hx.le, max_eq_left hy.le]
  exact square_archimedean_of_roots hy' ht₀ hs₀

theorem square_envelope {p ε : ℕ} {x y z : ℤ}
    (h : IsSolution p x y z ε 2) (hy : |y| < x) (hl : SquareLocal p x y) :
    Section2.Envelope .hex (squareT p)
      (max ((p : ℝ) / 3 * log (max |x| |y| : ℤ) + 4 / 3 * log 2) (9 + 2 / 3 * log 2))
      (Section2.primes (squareGain p x y)) 2 := by
  obtain ⟨s, t, hs, ht, hf⟩ := hl
  obtain ⟨w, hw⟩ := hex_root
  refine ⟨w, squareRatios ((s + t) / (s - t)), Unit, inferInstance, inferInstance,
    fun _ => s + t, fun _ => s - t, Section2.primes squareContent, hw,
    square_ratios_card _, square_ratios_stable hs ht w, square_ratios_good h hs ht,
    ?_, Section2.finite_primes square_content_outside, ?_, ?_, hf⟩
  · intro _
    simp [squareRatios]
  · rw [square_content_sum]
    exact le_max_right ..
  · intro _ σ
    exact (square_cover_archimedean hy hs ht σ).trans (le_max_left ..)

end
end CyclotomicForms.Section3
