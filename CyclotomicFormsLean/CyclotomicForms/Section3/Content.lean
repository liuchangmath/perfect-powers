import CyclotomicForms.Section3.SquareEnvelope

/-!
# Section 3. Content bounds at every finite place

Primitivity forces one coordinate to be a unit. For the square cover
the sum and difference of the two roots can have a common factor only
at the prime 2, where the norm of their difference bounds the content.
-/

namespace CyclotomicForms.Section3

open OAI.NumberTheory.Beal.Cyclic
open Real

noncomputable section

variable {ℓ : Nat.Primes}

private theorem int_norm_eq (ℓ : Nat.Primes) (x : ℤ) :
    ‖(x : PadicAlgCl ℓ.val)‖ = ‖(x : ℚ_[ℓ.val])‖ := by
  rw [← map_intCast (algebraMap ℚ_[ℓ.val] (PadicAlgCl ℓ.val))]
  exact PadicAlgCl.norm_extends ℓ.val _

private theorem int_norm_le (ℓ : Nat.Primes) (x : ℤ) :
    ‖(x : PadicAlgCl ℓ.val)‖ ≤ 1 := by
  rw [int_norm_eq]
  exact Padic.norm_int_le_one _

private theorem int_norm_unit (ℓ : Nat.Primes) {x : ℤ} (h : ¬ (ℓ.val : ℤ) ∣ x) :
    ‖(x : PadicAlgCl ℓ.val)‖ = 1 := by
  rw [int_norm_eq]
  exact le_antisymm (Padic.norm_int_le_one _) (not_lt.mp (mt Padic.norm_intCast_lt_one_iff.mp h))

private theorem one_unit (ℓ : Nat.Primes) {x y : ℤ} (hc : Int.gcd x y = 1) :
    ‖(x : PadicAlgCl ℓ.val)‖ = 1 ∨ ‖(y : PadicAlgCl ℓ.val)‖ = 1 := by
  by_cases hx : (ℓ.val : ℤ) ∣ x
  · right
    apply int_norm_unit
    intro hy
    have hv : ℓ.val ∣ Int.gcd x y := Nat.dvd_gcd (Int.natCast_dvd.mp hx) (Int.natCast_dvd.mp hy)
    rw [hc] at hv
    exact ℓ.property.ne_one (Nat.eq_one_of_dvd_one hv)
  exact .inl (int_norm_unit ℓ hx)

private theorem log_prime_pos (ℓ : Nat.Primes) : 0 < log ℓ.val :=
  log_pos (by exact_mod_cast ℓ.property.one_lt)

private theorem padVal_nn {a : PadicAlgCl ℓ.val} (ha : ‖a‖ ≤ 1) : 0 ≤ padVal a :=
  div_nonneg (neg_nonneg.mpr (log_nonpos (norm_nonneg _) ha)) (log_prime_pos ℓ).le

private theorem padVal_mono {a b : PadicAlgCl ℓ.val} (ha : a ≠ 0) (hab : ‖a‖ ≤ ‖b‖) :
    padVal b ≤ padVal a :=
  div_le_div_of_nonneg_right (neg_le_neg (log_le_log (norm_pos_iff.mpr ha) hab)) (log_prime_pos ℓ).le

private theorem min_nonneg {a b : PadicAlgCl ℓ.val} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    0 ≤ Shape.hex.padMin a b :=
  mul_nonneg (by positivity) (le_min (padVal_nn ha) (padVal_nn hb))

private theorem min_le_of_norm {a b c : PadicAlgCl ℓ.val} (hc : c ≠ 0)
    (h : ‖c‖ ≤ max ‖a‖ ‖b‖) : Shape.hex.padMin a b ≤ 2 / 3 * padVal c := by
  unfold Shape.padMin
  rw [show (Shape.hex.n : ℝ) = 3 by norm_num [Shape.n]]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_max_iff.mp h with h | h
  · exact (min_le_left ..).trans (padVal_mono hc h)
  · exact (min_le_right ..).trans (padVal_mono hc h)

private theorem two_content (ℓ : Nat.Primes) :
    2 / 3 * padVal (2 : PadicAlgCl ℓ.val) = squareContent ℓ.val := by
  unfold squareContent padVal
  have h2 := int_norm_eq ℓ 2
  norm_num only [Int.cast_ofNat] at h2
  by_cases h : ℓ.val = 2
  · rw [ite_eq_left h, h2, ← show (ℓ.val : ℚ_[ℓ.val]) = 2 by exact_mod_cast h,
      Padic.norm_p, log_inv, neg_neg, div_self (log_prime_pos ℓ).ne', mul_one]
  · have hne : ¬ (ℓ.val : ℤ) ∣ (2 : ℤ) := by
      intro hd
      have hv : ℓ.val ∣ 2 := by exact_mod_cast hd
      exact h ((Nat.prime_dvd_prime_iff_eq ℓ.property Nat.prime_two).mp hv)
    have he := int_norm_unit ℓ hne
    norm_num only [Int.cast_ofNat] at he
    rw [ite_eq_right h, he, log_one, neg_zero, zero_div, mul_zero]

private theorem pad_root_le {a : PadicAlgCl ℓ.val} (h : ‖a^2‖ ≤ 1) : ‖a‖ ≤ 1 := by
  rw [norm_pow] at h
  exact le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num) (by simpa using h)

private theorem pad_root_unit {a : PadicAlgCl ℓ.val} (h : ‖a^2‖ = 1) : ‖a‖ = 1 := by
  have hv := pad_root_le h.le
  rw [norm_pow] at h
  exact le_antisymm hv (le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
    (by rw [h, one_pow]))

theorem odd_content {p : ℕ} {x y : ℤ} {a b : Qbar}
    (hc : Int.gcd x y = 1) (ha : a^2 = -(x : Qbar)^p) (hb : b^2 = (y : Qbar)^p)
    (ℓ : Nat.Primes) (σ : Qbar →+* PadicAlgCl ℓ.val) (i : Bool) :
    Shape.hex.padMin (σ (signedRoot a i)) (σ b) = 0 := by
  have ha' : ‖(σ (signedRoot a i))^2‖ = ‖(x : PadicAlgCl ℓ.val)‖^p := by
    have he : (signedRoot a i)^2 = a^2 := by cases i <;> simp [signedRoot]
    rw [← map_pow, he, ha, map_neg, map_pow, map_intCast, norm_neg, norm_pow]
  have hb' : ‖(σ b)^2‖ = ‖(y : PadicAlgCl ℓ.val)‖^p := by
    rw [← map_pow, hb, map_pow, map_intCast, norm_pow]
  have ha₀ := pad_root_le (ha'.trans_le (pow_le_one₀ (norm_nonneg _) (int_norm_le ℓ _)))
  have hb₀ := pad_root_le (hb'.trans_le (pow_le_one₀ (norm_nonneg _) (int_norm_le ℓ _)))
  refine le_antisymm ?_ (min_nonneg ha₀ hb₀)
  have hv : ‖(1 : PadicAlgCl ℓ.val)‖ ≤ max ‖σ (signedRoot a i)‖ ‖σ b‖ := by
    rw [norm_one]
    rcases one_unit ℓ hc with hx | hy
    · rw [hx, one_pow] at ha'
      exact (pad_root_unit ha').ge.trans (le_max_left ..)
    · rw [hy, one_pow] at hb'
      exact (pad_root_unit hb').ge.trans (le_max_right ..)
  simpa [padVal] using min_le_of_norm one_ne_zero hv

theorem square_content {p : ℕ} {x y : ℤ} {s t : Qbar}
    (hc : Int.gcd x y = 1)
    (hs : s^2 = (x : Qbar)^p + (y : Qbar)^p) (ht : t^2 = (x : Qbar)^p)
    (ℓ : Nat.Primes) (σ : Qbar →+* PadicAlgCl ℓ.val) :
    0 ≤ Shape.hex.padMin (σ (s + t)) (σ (s - t)) ∧
      Shape.hex.padMin (σ (s + t)) (σ (s - t)) ≤ squareContent ℓ.val := by
  have hx : ‖(x : PadicAlgCl ℓ.val)^p‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (int_norm_le ℓ _)
  have hy : ‖(y : PadicAlgCl ℓ.val)^p‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (int_norm_le ℓ _)
  have hn := PadicAlgCl.isNonarchimedean ℓ.val
  have hs' : ‖σ s‖ ≤ 1 := by
    apply pad_root_le
    rw [← map_pow, hs, map_add, map_pow, map_pow, map_intCast, map_intCast]
    exact (hn _ _).trans (max_le hx hy)
  have ht' : ‖σ t‖ ≤ 1 := by
    apply pad_root_le
    rw [← map_pow, ht, map_pow, map_intCast]
    exact hx
  have ha : ‖σ (s + t)‖ ≤ 1 := by
    rw [map_add]
    exact (hn _ _).trans (max_le hs' ht')
  have hb : ‖σ (s - t)‖ ≤ 1 := by
    rw [map_sub, sub_eq_add_neg]
    exact (hn _ _).trans (max_le hs' (by rwa [norm_neg]))
  refine ⟨min_nonneg ha hb, ?_⟩
  rw [← two_content]
  apply min_le_of_norm (by norm_num)
  rcases one_unit ℓ hc with hx' | hy'
  · have ht₀ : ‖σ t‖ = 1 := by
      apply pad_root_unit
      rw [← map_pow, ht, map_pow, map_intCast, norm_pow, hx', one_pow]
    have hv := hn (σ (s + t)) (-σ (s - t))
    rw [norm_neg, ← sub_eq_add_neg, ← map_sub, show s + t - (s - t) = 2 * t by ring,
      map_mul, map_ofNat, norm_mul, ht₀, mul_one] at hv
    exact hv
  · have hu : ‖σ (s + t)‖ * ‖σ (s - t)‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← sq_sub_sq, hs, ht, add_sub_cancel_left, map_pow,
        map_intCast, norm_pow, hy', one_pow]
    have hh := mul_le_mul_of_nonneg_left hb (norm_nonneg (σ (s + t)))
    rw [hu, mul_one] at hh
    have h2 := int_norm_le ℓ 2
    norm_num only [Int.cast_ofNat] at h2
    exact h2.trans (hh.trans (le_max_left ..))

/-- Only the individual jet estimates and their average remain. -/
theorem OddLocal.of_scores {p q ε : ℕ} {x y z : ℤ}
    (hc : Int.gcd x y = 1)
    (h : ∀ a b : Qbar, a^2 = -(x : Qbar)^p → b^2 = (y : Qbar)^p →
      ∀ (ℓ : Nat.Primes) (σ : Qbar →+* PadicAlgCl ℓ.val),
      ∃ d : Bool → ℝ, (∀ i, Shape.hex.Local ℓ 4 (σ (signedRoot a i) / σ b) (d i)) ∧
        2 * oddGain p q ε z ℓ.val ≤ d true + d false) :
    OddLocal p q ε x y z := by
  apply OddLocal.of_forall
  intro a b ha hb ℓ σ
  obtain ⟨d, hd, hsum⟩ := h a b ha hb ℓ σ
  refine ⟨d, fun i => ⟨hd i, (odd_content hc ha hb ℓ σ i).le⟩, ?_⟩
  simpa [Section2.primes, Fintype.sum_bool, odd_content hc ha hb] using hsum

/-- A single local score suffices. The content is automatically nonnegative
and at most the prescribed cap. -/
theorem SquareLocal.of_scores {p : ℕ} {x y : ℤ}
    (hc : Int.gcd x y = 1)
    (h : ∀ s t : Qbar, s^2 = (x : Qbar)^p + (y : Qbar)^p → t^2 = (x : Qbar)^p →
      ∀ (ℓ : Nat.Primes) (σ : Qbar →+* PadicAlgCl ℓ.val),
      Shape.hex.Local ℓ (squareT p) (σ (s + t) / σ (s - t)) (squareGain p x y ℓ.val)) :
    SquareLocal p x y := by
  apply SquareLocal.of_forall
  intro s t hs ht ℓ σ
  have hu := square_content hc hs ht ℓ σ
  refine ⟨fun _ => squareGain p x y ℓ.val, fun _ => ⟨h s t hs ht ℓ σ, hu.2⟩, ?_⟩
  simpa [Section2.primes] using hu.1

end
end CyclotomicForms.Section3
