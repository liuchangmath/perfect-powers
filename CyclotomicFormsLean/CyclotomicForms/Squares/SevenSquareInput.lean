import CyclotomicForms.Section1.Reductions

/-!
The algebraic reduction in Section 1 of DESCENT.md for the untwisted seventh form.
Only the last step of square extraction is used as an input.  Both square
hypotheses are explicit. The coordinate change does not use coprimality.
-/

namespace CyclotomicForms.SevenSquareInput

variable {K : Type*} [Field K] [CharZero K] {t : K} {m n : ℤ}

def Q (t : K) (m n : ℤ) : K := (m : K)^2 + t * m * n + (n : K)^2

def a (t : K) : K := 4*t^2 - 4*t - 1

def b (t : K) : K := -8*t^2 - 4*t + 19

def X (m n : ℤ) : ℚ := (((m : ℚ) + n) / ((m : ℚ) - n))^2

omit [CharZero K] in
theorem Q_product (ht : t^3 + t^2 - 2*t - 1 = 0) (m n : ℤ) :
    Q t m n * Q (t^2 - 2) m n * Q (1 - t - t^2) m n = (F 7 m n : K) := by
  simp [F, Finset.sum_range_succ, Q]
  linear_combination (((m : K)*n)^2 *
    ((m : K)*n*(1-t^2) - ((m : K)^2 + (n : K)^2)*t)) * ht

theorem Q_ne (ht : t^3 + t^2 - 2*t - 1 = 0) (hsum : m+n ≠ 0) :
    Q t m n ≠ 0 ∧ Q (t^2 - 2) m n ≠ 0 ∧ Q (1 - t - t^2) m n ≠ 0 := by
  have ho : Odd 7 := by decide
  have hF : F 7 m n ≠ 0 := by
    intro he
    have h := add_mul_F ho m n
    rw [he, mul_zero] at h
    have hh : m^7 = (-n)^7 := by rw [ho.neg_pow]; exact eq_neg_of_add_eq_zero_left h.symm
    exact hsum (by rw [ho.pow_inj.mp hh, neg_add_cancel])
  have hp : Q t m n * Q (t^2 - 2) m n * Q (1 - t - t^2) m n ≠ 0 := by
    rw [Q_product ht]
    exact_mod_cast hF
  simpa only [mul_ne_zero_iff, and_assoc] using hp

theorem X_cast (K : Type*) [Field K] [CharZero K] (m n : ℤ) :
    (X m n : K) = (((m : K) + n) / ((m : K) - n))^2 := by
  simp [X]

theorem X_eq_one_iff (hne : m ≠ n) : X m n = 1 ↔ m*n = 0 := by
  have hd : (m : ℚ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  rw [X, div_pow, div_eq_iff (pow_ne_zero _ hd), one_mul]
  have he : ((m : ℚ) + n)^2 = ((m : ℚ) - n)^2 ↔ (m : ℚ)*n = 0 := by
    constructor
    · intro h
      linear_combination h / 4
    · intro h
      linear_combination 4 * h
  rw [he]
  norm_cast

private theorem shift {s c : K} (hne : m ≠ n) (hs : s^2 = 2 + t)
    (hc : c * (2 + t) = 2 - t)
    (hq : Q t m n ≠ 0) (hsq : IsSquare (Q t m n)) :
    (X m n : K) + c ≠ 0 ∧ IsSquare ((X m n : K) + c) := by
  have hd : (m : K) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hx : (X m n : K) * ((m : K) - n)^2 = ((m : K) + n)^2 := by
    rw [X_cast, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hd)]
  have he : ((X m n : K) + c) * (s * ((m : K) - n))^2 = 4 * Q t m n := by
    rw [mul_pow, hs]
    unfold Q
    linear_combination (2 + t) * hx + ((m : K) - n)^2 * hc
  have hn : ((X m n : K) + c) * (s * ((m : K) - n))^2 ≠ 0 := by
    rw [he]
    exact mul_ne_zero (by norm_num) hq
  obtain ⟨hu, hv⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨r, hr⟩ := hsq
  refine ⟨hu, 2 * r / (s * ((m : K) - n)), ?_⟩
  rw [← sq, div_pow, eq_div_iff hv, he, hr]
  ring

/-- The nonzero rational abscissa and its two translates give the three
nonzero squares needed for the descent. -/
theorem three_squares (ht : t^3 + t^2 - 2*t - 1 = 0)
    (hsum : m+n ≠ 0) (hne : m ≠ n)
    (h₁ : IsSquare (Q t m n)) (h₂ : IsSquare (Q (t^2 - 2) m n)) :
    X m n ≠ 0 ∧ (X m n : K) ≠ 0 ∧ IsSquare (X m n : K) ∧
    (X m n : K) + a t ≠ 0 ∧ IsSquare ((X m n : K) + a t) ∧
    (X m n : K) + b t ≠ 0 ∧ IsSquare ((X m n : K) + b t) := by
  have hx : X m n ≠ 0 := by
    have hd : (m : ℚ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    exact pow_ne_zero _ (div_ne_zero (by exact_mod_cast hsum) hd)
  obtain ⟨hq₁, hq₂, _⟩ := Q_ne ht hsum
  have hs : (1 - t - t^2)^2 = 2 + t := by linear_combination (t+1) * ht
  have ha : a t * (2 + t) = 2 - t := by unfold a; linear_combination 4 * ht
  have hb : b t * (2 + (t^2 - 2)) = 2 - (t^2 - 2) := by
    unfold b
    linear_combination (-8*t+4) * ht
  obtain ⟨hxa, hsa⟩ := shift hne hs ha hq₁ h₁
  refine ⟨hx, by exact_mod_cast hx, ?_, hxa, hsa,
    shift hne (show t^2 = 2 + (t^2 - 2) by ring) hb hq₂ h₂⟩
  rw [X_cast]
  exact ⟨_, sq _⟩


/-- The three roots of the cubic on the right-hand side are distinct. -/
theorem distinct_roots (ht : t^3 + t^2 - 2*t - 1 = 0) :
    a t ≠ 0 ∧ b t ≠ 0 ∧ a t ≠ b t := by
  have ha : a t * (4*t^2 + 12*t + 9) = 7 := by
    unfold a
    linear_combination (16*t+16) * ht
  have hb : b t * (8*t^2 - 4*t - 3) = 7 := by
    unfold b
    linear_combination (-64*t+64) * ht
  have hd : (a t - b t) * (-3*t^2 - 9*t - 5) = 28 := by
    unfold a b
    linear_combination (-36*t-72) * ht
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h] at ha
    norm_num at ha
  · rw [h] at hb
    norm_num at hb
  · rw [h, sub_self] at hd
    norm_num at hd

/-- A point on the cubic with the sign convention for halving in Section 2. -/
theorem curve_point (ht : t^3 + t^2 - 2*t - 1 = 0)
    (hsum : m+n ≠ 0) (hne : m ≠ n)
    (h₁ : IsSquare (Q t m n)) (h₂ : IsSquare (Q (t^2 - 2) m n)) :
    ∃ Y p q r : K, Y ≠ 0 ∧ Y^2 = (X m n : K) * ((X m n : K) + a t) *
      ((X m n : K) + b t) ∧ p^2 = (X m n : K) ∧ q^2 = (X m n : K) + a t ∧
      r^2 = (X m n : K) + b t ∧ p*q*r = -Y := by
  obtain ⟨_, hx, ⟨p, hp⟩, ha, ⟨q, hq⟩, hb, ⟨r, hr⟩⟩ :=
    three_squares ht hsum hne h₁ h₂
  rw [← sq] at hp hq hr
  have hy : (-(p*q*r))^2 = (X m n : K) * ((X m n : K) + a t) *
      ((X m n : K) + b t) := by
    rw [neg_sq, mul_pow, mul_pow, ← hp, ← hq, ← hr]
  refine ⟨-(p*q*r), p, q, r, ?_, hy, hp.symm, hq.symm, hr.symm, (neg_neg _).symm⟩
  intro h
  exact mul_ne_zero (mul_ne_zero hx ha) hb (by rw [← hy, h]; norm_num)

end CyclotomicForms.SevenSquareInput

