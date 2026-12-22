import CyclotomicForms.Defs
import Mathlib.RingTheory.Int.Basic

/-!
# Square classes in the two-isogeny descents, Lemma 7.1

If x = a/b in lowest terms and y² = x(x² + cx + k), clearing denominators
gives two integer factors ab and a² + cab + kb² whose product is a square.
Their gcd divides k. Removing its square leaves a product of coprime integers,
so the square class of x is represented by a signed divisor of k.
-/

namespace CyclotomicForms.Quintic

private theorem common_factor_dvd {a b c k d : ℤ} (hab : Int.gcd a b = 1)
    (hf : d ∣ a * b) (hg : d ∣ a ^ 2 + c * a * b + k * b ^ 2) : d ∣ k := by
  have ha : d ∣ a ^ 3 := by
    convert dvd_sub (dvd_mul_of_dvd_left hg a)
      (dvd_mul_of_dvd_left hf (c * a + k * b)) using 1
    ring
  have hb : d ∣ k * b ^ 3 := by
    convert dvd_sub (dvd_mul_of_dvd_left hg b)
      (dvd_mul_of_dvd_left hf (a + c * b)) using 1
    ring
  obtain ⟨u, v, huv⟩ := ((Int.isCoprime_iff_gcd_eq_one.mpr hab).pow :
    IsCoprime (a ^ 3) (b ^ 3))
  convert dvd_add (dvd_mul_of_dvd_left ha (k * u)) (dvd_mul_of_dvd_left hb v) using 1
  linear_combination -k * huv

/-- The rational abscissa has the square class of a signed divisor of k. -/
theorem squareClass_of_abscissa {x y : ℚ} {c : ℤ} {k : ℕ} (hx : x ≠ 0)
    (h : y ^ 2 = x * (x ^ 2 + c * x + k)) :
    ∃ d : ℕ, d ∣ k ∧ ∃ r : ℚ, x = d * r ^ 2 ∨ -x = d * r ^ 2 := by
  let a := x.num
  let b : ℤ := x.den
  have hb : 0 < b := by dsimp [b]; exact_mod_cast x.den_pos
  have hbr : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hrat : x = (a : ℚ) / b := by simpa [a, b] using x.num_div_den.symm
  have ha : a ≠ 0 := by
    intro he
    exact hx (by rw [hrat, he]; simp)
  have hcop : Int.gcd a b = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
    exact x.reduced
  let t := a ^ 2 + c * a * b + (k : ℤ) * b ^ 2
  obtain ⟨d, u, v, hd, huv, h₁, h₂⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left t (mul_ne_zero ha hb.ne'))
  have hdk : d ∣ k := by
    rw [← Int.natCast_dvd_natCast]
    exact common_factor_dvd (c := c) hcop ⟨u, h₁.trans (mul_comm _ _)⟩
      ⟨v, h₂.trans (mul_comm _ _)⟩
  have hsq : IsSquare (u * v) := by
    have hdr : (d : ℚ) ≠ 0 := by positivity
    have he : (a * b : ℤ) * t = u * v * (d : ℤ) ^ 2 := by rw [h₁, h₂]; ring
    have he' := congrArg (fun s : ℤ ↦ (s : ℚ)) he
    dsimp [t] at he'
    push_cast at he'
    rw [← Rat.isSquare_intCast_iff, isSquare_iff_exists_sq]
    refine ⟨y * b ^ 2 / d, ?_⟩
    rw [Int.cast_mul, div_pow, eq_div_iff (pow_ne_zero 2 hdr), ← he', mul_pow, h, hrat]
    field_simp
  rw [isSquare_iff_exists_sq] at hsq
  obtain ⟨w, hw⟩ := hsq
  obtain ⟨s, hs⟩ := Int.sq_of_gcd_eq_one huv hw
  refine ⟨d, hdk, s / (b : ℚ), ?_⟩
  have h₁' := congrArg (fun r : ℤ ↦ (r : ℚ)) h₁
  push_cast at h₁'
  rw [hrat]
  rcases hs with hs | hs
  · left
    rw [hs, Int.cast_pow] at h₁'
    field_simp
    linear_combination h₁'
  · right
    rw [hs, Int.cast_neg, Int.cast_pow] at h₁'
    field_simp
    linear_combination -h₁'

private theorem class_cases {x y : ℚ} {c : ℤ} {k : ℕ} (hx : x ≠ 0)
    (h : y ^ 2 = x * (x ^ 2 + c * x + k))
    (hd : ∀ d : ℕ, d ∣ k → (∃ i : ℕ, d = i ^ 2) ∨ ∃ i : ℕ, k = d * i ^ 2) :
    IsSquare x ∨ IsSquare ((k : ℚ) / x) ∨ IsSquare (-x) ∨ IsSquare (-((k : ℚ) / x)) := by
  obtain ⟨d, hdk, r, hr⟩ := squareClass_of_abscissa hx h
  have aux (z : ℚ) (hz : z = d * r ^ 2) : IsSquare z ∨ IsSquare ((k : ℚ) / z) := by
    rcases hd d hdk with ⟨i, hi⟩ | ⟨i, hi⟩
    · left
      refine ⟨(i : ℚ) * r, ?_⟩
      rw [hz, hi, Nat.cast_pow]
      ring
    · right
      have hd0 : (d : ℚ) ≠ 0 := by
        intro he
        rcases hr with h1 | h1 <;> rw [he, zero_mul] at h1 <;> simp_all
      refine ⟨(i : ℚ) / r, ?_⟩
      rw [hz, hi, Nat.cast_mul, Nat.cast_pow, mul_div_mul_left _ _ hd0, ← sq, div_pow]
  rcases hr with hr | hr
  · exact (aux x hr).imp_right Or.inl
  · right
    right
    simpa only [div_neg] using aux (-x) hr

/-- Square classes for E₁ and its two-isogenous curve. -/
theorem class125 {x y : ℚ} {c : ℤ} (hx : x ≠ 0) (h : y ^ 2 = x * (x ^ 2 + c * x + 125)) :
    IsSquare x ∨ IsSquare (125 / x) ∨ IsSquare (-x) ∨ IsSquare (-(125 / x)) := by
  have hk : ∀ d : ℕ, d ∣ 125 → (∃ i : ℕ, d = i ^ 2) ∨ ∃ i : ℕ, 125 = d * i ^ 2 := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := (Nat.dvd_prime_pow (m := 3) (by decide : Nat.Prime 5)).mp hd
    interval_cases e
    · exact .inl ⟨1, rfl⟩
    · exact .inr ⟨5, rfl⟩
    · exact .inl ⟨5, rfl⟩
    · exact .inr ⟨1, rfl⟩
  simpa using class_cases (c := c) (y := y) hx (by simpa using h) hk

/-- Square classes for E₀ and its two-isogenous curve. -/
theorem class5 {x y : ℚ} {c : ℤ} (hx : x ≠ 0) (h : y ^ 2 = x * (x ^ 2 + c * x + 5)) :
    IsSquare x ∨ IsSquare (5 / x) ∨ IsSquare (-x) ∨ IsSquare (-(5 / x)) := by
  have hk : ∀ d : ℕ, d ∣ 5 → (∃ i : ℕ, d = i ^ 2) ∨ ∃ i : ℕ, 5 = d * i ^ 2 := by
    intro d hd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with rfl | rfl
    · exact .inl ⟨1, rfl⟩
    · exact .inr ⟨1, rfl⟩
  simpa using class_cases (c := c) (y := y) hx (by simpa using h) hk

end CyclotomicForms.Quintic
