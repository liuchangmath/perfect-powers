import CyclotomicForms.Defs

/-!
# Sufficiency of the Eisenstein parametrization in Theorem 1.1(1)

A Bézout identity makes the primitivity argument work for all exponents, without
assuming unique factorization in the Eisenstein ring.
-/

namespace CyclotomicForms
namespace EisensteinInt

/-- Coprime coefficients away from the ramified prime give coprime conjugates. -/
theorem coprime_conj {a b : ℤ} (hab : Int.gcd a b = 1) (h3 : ¬ (3 : ℤ) ∣ a + b) :
    IsCoprime (mk a b) (conj (mk a b)) := by
  have hprime : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hab
  obtain ⟨s, t, hst⟩ := hprime.coprime_iff_not_dvd.mpr h3
  -- For δ = 1 + 2ω, the two coefficients u + v + uω and -v + uω
  -- express δ as a linear combination of a + bω and its conjugate.
  -- Use δ² = -3 and ω²δ = 1 - ω to lift the second Bézout relation.
  let k := mk (-b * t - s) (-b * t - 2 * s)
  refine ⟨mk t 0 + k * mk (u + v) u, k * mk (-v) u, ?_⟩
  ext <;> simp only [k, conj, add_re, add_im, mul_re, mul_im, one_re, one_im]
  · linear_combination (b * t + 3 * s) * huv + hst
  · linear_combination -(b * t) * huv

@[simp] theorem conj_one : conj 1 = 1 := by
  ext <;> simp [conj]

theorem conj_mul (α β : EisensteinInt) : conj (α * β) = conj α * conj β := by
  ext <;> simp [conj] <;> ring

theorem conj_pow (α : EisensteinInt) (n : ℕ) : conj (α ^ n) = conj α ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, conj_mul, ih, pow_succ]

@[simp] theorem norm_one : norm 1 = 1 := by simp [norm]
@[simp] theorem norm_pi : norm pi = 3 := by norm_num [norm]
@[simp] theorem norm_mk (a b : ℤ) : norm (mk a b) = a ^ 2 - a * b + b ^ 2 := rfl

theorem norm_pow (α : EisensteinInt) (n : ℕ) : norm (α ^ n) = norm α ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, norm_mul, ih, pow_succ]

theorem IsUnit6.norm_eq_one {η : EisensteinInt} (hη : IsUnit6 η) : norm η = 1 := by
  rcases hη with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [norm, pow_two]

theorem IsUnit6.mul_conj_eq_one {η : EisensteinInt} (hη : IsUnit6 η) :
    η * conj η = 1 := by
  rw [mul_conj, hη.norm_eq_one]
  rfl

/-- A rational common divisor of both coefficients must divide the ramified
factor alone, since the other factors are coprime to their conjugates. -/
theorem common_dvd_pi_pow {α η : EisensteinInt} {c : ℤ} {ε n : ℕ}
    (hα : IsCoprime α (conj α)) (hη : IsUnit6 η)
    (hd : mk c 0 ∣ η * pi ^ ε * α ^ n) : mk c 0 ∣ pi ^ ε := by
  have h₁ : mk c 0 ∣ pi ^ ε * α ^ n := by
    convert dvd_mul_of_dvd_left hd (conj η) using 1
    calc
      pi ^ ε * α ^ n = (η * conj η) * (pi ^ ε * α ^ n) := by rw [hη.mul_conj_eq_one, one_mul]
      _ = η * pi ^ ε * α ^ n * conj η := by ring
  have h₂ : mk c 0 ∣ conj pi ^ ε * conj α ^ n := by
    obtain ⟨w, hw⟩ := h₁
    have hc : conj (mk c 0) = mk c 0 := by simp [conj]
    use conj w
    simpa only [conj_mul, conj_pow, hc] using congrArg conj hw
  have h₃ : mk c 0 ∣ pi ^ ε * conj α ^ n := by
    have hp : pi = (-omega) * conj pi := by ext <;> norm_num [conj]
    rw [hp, mul_pow, mul_assoc]
    exact dvd_mul_of_dvd_right h₂ _
  obtain ⟨r, s, hrs⟩ := (hα.pow : IsCoprime (α ^ n) (conj α ^ n))
  have hsum := dvd_add (dvd_mul_of_dvd_left h₁ r) (dvd_mul_of_dvd_left h₃ s)
  convert hsum using 1
  calc
    pi ^ ε = pi ^ ε * (r * α ^ n + s * conj α ^ n) := by rw [hrs, mul_one]
    _ = pi ^ ε * α ^ n * r + pi ^ ε * conj α ^ n * s := by ring

/-- The only units are the six roots of unity listed in the parametrization. -/
theorem isUnit6_of_isUnit {η : EisensteinInt} (h : IsUnit η) : IsUnit6 η := by
  obtain ⟨ν, hν⟩ := isUnit_iff_exists_inv.mp h
  have hprod : norm η * norm ν = 1 := by rw [← norm_mul, hν, norm_one]
  have hpos : 0 < norm ν := lt_of_le_of_ne (norm_nonneg ν) fun he ↦ by
    rw [← he, mul_zero] at hprod
    contradiction
  have hone : norm η = 1 := by
    have hη := norm_nonneg η
    have hn : norm η ≠ 0 := fun he ↦ by rw [he, zero_mul] at hprod; contradiction
    nlinarith
  obtain ⟨a, b⟩ := η
  rw [norm_mk] at hone
  have ha : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg (a - 2 * b)]
  have hb : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (b - 2 * a)]
  have ha' : -1 ≤ a := by nlinarith
  have ha'' : a ≤ 1 := by nlinarith
  have hb' : -1 ≤ b := by nlinarith
  have hb'' : b ≤ 1 := by nlinarith
  interval_cases a <;> interval_cases b <;> norm_num at hone <;> unfold IsUnit6 <;> decide

end EisensteinInt

open EisensteinInt

/-- Every parametrized pair has coprime coordinates, including the ramified case. -/
theorem IsEisensteinParam.gcd_eq_one {x y z : ℤ} {ε n : ℕ}
    (h : IsEisensteinParam x y z ε n) (he : ε = 0 ∨ ε = 1) :
    Int.gcd x y = 1 := by
  obtain ⟨_, _, η, a, b, hη, hab, h3, hxy, _⟩ := h
  refine Int.gcd_eq_one_iff.mpr ?_
  intro c hx hy
  have hd : mk c 0 ∣ mk x y := by
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    use mk u v
    ext <;> simp
  rw [hxy] at hd
  obtain ⟨w, hw⟩ := common_dvd_pi_pow (coprime_conj hab h3) hη hd
  use w.re
  rcases he with rfl | rfl <;> simpa using congrArg re hw

/-- Taking norms gives the equation, with the sign convention for odd exponents. -/
theorem IsEisensteinParam.equation {x y z : ℤ} {ε n : ℕ}
    (h : IsEisensteinParam x y z ε n) :
    F 3 x y = (3 : ℤ) ^ ε * z ^ n := by
  obtain ⟨_, hsign, η, a, b, hη, _, _, hxy, hz⟩ := h
  have hp : |z| ^ n = z ^ n := by
    rcases Nat.even_or_odd n with hn | hn
    · exact hn.pow_abs z
    · rw [abs_of_pos (hsign hn)]
  rw [F_three, ← norm_mk, hxy, norm_mul, norm_mul, norm_pow, norm_pow,
    hη.norm_eq_one, norm_pi, one_mul, norm_mk, ← hz, hp]

/-- Sufficiency in Theorem 1.1(1), including primitivity and all domain restrictions. -/
theorem IsEisensteinParam.isSolution {x y z : ℤ} {ε n : ℕ}
    (h : IsEisensteinParam x y z ε n) (he : ε = 0 ∨ ε = 1) (hn : 1 < n) :
    IsSolution 3 x y z ε n :=
  ⟨by decide, by decide, h.gcd_eq_one he, h.1, he, hn, h.equation⟩

end CyclotomicForms
