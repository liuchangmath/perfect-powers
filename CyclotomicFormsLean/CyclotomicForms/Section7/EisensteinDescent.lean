import CyclotomicForms.Section7.Eisenstein
import CyclotomicForms.Section1.Reductions

/-!
# Necessity in the Eisenstein parametrization

Strip the ramified prime once if and only if ε = 1. The remaining descent
is isolated as an explicit implication on elements with coprime conjugates.
-/

namespace CyclotomicForms
namespace EisensteinInt

/-- The algebraic power extraction step, with no assumptions about solutions. -/
def PowerDescent : Prop :=
  ∀ {α : EisensteinInt} {m : ℤ} {n : ℕ},
    IsCoprime α (conj α) → norm α = m ^ n → 1 < n →
      ∃ η β : EisensteinInt, IsUnit6 η ∧ α = η * β ^ n

/-- Divisibility of both coordinates is rational divisibility in the ring. -/
theorem int_dvd_mk_iff {a b c : ℤ} :
    mk c 0 ∣ mk a b ↔ c ∣ a ∧ c ∣ b := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨⟨w.re, by simpa using congrArg re hw⟩,
      ⟨w.im, by simpa using congrArg im hw⟩⟩
  · rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
    use mk u v
    ext <;> simp

/-- Multiplying by π maps (a,b) to (a+b,2b-a); the inverse requires 3 ∣ x+y. -/
theorem pi_dvd_mk_iff {x y : ℤ} : pi ∣ mk x y ↔ (3 : ℤ) ∣ x + y := by
  constructor
  · rintro ⟨⟨a, b⟩, hw⟩
    have hx := congrArg re hw
    have hy := congrArg im hw
    simp at hx hy
    exact ⟨b, by omega⟩
  · rintro ⟨b, hb⟩
    use mk (x - b) b
    ext <;> simp
    omega

/-- Primitivity of integer coefficients descends along divisibility. -/
theorem gcd_of_dvd {a b x y : ℤ} (hxy : Int.gcd x y = 1)
    (hd : mk a b ∣ mk x y) : Int.gcd a b = 1 := by
  refine Int.gcd_eq_one_iff.mpr fun c ha hb ↦ ?_
  obtain ⟨hx, hy⟩ := int_dvd_mk_iff.mp ((int_dvd_mk_iff.mpr ⟨ha, hb⟩).trans hd)
  exact Int.gcd_eq_one_iff.mp hxy c hx hy

/-- The condition away from the ramified prime descends along divisibility. -/
theorem three_not_dvd_of_dvd {a b x y : ℤ} (hs : ¬ (3 : ℤ) ∣ x + y)
    (hd : mk a b ∣ mk x y) : ¬ (3 : ℤ) ∣ a + b :=
  fun h ↦ hs (pi_dvd_mk_iff.mp ((pi_dvd_mk_iff.mpr h).trans hd))

end EisensteinInt
open EisensteinInt

variable {x y z : ℤ} {ε n : ℕ}

/-- Remove precisely the ramified factor π^ε from the original Eisenstein integer. -/
theorem IsSolution.strip_pi (h : IsSolution 3 x y z ε n) :
    ∃ a b : ℤ, EisensteinInt.mk x y = pi ^ ε * EisensteinInt.mk a b ∧
      Int.gcd a b = 1 ∧ ¬ (3 : ℤ) ∣ a + b := by
  rcases h.hε with he | he
  · refine ⟨x, y, by rw [he, pow_zero, one_mul], h.hcop, ?_⟩
    intro hs
    have h1 := h.epsilon_eq_one_iff.mpr hs
    omega
  · have hs := h.epsilon_eq_one_iff.mp he
    have hx : ¬ (3 : ℤ) ∣ x := not_dvd_left_of_dvd_sum h.hp h.hcop hs
    obtain ⟨b, hb⟩ := hs
    norm_num at hb
    have hid : EisensteinInt.mk x y = pi * EisensteinInt.mk (x - b) b := by
      ext <;> simp
      omega
    refine ⟨x - b, b, by rw [he, pow_one, hid], gcd_of_dvd h.hcop ?_, ?_⟩
    · rw [hid]
      exact dvd_mul_left _ _
    · simpa using hx

/-- The residual element has coprime conjugates and its norm is exactly z^n. -/
theorem IsSolution.eisenstein_residual (h : IsSolution 3 x y z ε n) :
    ∃ a b : ℤ, EisensteinInt.mk x y = pi ^ ε * EisensteinInt.mk a b ∧
      Int.gcd a b = 1 ∧ ¬ (3 : ℤ) ∣ a + b ∧
      IsCoprime (EisensteinInt.mk a b) (conj (EisensteinInt.mk a b)) ∧
      norm (EisensteinInt.mk a b) = z ^ n := by
  obtain ⟨a, b, hxy, hab, h3⟩ := h.strip_pi
  refine ⟨a, b, hxy, hab, h3, coprime_conj hab h3, ?_⟩
  have heq := h.heq
  rw [F_three, ← norm_mk, hxy, norm_mul, norm_pow, norm_pi] at heq
  exact mul_left_cancel₀ (by positivity : (3 : ℤ) ^ ε ≠ 0) heq

/-- A solution at p = 3 has the sign convention required in Theorem 1.1(1). -/
theorem IsSolution.three_sign (h : IsSolution 3 x y z ε n) (ho : Odd n) : 0 < z := by
  obtain ⟨a, b, _, _, _, _, hz⟩ := h.eisenstein_residual
  have hzp : 0 ≤ z ^ n := hz ▸ norm_nonneg (EisensteinInt.mk a b)
  exact ho.pow_pos_iff.mp (lt_of_le_of_ne hzp (Ne.symm (pow_ne_zero n h.z_ne_zero)))

/-- Necessity in Theorem 1.1(1), given the algebraic power extraction step. -/
theorem IsSolution.eisensteinParam_of_powerDescent (h : IsSolution 3 x y z ε n)
    (hp : PowerDescent) : IsEisensteinParam x y z ε n := by
  obtain ⟨a, b, hxy, hab, h3, hc, hz⟩ := h.eisenstein_residual
  obtain ⟨η, ⟨u, v⟩, hη, hpow⟩ := hp hc hz h.hn
  have hn : n ≠ 0 := ne_of_gt (lt_trans Nat.zero_lt_one h.hn)
  have hd : EisensteinInt.mk u v ∣ EisensteinInt.mk a b := by
    rw [hpow]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ hn) _
  refine ⟨h.hdom, h.three_sign, η, u, v, hη, gcd_of_dvd hab hd,
    three_not_dvd_of_dvd h3 hd, ?_, ?_⟩
  · rw [hxy, hpow]
    ring
  · have hnorm : 0 ≤ u ^ 2 - u * v + v ^ 2 := norm_nonneg (EisensteinInt.mk u v)
    apply (pow_left_inj₀ (abs_nonneg z) hnorm hn).mp
    rw [hpow, norm_mul, hη.norm_eq_one, one_mul, norm_pow, norm_mk] at hz
    rcases Nat.even_or_odd n with he | ho
    · rw [he.pow_abs, hz]
    · rw [abs_of_pos (h.three_sign ho), hz]

end CyclotomicForms
