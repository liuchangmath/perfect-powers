import CyclotomicForms.Defs
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Elementary reductions for the homogeneous form

The geometric-sum expression works even on the excluded line x + y = 0.
For solutions, an exact valuation at the index prime determines ε.
-/

namespace CyclotomicForms

open Finset

variable {p ℓ ε n : ℕ} {x y z : ℤ}

/-- An alternative ordering of the terms in the defining sum. -/
lemma F_eq_geom_sum (p : ℕ) (x y : ℤ) :
    F p x y = ∑ i ∈ range p, x ^ i * (-y) ^ (p - 1 - i) := by
  rw [geom_sum₂_comm, F]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [neg_eq_neg_one_mul y, mul_pow]
  ring

lemma add_mul_F (hp : Odd p) (x y : ℤ) :
    (x + y) * F p x y = x ^ p + y ^ p := by
  rw [mul_comm, F_eq_geom_sum, ← sub_neg_eq_add, geom_sum₂_mul, hp.neg_pow, sub_neg_eq_add]

lemma F_neg_neg (hp : Odd p) (x y : ℤ) : F p (-x) (-y) = F p x y := by
  have he : Even (p - 1) := Nat.Odd.sub_odd hp odd_one
  rw [F_eq_geom_sum, F_eq_geom_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  have e : i + (p - 1 - i) = p - 1 := by omega
  rw [neg_eq_neg_one_mul x, neg_eq_neg_one_mul (-y), mul_pow, mul_pow, mul_mul_mul_comm,
    ← pow_add, e, he.neg_one_pow, one_mul]

lemma F_swap (hp : Odd p) (x y : ℤ) : F p y x = F p x y := by
  rw [← F_neg_neg hp x y, F_eq_geom_sum, F_eq_geom_sum, neg_neg, geom_sum₂_comm]

lemma IsSolution.swap (h : IsSolution p x y z ε n) : IsSolution p y x z ε n := by
  refine ⟨h.hp, h.hodd, ?_, ?_, h.hε, h.hn, ?_⟩
  · rw [Int.gcd_comm, h.hcop]
  · rw [mul_comm y x, add_comm y x]
    exact h.hdom
  · rw [F_swap h.hodd, h.heq]

lemma IsSolution.neg_neg (h : IsSolution p x y z ε n) : IsSolution p (-x) (-y) z ε n := by
  refine ⟨h.hp, h.hodd, ?_, ?_, h.hε, h.hn, ?_⟩
  · simpa [Int.gcd_def] using h.hcop
  · rw [neg_mul_neg, ← neg_add, mul_neg, neg_ne_zero]
    exact h.hdom
  · rw [F_neg_neg h.hodd, h.heq]

/-- If the sum is a unit modulo p, Fermat's little theorem gives the residue of F. -/
lemma F_modEq_one (hp : p.Prime) (ho : Odd p) (hs : ¬ (p : ℤ) ∣ x + y) :
    F p x y ≡ 1 [ZMOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : ((x + y : ℤ) : ZMod p) ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hs
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  apply mul_left_cancel₀ hn
  rw [← Int.cast_mul, add_mul_F ho, Int.cast_add, Int.cast_pow, Int.cast_pow, ZMod.pow_card,
    ZMod.pow_card, Int.cast_one, mul_one, Int.cast_add]

/-- No prime dividing x+y divides the first coordinate of a primitive pair. -/
lemma not_dvd_left_of_dvd_sum (hl : ℓ.Prime) (hc : Int.gcd x y = 1)
    (hs : (ℓ : ℤ) ∣ x + y) : ¬ (ℓ : ℤ) ∣ x := by
  intro hx
  have hy : (ℓ : ℤ) ∣ y := (dvd_add_right hx).mp hs
  have hd := Int.dvd_coe_gcd hx hy
  rw [hc] at hd
  exact (Nat.prime_iff_prime_int.mp hl).not_dvd_one (by simpa using hd)

/-- The exact lifting step is mathlib's prime-index geometric-sum valuation. -/
lemma emultiplicity_F_eq_one (hp : p.Prime) (ho : Odd p) (hc : Int.gcd x y = 1)
    (hs : (p : ℤ) ∣ x + y) : emultiplicity (p : ℤ) (F p x y) = 1 := by
  rw [F_eq_geom_sum]
  apply emultiplicity_geom_sum₂_eq_one (Nat.prime_iff_prime_int.mp hp) ho
  · rwa [sub_neg_eq_add]
  · exact not_dvd_left_of_dvd_sum hp hc hs

lemma prime_dvd_F_iff (hp : p.Prime) (ho : Odd p) :
    (p : ℤ) ∣ F p x y ↔ (p : ℤ) ∣ x + y := by
  constructor
  · intro hf
    by_contra hs
    exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one ((F_modEq_one hp ho hs).dvd_iff.mp hf)
  · intro hs
    rw [F_eq_geom_sum]
    apply dvd_geom_sum₂_self
    rwa [sub_neg_eq_add]

lemma IsSolution.prime_not_dvd_z (h : IsSolution p x y z ε n) : ¬ (p : ℤ) ∣ z := by
  intro hd
  have h2 : (p : ℤ) ^ 2 ∣ F p x y := by
    rw [h.heq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd_of_le hd h.hn) _
  have hs := (prime_dvd_F_iff h.hp h.hodd).mp ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h2)
  have hm := emultiplicity_F_eq_one h.hp h.hodd h.hcop hs
  rw [← Nat.cast_one] at hm
  exact (emultiplicity_eq_coe.mp hm).2 h2

/-- Equation (2), including both branches ε = 0 and ε = 1. -/
lemma IsSolution.epsilon_eq_one_iff (h : IsSolution p x y z ε n) :
    ε = 1 ↔ (p : ℤ) ∣ x + y := by
  rw [← prime_dvd_F_iff h.hp h.hodd, h.heq]
  rcases h.hε with he | he
  · rw [he, pow_zero, one_mul]
    exact iff_of_false (by decide)
      (fun hd ↦ h.prime_not_dvd_z ((Nat.prime_iff_prime_int.mp h.hp).dvd_of_dvd_pow hd))
  · rw [he, pow_one]
    exact iff_of_true rfl (dvd_mul_right _ _)

lemma IsSolution.z_ne_zero (h : IsSolution p x y z ε n) : z ≠ 0 := by
  rintro rfl
  exact h.prime_not_dvd_z (dvd_zero _)

lemma IsSolution.dvd_F_of_dvd_z (h : IsSolution p x y z ε n)
    (hd : (ℓ : ℤ) ∣ z) : (ℓ : ℤ) ∣ F p x y := by
  rw [h.heq]
  exact dvd_mul_of_dvd_right (hd.pow (by have := h.hn; omega)) _

lemma IsSolution.not_dvd_x (h : IsSolution p x y z ε n)
    (hl : ℓ.Prime) (hd : (ℓ : ℤ) ∣ z) : ¬ (ℓ : ℤ) ∣ x := by
  intro hx
  have hsum : (ℓ : ℤ) ∣ x ^ p + y ^ p := by
    rw [← add_mul_F h.hodd]
    exact dvd_mul_of_dvd_right (h.dvd_F_of_dvd_z hd) _
  have hy := (Nat.prime_iff_prime_int.mp hl).dvd_of_dvd_pow
    ((dvd_add_right (hx.pow h.hp.ne_zero)).mp hsum)
  exact not_dvd_left_of_dvd_sum hl h.hcop (dvd_add hx hy) hx

lemma IsSolution.not_dvd_sum (h : IsSolution p x y z ε n)
    (hl : ℓ.Prime) (hd : (ℓ : ℤ) ∣ z) : ¬ (ℓ : ℤ) ∣ x + y := by
  intro hs
  have hne : ¬ (ℓ : ℤ) ∣ (p : ℤ) := by
    rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hl h.hp]
    rintro rfl
    exact h.prime_not_dvd_z hd
  have hf := h.dvd_F_of_dvd_z hd
  rw [F_eq_geom_sum] at hf
  exact not_dvd_geom_sum₂ (Nat.prime_iff_prime_int.mp hl) (by rwa [sub_neg_eq_add])
    (h.not_dvd_x hl hd) hne hf

/-- The class of -x/y modulo any prime factor of z has exact order p. -/
lemma IsSolution.orderOf_neg_div (h : IsSolution p x y z ε n)
    [hℓ : Fact ℓ.Prime] (hd : (ℓ : ℤ) ∣ z) : orderOf (-(x : ZMod ℓ) / (y : ZMod ℓ)) = p := by
  let : Fact p.Prime := ⟨h.hp⟩
  have hl := hℓ.out
  have hy : (y : ZMod ℓ) ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h.swap.not_dvd_x hl hd)
  apply orderOf_eq_prime
  · have hd' : (ℓ : ℤ) ∣ x ^ p + y ^ p := by
      rw [← add_mul_F h.hodd]
      exact dvd_mul_of_dvd_right (h.dvd_F_of_dvd_z hd) _
    have hs := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd'
    rw [Int.cast_add, Int.cast_pow, Int.cast_pow] at hs
    rw [div_pow, h.hodd.neg_pow, div_eq_iff (pow_ne_zero p hy), one_mul]
    exact (neg_eq_of_add_eq_zero_right hs)
  · intro h1
    rw [div_eq_iff hy, one_mul] at h1
    apply h.not_dvd_sum hl hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, ← h1, add_neg_cancel]

lemma IsSolution.prime_factor_modEq_one (h : IsSolution p x y z ε n)
    (hl : ℓ.Prime) (hd : (ℓ : ℤ) ∣ z) : ℓ ≡ 1 [MOD 2 * p] := by
  let : Fact ℓ.Prime := ⟨hl⟩
  have hx : (x : ZMod ℓ) ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h.not_dvd_x hl hd)
  have hy : (y : ZMod ℓ) ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h.swap.not_dvd_x hl hd)
  have hd' : p ∣ ℓ - 1 := by
    have ho := h.orderOf_neg_div hd
    exact ho ▸ orderOf_dvd_of_pow_eq_one
      (ZMod.pow_card_sub_one_eq_one (div_ne_zero (neg_ne_zero.mpr hx) hy))
  have ho : Odd ℓ := by
    apply hl.odd_of_ne_two
    intro e
    rw [e] at hd'
    exact h.hp.not_dvd_one hd'
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' hl.one_lt.le]
  exact h.hodd.coprime_two_left.mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (Nat.Odd.sub_odd ho odd_one)) hd'

/-- Equation (3) follows multiplicatively from the prime-factor congruence. -/
lemma IsSolution.natAbs_modEq_one (h : IsSolution p x y z ε n) :
    z.natAbs ≡ 1 [MOD 2 * p] := by
  have aux : ∀ m : ℕ, m ∣ z.natAbs → m ≡ 1 [MOD 2 * p] := by
    apply induction_on_primes
    · intro hd
      exact (h.z_ne_zero (by simpa using hd)).elim
    · exact fun _ ↦ Nat.ModEq.refl _
    · intro l m hl ih hd
      have dl : l ∣ z.natAbs := (dvd_mul_right _ _).trans hd
      have dm : m ∣ z.natAbs := (dvd_mul_left _ _).trans hd
      have dl' : (l : ℤ) ∣ z := by rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
      simpa only [one_mul] using (h.prime_factor_modEq_one hl dl').mul (ih dm)
  exact aux _ dvd_rfl

lemma IsSolution.natAbs_lower_bound (h : IsSolution p x y z ε n) (hz : 1 < z.natAbs) :
    2 * p + 1 ≤ z.natAbs := by
  have hd := (Nat.modEq_iff_dvd' hz.le).mp h.natAbs_modEq_one.symm
  have := Nat.le_of_dvd (by omega : 0 < z.natAbs - 1) hd
  omega

end CyclotomicForms
