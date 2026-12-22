import CyclotomicForms.Section8.Shift
import Mathlib.FieldTheory.Finite.Basic

/-!
# The necessary split-prime character test (Section 8)

At a fixed auxiliary prime, the same projective scaling is used at every
evaluation. We allow a unit representative modulo q-th powers and impose
the test only when the numerator at that evaluation is nonzero.
-/

namespace CyclotomicForms

variable {p q ε k m ℓ : ℕ} {x y z : ℤ} {R : Type*} [CommRing R] {ζ β : R}
  {η : Rˣ}

/-- Multiplicative character used at a split prime. -/
def splitChar (q : ℕ) (a : ZMod ℓ) : ZMod ℓ := a ^ ((ℓ - 1) / q)

variable [Fact ℓ.Prime]

theorem splitChar_pow (hd : q ∣ ℓ - 1) {a : ZMod ℓ} (ha : a ≠ 0) :
    splitChar q (a ^ q) = 1 := by
  rw [splitChar, ← pow_mul, Nat.mul_div_cancel' hd]
  exact ZMod.pow_card_sub_one_eq_one ha

/-- Cancel the nonzero denominator and all q-th powers in an integral relation. -/
theorem splitChar_eq_of_mul (hq : q ≠ 0) (hd : q ∣ ℓ - 1) {A B C U V : ZMod ℓ}
    (ha : A ≠ 0) (hb : B ≠ 0) (hv : V ≠ 0) (he : A * V^q = C * B * U^q) :
    splitChar q (A / B) = splitChar q C := by
  have hu : U ≠ 0 := by
    intro hu
    rw [hu, zero_pow hq, mul_zero] at he
    exact mul_ne_zero ha (pow_ne_zero q hv) he
  have h := congrArg (splitChar q) he
  have hmul (a b : ZMod ℓ) : splitChar q (a * b) = splitChar q a * splitChar q b :=
    mul_pow a b _
  rw [hmul, hmul, splitChar_pow hd hv, splitChar_pow hd hu, mul_one, mul_one, hmul] at h
  change (A / B) ^ ((ℓ - 1) / q) = _
  rw [div_pow]
  exact (div_eq_iff (pow_ne_zero _ hb)).mpr h

/-- One evaluation of the character. The right hand side is independent of f. -/
theorem splitChar_eq_of_shift (hq : q ≠ 0) (hd : q ∣ ℓ - 1)
    (hshift : ((x : R) + y * ζ) * ((1 - ζ) ^ m) ^ q = (p : R) ^ k * (η : R) * β ^ q)
    {e u : Rˣ} (hη : η = e * u ^ q) (f : R →+* ZMod ℓ) (hf : f ζ ≠ 1)
    {s a b : ZMod ℓ} (ha : a = s * x) (hb : b = s * y)
    (hnz : a + b * f ζ ≠ 0) :
    splitChar q ((a + b * f ζ) / f (e : R)) = splitChar q (s * (p : ZMod ℓ) ^ k) := by
  have hf' : f (e : R) ≠ 0 := (e.isUnit.map f).ne_zero
  have hs := congrArg f hshift
  simp only [hη, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_add, map_intCast,
    map_sub, map_one, map_natCast, map_pow] at hs
  apply splitChar_eq_of_mul (U := f (u : R) * f β) hq hd hnz hf'
    (pow_ne_zero m (sub_ne_zero.mpr hf.symm))
  calc
    _ = s * (((x : ZMod ℓ) + y * f ζ) * ((1 - f ζ) ^ m) ^ q) := by rw [ha, hb]; ring
    _ = _ := by rw [hs, mul_pow]; ring

variable [IsDedekindDomain R] [CharZero R] [Fintype (ClassGroup R)]

/-- A single unit class and shift exponent work simultaneously at all auxiliary
primes and all reductions. This includes q = p and both branches of ε. -/
theorem IsSolution.split_character (h : IsSolution p x y z ε q)
    (hζ : IsPrimitiveRoot ζ p) (hc : q.Coprime (Fintype.card (ClassGroup R)))
    (hq : (p - 1).Coprime q) :
    ∃ (k : ℕ) (η : Rˣ), k < q ∧ (p - 1) * k ≡ ε [MOD q] ∧
      ∀ {e u : Rˣ}, η = e * u ^ q → ∀ {ℓ : ℕ} [Fact ℓ.Prime], q ∣ ℓ - 1 →
      ∀ (f : R →+* ZMod ℓ), f ζ ≠ 1 →
      ∀ {s a b : ZMod ℓ}, a = s * x → b = s * y → a + b * f ζ ≠ 0 →
        splitChar q ((a + b * f ζ) / f (e : R)) = splitChar q (s * (p : ZMod ℓ) ^ k) := by
  obtain ⟨k, m, η, β, hk, hkm, he⟩ := h.split_shift hζ hc hq
  refine ⟨k, η, hk, ?_, ?_⟩
  · rw [hkm]
    simp [Nat.ModEq]
  · intro e u hη ℓ _ hd f hf s a b ha hb hnz
    exact splitChar_eq_of_shift (by have := h.hn; omega) hd he hη f hf ha hb hnz

end CyclotomicForms
