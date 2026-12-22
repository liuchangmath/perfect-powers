import CyclotomicForms.Section1.Splitting
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.Algebra.BigOperators.Associated

/-!
# Removing the ramified exponent for split-prime tests (Section 8)

The principal factor is first expressed with an integral denominator. This
makes it possible to reduce at every auxiliary prime different from p, without
needing a map from the fraction field to the residue field.
-/

namespace CyclotomicForms

variable {R : Type*} [CommRing R] {p q ε : ℕ} {x y z : ℤ} {ζ : R}

/-- A primitive p-th root gives p associated to the (p-1)-st power of 1 - ζ. -/
theorem associated_prime_one_sub [IsDomain R] (hp : p.Prime) (ho : Odd p)
    (hζ : IsPrimitiveRoot ζ p) : Associated (p : R) ((1 - ζ) ^ (p - 1)) := by
  have ha : ∀ i : Fin (p - 1), Associated (1 - ζ ^ (i.val + 1)) (1 - ζ) := by
    intro i
    have hc : (i.val + 1).Coprime p :=
      (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
    have h := hζ.associated_sub_one_pow_sub_one_of_coprime hc
    simpa only [neg_sub] using h.symm.neg_left.neg_right
  have hp' := Associated.prod Finset.univ
    (fun i : Fin (p - 1) ↦ 1 - ζ ^ (i.val + 1)) (fun _ ↦ 1 - ζ) (fun i _ ↦ ha i)
  rw [cyclotomic_product_one hp ho hζ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp'
  exact hp'

/-- Choose the residue k without assuming p and q are distinct. -/
theorem exists_shift_exponents (he : ε = 0 ∨ ε = 1) (hn : 1 < q)
    (hq : (p - 1).Coprime q) :
    ∃ k m : ℕ, k < q ∧ (p - 1) * k = ε + q * m := by
  obtain ⟨k, hk, hmod⟩ := Nat.exists_mul_mod_eq_of_coprime ε hq (by omega)
  have hel : ε < q := by omega
  rw [Nat.mod_eq_of_lt hel] at hmod
  refine ⟨k, (p - 1) * k / q, hk, ?_⟩
  rw [← hmod]
  exact (Nat.mod_add_div _ _).symm

variable [IsDedekindDomain R] [CharZero R] [Fintype (ClassGroup R)]

/-- The integral form of the first reduction in Section 8, valid also when q = p. -/
theorem IsSolution.split_shift (h : IsSolution p x y z ε q) (hζ : IsPrimitiveRoot ζ p)
    (hc : q.Coprime (Fintype.card (ClassGroup R))) (hq : (p - 1).Coprime q) :
    ∃ (k m : ℕ) (η : Rˣ) (β : R), k < q ∧ (p - 1) * k = ε + q * m ∧
      ((x : R) + y * ζ) * ((1 - ζ) ^ m) ^ q = (p : R) ^ k * (η : R) * β ^ q := by
  obtain ⟨k, m, hk, hkm⟩ := exists_shift_exponents h.hε h.hn hq
  obtain ⟨u, β, hβ⟩ := h.cyclotomic_factor hζ hc
  obtain ⟨v, hv⟩ := associated_prime_one_sub h.hp h.hodd hζ
  refine ⟨k, m, u * v ^ k, β, hk, hkm, ?_⟩
  calc
    _ = (u : R) * β ^ q * (1 - ζ) ^ ((p - 1) * k) := by
      rw [hβ, hkm, pow_add, Nat.mul_comm q m, pow_mul, mul_assoc]
    _ = _ := by
      rw [pow_mul, ← hv, mul_pow, Units.val_mul, Units.val_pow_eq_pow_val]
      ring

/-- The field equation in Section 8, with arbitrary embedding of R in a field K. -/
theorem IsSolution.split_shift_field {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (h : IsSolution p x y z ε q) (hζ : IsPrimitiveRoot ζ p)
    (hc : q.Coprime (Fintype.card (ClassGroup R))) (hq : (p - 1).Coprime q) :
    ∃ (k : ℕ) (η : Rˣ) (b : K), k < q ∧ (p - 1) * k ≡ ε [MOD q] ∧
      (x : K) + y * algebraMap R K ζ = (p : K) ^ k * algebraMap R K (η : R) * b ^ q := by
  obtain ⟨k, m, η, β, hk, hkm, he⟩ := h.split_shift hζ hc hq
  let f := algebraMap R K
  have hne : f ((1 - ζ) ^ m) ≠ 0 := by
    apply (map_ne_zero_iff f (IsFractionRing.injective R K)).mpr
    exact pow_ne_zero _ (sub_ne_zero.mpr (hζ.ne_one h.hp.one_lt).symm)
  refine ⟨k, η, f β / f ((1 - ζ) ^ m), hk, ?_, ?_⟩
  · rw [hkm]
    simp [Nat.ModEq]
  · rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero q hne)]
    simpa only [map_mul, map_add, map_intCast, map_pow, map_natCast, f] using congrArg f he

end CyclotomicForms
