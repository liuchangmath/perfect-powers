import CyclotomicForms.Section8.Character
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Evaluations at all primitive roots in a split residue field (Section 8)

An integral power basis realizes each primitive root as the reduction of ξ.
The representative of a global unit modulo q-th powers is an explicit input.
No assumption on the valuation of z at ℓ is needed.
-/

namespace CyclotomicForms

open NumberField Polynomial

variable {K : Type*} [Field K] [CharZero K] {p q ε j ℓ : ℕ} [NeZero p]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} {x y z : ℤ}

/-- Each primitive root in the residue field gives an evaluation on all integers of K. -/
theorem exists_split_evaluation (hζ : IsPrimitiveRoot ζ p) [Fact ℓ.Prime]
    (hd : p ∣ ℓ - 1) {u : ZMod ℓ} (hu : IsPrimitiveRoot u p) :
    ∃ f : 𝓞 K →+* ZMod ℓ, f hζ.toInteger = u := by
  have : NeZero (p : ZMod ℓ) := by
    have hℓ : 1 < ℓ := (Fact.out : ℓ.Prime).one_lt
    have hle := Nat.le_of_dvd (by omega : 0 < ℓ - 1) hd
    exact ⟨fun h ↦ (Nat.not_le_of_gt (by omega : p < ℓ))
      (Nat.le_of_dvd (NeZero.pos p) ((ZMod.natCast_eq_zero_iff _ _).mp h))⟩
  have hm : minpoly ℤ hζ.integralPowerBasis.gen = cyclotomic p ℤ := by
    rw [hζ.integralPowerBasis_gen, cyclotomic_eq_minpoly hζ (NeZero.pos p)]
    exact (minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
      RingOfIntegers.coe_injective hζ.toInteger).symm
  have hr : aeval u (minpoly ℤ hζ.integralPowerBasis.gen) = 0 := by
    rw [hm, aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff]
    exact hu
  refine ⟨(hζ.integralPowerBasis.lift u hr).toRingHom, ?_⟩
  rw [← hζ.integralPowerBasis_gen]
  exact hζ.integralPowerBasis.lift_gen u hr

/-- Evaluate the proposed representative as an integral polynomial in ξ. -/
def splitUnit (p : ℕ) (h : ℕ → ℕ) (j : ℕ) {R : Type*} [CommRing R] (ξ : R) : R :=
  (∏ i ∈ Finset.Icc 2 ((p - 1) / 2), (∑ r ∈ Finset.range i, ξ ^ r) ^ h i) * ξ ^ j

theorem map_splitUnit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : ℕ) (h : ℕ → ℕ) (j : ℕ) (ξ : R) :
    f (splitUnit p h j ξ) = splitUnit p h j (f ξ) := by
  simp only [splitUnit, map_mul, map_prod, map_pow, map_sum]

theorem splitUnit_eq_quotients (p : ℕ) (h : ℕ → ℕ) (j : ℕ) [Fact ℓ.Prime]
    {u : ZMod ℓ} (hu : u ≠ 1) :
    splitUnit p h j u = (∏ i ∈ Finset.Icc 2 ((p - 1) / 2),
      ((1 - u ^ i) / (1 - u)) ^ h i) * u ^ j := by
  have ht (i : ℕ) : ∑ r ∈ Finset.range i, u ^ r = (1 - u ^ i) / (1 - u) :=
    (eq_div_iff (sub_ne_zero.mpr hu.symm)).mpr (geom_sum_mul_neg u i)
  simp only [splitUnit, ht]

/-- A projective slope is either (1,t) or the point at infinity (0,1). -/
def IsSplitSlope {ℓ : ℕ} (a b : ZMod ℓ) : Prop := a = 1 ∨ (a = 0 ∧ b = 1)

omit [NeZero p] in
theorem IsSolution.exists_split_slope (h : IsSolution p x y z ε q) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ s : ZMod ℓ, s ≠ 0 ∧ IsSplitSlope (ℓ := ℓ) (s * x) (s * y) := by
  by_cases hx : (x : ZMod ℓ) = 0
  · have hy : (y : ZMod ℓ) ≠ 0 := by
      have hxy : IsCoprime (x : ZMod ℓ) (y : ZMod ℓ) := by
        simpa using (Int.isCoprime_iff_gcd_eq_one.mpr h.hcop).map (Int.castRingHom (ZMod ℓ))
      obtain ⟨a, b, he⟩ := hxy
      intro hz
      simp [hx, hz] at he
    exact ⟨_, inv_ne_zero hy, Or.inr ⟨by rw [hx, mul_zero], inv_mul_cancel₀ hy⟩⟩
  · exact ⟨_, inv_ne_zero hx, Or.inl (inv_mul_cancel₀ hx)⟩

/-- The character criterion exactly at the primitive roots, with a global unit class.
The hypothesis on h and j records that they represent that class. -/
theorem IsSolution.split_character_at_roots [NumberField K] [Fintype (ClassGroup (𝓞 K))]
    (h : IsSolution p x y z ε q) (hζ : IsPrimitiveRoot ζ p)
    (hc : q.Coprime (Fintype.card (ClassGroup (𝓞 K)))) (hq : (p - 1).Coprime q) :
    ∃ (k : ℕ) (η : (𝓞 K)ˣ), k < q ∧ (p - 1) * k ≡ ε [MOD q] ∧
      ∀ (d : ℕ → ℕ) (j : ℕ) (v : (𝓞 K)ˣ),
        (η : 𝓞 K) = splitUnit p d j hζ.toInteger * (v : 𝓞 K) ^ q →
      ∀ {ℓ : ℕ} [Fact ℓ.Prime], p ∣ ℓ - 1 → q ∣ ℓ - 1 →
      ∀ {s a b : ZMod ℓ}, a = s * x → b = s * y →
      ∀ u : ZMod ℓ, IsPrimitiveRoot u p → a + b * u ≠ 0 →
        splitChar q ((a + b * u) / splitUnit p d j u) = splitChar q (s * (p : ZMod ℓ) ^ k) := by
  obtain ⟨k, η, hk, hkm, ht⟩ := h.split_character hζ.toInteger_isPrimitiveRoot hc hq
  refine ⟨k, η, hk, hkm, ?_⟩
  intro d j v hη ℓ hℓ hpd hqd s a b ha hb u hu hnz
  obtain ⟨e, he⟩ : IsUnit (splitUnit p d j hζ.toInteger) := by
    have hη' := η.isUnit
    rw [hη] at hη'
    exact isUnit_of_mul_isUnit_left hη'
  have hrep : η = e * v ^ q := by
    apply Units.ext
    rw [Units.val_mul, Units.val_pow_eq_pow_val, he, hη]
  obtain ⟨f, hf⟩ := exists_split_evaluation hζ hpd hu
  have hs := ht hrep hqd f (by rw [hf]; exact hu.ne_one h.hp.one_lt) ha hb (by rwa [hf])
  rwa [he, map_splitUnit, hf] at hs

end CyclotomicForms
