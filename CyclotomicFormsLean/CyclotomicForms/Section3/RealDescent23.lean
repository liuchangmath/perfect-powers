import CyclotomicForms.Section8.AtRoots
import CyclotomicForms.Section1.Splitting
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Real square tests in the twenty-third cyclotomic field

At a pair of inverse roots the two real factors agree, and the powers of the root
cancel. This gives a square even if one of the local numerators vanishes.
-/

namespace CyclotomicForms.Section3

open NumberField

abbrev Field23 := CyclotomicField 23 ℚ

/-- Integral factorization with the root of unity separated from the real factor.
Conjugation is specified by its action on a generating primitive root. -/
def RealFactor23 (x y : ℤ) (ε : ℕ) : Prop :=
  ∃ (ξ : Field23) (hξ : IsPrimitiveRoot ξ 23) (c : 𝓞 Field23 →+* 𝓞 Field23)
    (k : ℕ) (u β : 𝓞 Field23),
    c hξ.toInteger = hξ.toInteger ^ 22 ∧ c u = u ∧
    (x : 𝓞 Field23) + hξ.toInteger * y =
      (1 - hξ.toInteger)^ε * hξ.toInteger^k * u * β^2

variable {x y : ℤ} {ε ℓ g : ℕ}

private theorem real_square_pair {R : Type*} [CommRing R] {r s x y u a b : R} {k : ℕ}
    (hrs : r * s = 1)
    (hr : x + r * y = (1 - r)^ε * r^k * u * a^2)
    (hs : x + s * y = (1 - s)^ε * s^k * u * b^2) :
    IsSquare ((x^2 + (r+s)*x*y + y^2) * (2-(r+s))^ε) := by
  have he : x^2 + (r+s)*x*y + y^2 = (x + r*y) * (x + s*y) := by
    linear_combination -y^2 * hrs
  have ht : 2-(r+s) = (1-r)*(1-s) := by linear_combination -hrs
  refine (isSquare_iff_exists_sq _).mpr ⟨(2-(r+s))^ε * u * a * b, ?_⟩
  rw [he, hr, hs, ht, mul_pow]
  have hp : r^k * s^k = 1 := by rw [← mul_pow, hrs, one_pow]
  linear_combination ((1-r)^ε * (1-s)^ε * u * a * b)^2 * hp

/-- The local test is valid for every split prime and every primitive root there. -/
theorem RealFactor23.real_squares [Fact ℓ.Prime] (h : RealFactor23 x y ε)
    (hg : IsPrimitiveRoot (g : ZMod ℓ) 23) :
    ∀ i : ℕ, 1 ≤ i → i ≤ 11 →
      let t := (g : ZMod ℓ)^i + (g : ZMod ℓ)^(23-i)
      IsSquare (((x : ZMod ℓ)^2 + t*x*y + (y : ZMod ℓ)^2) * (2-t)^ε) := by
  obtain ⟨ξ,hξ,c,k,u,β,hc,hu,he⟩ := h
  have : IsCyclotomicExtension {23} ℚ Field23 := CyclotomicField.isCyclotomicExtension 23 ℚ
  have hd : 23 ∣ ℓ - 1 := (hg.pow_eq_one_iff_dvd _).mp
    (ZMod.pow_card_sub_one_eq_one (hg.ne_zero (by decide)))
  intro i hl hr
  have hi := hg.pow_of_coprime i ((Nat.coprime_comm).mp
    (((by decide : Nat.Prime 23).coprime_iff_not_dvd).mpr
      fun hd ↦ (by omega : i < 23).not_ge (Nat.le_of_dvd hl hd)))
  obtain ⟨f,hf⟩ := exists_split_evaluation hξ hd hi
  have hp : (g : ZMod ℓ)^i * (g : ZMod ℓ)^(23-i) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le (by omega), hg.pow_eq_one]
  have hc' : f (c hξ.toInteger) = (g : ZMod ℓ)^(23-i) := by
    apply mul_left_cancel₀ (hi.ne_zero (by decide))
    rw [hc, map_pow, hf, ← pow_succ', hi.pow_eq_one, hp]
  have h₁ := congrArg f he
  have h₂ := congrArg f (congrArg c he)
  simp only [map_add, map_intCast, map_mul, map_pow, map_sub, map_one, hf, hu, hc'] at h₁ h₂
  exact real_square_pair hp h₁ h₂

namespace RealDescent23

open NumberField.IsCMField Polynomial

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {23} ℚ K] {ξ : K}

/-- Reduction at the ramified prime sends ξ to 1, hence identifies conjugates. -/
theorem ramified_evaluation (hξ : IsPrimitiveRoot ξ 23) (c : 𝓞 K →+* 𝓞 K)
    (hc : c hξ.toInteger = hξ.toInteger ^ 22) :
    ∃ f : 𝓞 K →+* ZMod 23, ∀ a, f (c a) = f a := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hm : minpoly ℤ hξ.integralPowerBasis.gen = cyclotomic 23 ℤ := by
    rw [hξ.integralPowerBasis_gen, cyclotomic_eq_minpoly hξ (by decide)]
    exact (minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
      RingOfIntegers.coe_injective hξ.toInteger).symm
  have hr : aeval (1 : ZMod 23) (minpoly ℤ hξ.integralPowerBasis.gen) = 0 := by
    rw [hm, aeval_def, eval₂_eq_eval_map, map_cyclotomic, eval_one_cyclotomic_prime]
    exact ZMod.natCast_self 23
  let f := (hξ.integralPowerBasis.lift (1 : ZMod 23) hr).toRingHom
  have hf : f hξ.integralPowerBasis.gen = 1 := hξ.integralPowerBasis.lift_gen _ _
  have he : (f.comp c).toIntAlgHom = f.toIntAlgHom := by
    apply hξ.integralPowerBasis.algHom_ext
    rw [RingHom.toIntAlgHom_apply, RingHom.toIntAlgHom_apply, RingHom.comp_apply, hf,
      hξ.integralPowerBasis_gen, hc, map_pow, ← hξ.integralPowerBasis_gen, hf, one_pow]
  exact ⟨f,fun a ↦ DFunLike.congr_fun he a⟩

variable [IsCMField K]

noncomputable abbrev conjugation (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    𝓞 K →+* 𝓞 K := (ringOfIntegersComplexConj K).toRingEquiv.toRingHom

omit [IsCyclotomicExtension {23} ℚ K] in
theorem conj_conj (v : 𝓞 K) : conjugation K (conjugation K v) = v :=
  RingOfIntegers.ext (complexConj_apply_apply K _)

omit [IsCyclotomicExtension {23} ℚ K] in
theorem conj_root (hξ : IsPrimitiveRoot ξ 23) :
    conjugation K hξ.toInteger = hξ.toInteger ^ 22 := by
  let σ : K →+* ℂ := Classical.choice inferInstance
  have hσ : IsPrimitiveRoot (σ ξ) 23 := hξ.map_of_injective σ.injective
  apply RingOfIntegers.ext
  change complexConj K ξ = algebraMap (𝓞 K) K (hξ.toInteger ^ 22)
  rw [map_pow]
  change complexConj K ξ = ξ ^ 22
  apply σ.injective
  rw [complexEmbedding_complexConj, map_pow]
  apply mul_left_cancel₀ (hσ.ne_zero (by decide))
  rw [Complex.mul_conj', hσ.norm'_eq_one (by decide), Complex.ofReal_one, one_pow,
    ← pow_succ', hσ.pow_eq_one]

/-- The quotient of a unit by its conjugate is a 23rd root, not a negative one.
The torsion bound gives order dividing 46. Reduction modulo 1 - ξ removes the sign. -/
theorem unit_quotient (hξ : IsPrimitiveRoot ξ 23) (u : (𝓞 K)ˣ) :
    ∃ ρ : 𝓞 K, ρ^23 = 1 ∧ (u : 𝓞 K) = ρ * conjugation K u := by
  let r := unitsMulComplexConjInv K u
  let ρ : 𝓞 K := (r.val : 𝓞 K)
  have he : (u : 𝓞 K) = ρ * conjugation K u := by
    change (u : 𝓞 K) = ↑(r.val * unitsComplexConj K u)
    rw [show r.val = u * (unitsComplexConj K u)⁻¹ from rfl, inv_mul_cancel_right]
  refine ⟨ρ,?_,he⟩
  have hcard : Nat.card (NumberField.Units.torsion K) = 46 := by
    change NumberField.Units.torsionOrder K = _
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 23)]
    decide
  have ht : r ^ (23*2) = 1 := by
    rw [show 23 * 2 = 46 by rfl, ← hcard]
    exact pow_card_eq_one'
  have ht' : (ρ^23)^2 = 1 := by
    rw [← pow_mul]
    exact congrArg (fun v : NumberField.Units.torsion K ↦ (v.val : 𝓞 K)) ht
  rcases sq_eq_one_iff.mp ht' with hr | hr
  · exact hr
  obtain ⟨f,hf⟩ := ramified_evaluation hξ (conjugation K) (conj_root hξ)
  have hneg : (1 : ZMod 23) ≠ -1 := by decide
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hfρ : f ρ = 1 := by
    have hu : f u ≠ 0 := (u.isUnit.map f).ne_zero
    apply mul_right_cancel₀ hu
    have hh := congrArg f he
    rw [map_mul, hf] at hh
    rw [one_mul]
    exact hh.symm
  have hf' := congrArg f hr
  rw [map_pow, hfρ, one_pow, map_neg, map_one] at hf'
  exact absurd hf' hneg

/-- Extract a real factor by removing a square root of the conjugation quotient.
The inverse of two modulo 23 is twelve. -/
theorem unit_real_part (hξ : IsPrimitiveRoot ξ 23) (u : (𝓞 K)ˣ) :
    ∃ (k : ℕ) (v : 𝓞 K), conjugation K v = v ∧ (u : 𝓞 K) = hξ.toInteger^k * v := by
  obtain ⟨ρ,hr,he⟩ := unit_quotient hξ u
  have hw := hξ.toInteger_isPrimitiveRoot
  obtain ⟨j,_,hj⟩ := hw.eq_pow_of_pow_eq_one hr
  let v := hξ.toInteger ^ (j*12)
  have hv : v^2 = ρ := by
    dsimp only [v]
    rw [pow_mul, hj, ← pow_mul, show 12*2 = 23+1 by rfl, pow_succ, hr, one_mul]
  have hv' : conjugation K v * v = 1 := by
    dsimp only [v]
    rw [map_pow, conj_root hξ, ← mul_pow, ← pow_succ, hw.pow_eq_one, one_pow]
  have hu : (u : 𝓞 K) = v * (v * conjugation K u) := by
    rw [← mul_assoc, ← sq, hv]
    exact he
  refine ⟨j*12, v * conjugation K u, ?_, hu⟩
  rw [map_mul, conj_conj]
  calc
    _ = conjugation K v * (v * (v * conjugation K u)) := congrArg (conjugation K v * ·) hu
    _ = _ := by rw [← mul_assoc, hv', one_mul]

end RealDescent23

open RealDescent23

/-- Only the parity of the class number is used to obtain the real factorization. -/
theorem real_factor_of_odd_classNumber {z : ℤ} (hs : IsSolution 23 x y z ε 2)
    (hc : Odd (classNumber Field23)) : RealFactor23 x y ε := by
  have : IsCyclotomicExtension {23} ℚ Field23 := CyclotomicField.isCyclotomicExtension 23 ℚ
  have : IsCMField Field23 := IsCyclotomicExtension.Rat.isCMField Field23 (S := {23})
    ⟨23,Set.mem_singleton _,by decide⟩
  let ξ := IsCyclotomicExtension.zeta 23 ℚ Field23
  have hξ : IsPrimitiveRoot ξ 23 := IsCyclotomicExtension.zeta_spec 23 ℚ Field23
  obtain ⟨u,β,hβ⟩ := hs.cyclotomic_factor hξ.toInteger_isPrimitiveRoot
    (Nat.coprime_two_left.mpr hc)
  obtain ⟨k,v,hv,hu⟩ := unit_real_part hξ u
  refine ⟨ξ,hξ,conjugation Field23,k,v,β,conj_root hξ,hv,?_⟩
  rw [mul_comm hξ.toInteger, hβ, hu]
  ring

end CyclotomicForms.Section3
