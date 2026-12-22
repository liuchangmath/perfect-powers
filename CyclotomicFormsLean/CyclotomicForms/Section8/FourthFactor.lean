import CyclotomicForms.Section6.Classes
import CyclotomicForms.Section8.AtRoots
import Mathlib.NumberTheory.NumberField.CMField

/-!
# §8. A fourth-power test for the seventh cyclotomic form

For a unit, reduction at the ramified prime rules out the negative
sign of its conjugation quotient. At a prime splitting the seventh and
fourth roots of unity the quotient has trivial quartic character.
The ramified factor contributes the character of (−1)^ε.
-/

namespace CyclotomicForms.Section8.Fourth

open NumberField NumberField.IsCMField Polynomial

section
variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K] {ξ : K}

/-- Reduction at the ramified prime sends ξ to 1, hence identifies conjugates. -/
private theorem ramified_evaluation (hξ : IsPrimitiveRoot ξ 7) (c : 𝓞 K →+* 𝓞 K)
    (hc : c hξ.toInteger = hξ.toInteger ^ 6) :
    ∃ f : 𝓞 K →+* ZMod 7, ∀ a, f (c a) = f a := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hm : minpoly ℤ hξ.integralPowerBasis.gen = cyclotomic 7 ℤ := by
    rw [hξ.integralPowerBasis_gen, cyclotomic_eq_minpoly hξ (by decide)]
    exact (minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
      RingOfIntegers.coe_injective hξ.toInteger).symm
  have hr : aeval (1 : ZMod 7) (minpoly ℤ hξ.integralPowerBasis.gen) = 0 := by
    rw [hm, aeval_def, eval₂_eq_eval_map, map_cyclotomic, eval_one_cyclotomic_prime]
    exact ZMod.natCast_self 7
  let f := (hξ.integralPowerBasis.lift (1 : ZMod 7) hr).toRingHom
  have hf : f hξ.integralPowerBasis.gen = 1 := hξ.integralPowerBasis.lift_gen _ _
  have he : (f.comp c).toIntAlgHom = f.toIntAlgHom := by
    apply hξ.integralPowerBasis.algHom_ext
    rw [RingHom.toIntAlgHom_apply, RingHom.toIntAlgHom_apply, RingHom.comp_apply, hf,
      hξ.integralPowerBasis_gen, hc, map_pow, ← hξ.integralPowerBasis_gen, hf, one_pow]
  exact ⟨f,fun a ↦ DFunLike.congr_fun he a⟩

variable [IsCMField K]

noncomputable abbrev conjugation (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    𝓞 K →+* 𝓞 K := (ringOfIntegersComplexConj K).toRingEquiv.toRingHom

omit [IsCyclotomicExtension {7} ℚ K] in
theorem conj_root (hξ : IsPrimitiveRoot ξ 7) :
    conjugation K hξ.toInteger = hξ.toInteger ^ 6 := by
  let σ : K →+* ℂ := Classical.choice inferInstance
  have hσ : IsPrimitiveRoot (σ ξ) 7 := hξ.map_of_injective σ.injective
  apply RingOfIntegers.ext
  change complexConj K ξ = algebraMap (𝓞 K) K (hξ.toInteger ^ 6)
  rw [map_pow]
  change complexConj K ξ = ξ ^ 6
  apply σ.injective
  rw [complexEmbedding_complexConj, map_pow]
  apply mul_left_cancel₀ (hσ.ne_zero (by decide))
  rw [Complex.mul_conj', hσ.norm'_eq_one (by decide), Complex.ofReal_one, one_pow,
    ← pow_succ', hσ.pow_eq_one]

/-- The quotient of a unit by its conjugate is a seventh root.
The torsion bound gives order dividing 14. Reduction modulo 1 - ξ removes the sign. -/
theorem unit_quotient (hξ : IsPrimitiveRoot ξ 7) (u : (𝓞 K)ˣ) :
    ∃ ρ : 𝓞 K, ρ^7 = 1 ∧ (u : 𝓞 K) = ρ * conjugation K u := by
  let r := unitsMulComplexConjInv K u
  let ρ : 𝓞 K := (r.val : 𝓞 K)
  have he : (u : 𝓞 K) = ρ * conjugation K u := by
    change (u : 𝓞 K) = ↑(r.val * unitsComplexConj K u)
    rw [show r.val = u * (unitsComplexConj K u)⁻¹ from rfl, inv_mul_cancel_right]
  refine ⟨ρ,?_,he⟩
  have hcard : Nat.card (NumberField.Units.torsion K) = 14 := by
    change NumberField.Units.torsionOrder K = _
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 7)]
    decide
  have ht : r ^ (7*2) = 1 := by
    rw [show 7 * 2 = 14 by rfl, ← hcard]
    exact pow_card_eq_one'
  have ht' : (ρ^7)^2 = 1 := by
    rw [← pow_mul]
    exact congrArg (fun v : NumberField.Units.torsion K ↦ (v.val : 𝓞 K)) ht
  rcases sq_eq_one_iff.mp ht' with hr | hr
  · exact hr
  obtain ⟨f,hf⟩ := ramified_evaluation hξ (conjugation K) (conj_root hξ)
  have hneg : (1 : ZMod 7) ≠ -1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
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

end

variable {x y z : ℤ} {ε ℓ : ℕ} [Fact ℓ.Prime] {t : ZMod ℓ}

private theorem evaluate_character (hd : 28 ∣ ℓ - 1) (ht : IsPrimitiveRoot t 7)
    {X Y u c a b ρ : ZMod ℓ} (hρ : ρ^7 = 1) (hu : u = ρ*c)
    (hX : X = u * a^4 * (1-t)^ε) (hY : Y = c * b^4 * (1-t⁻¹)^ε) :
    X = 0 ∨ Y = 0 ∨ X ^ ((ℓ-1)/4) = ((-1:ZMod ℓ)^ε)^((ℓ-1)/4) * Y ^ ((ℓ-1)/4) := by
  by_cases ha : a = 0
  · exact Or.inl (by simp [hX,ha])
  by_cases hb : b = 0
  · exact Or.inr (Or.inl (by simp [hY,hb]))
  right
  right
  have h4 : 4 * ((ℓ-1)/4) = ℓ-1 := by omega
  have h7 : 7 ∣ (ℓ-1)/4 := by omega
  have root {w : ZMod ℓ} (hw : w^7 = 1) : w^((ℓ-1)/4) = 1 := by
    obtain ⟨k,hk⟩ := h7
    rw [hk,pow_mul,hw,one_pow]
  have fourth {w : ZMod ℓ} (hw : w ≠ 0) : (w^4)^((ℓ-1)/4) = 1 := by
    rw [← pow_mul,h4,ZMod.pow_card_sub_one_eq_one hw]
  have hrt := root (w := t^ε) (by rw [← pow_mul,Nat.mul_comm,pow_mul,ht.pow_eq_one,one_pow])
  have he : (1-t)^ε = (-1)^ε * t^ε * (1-t⁻¹)^ε := by
    have h : 1-t = -1*t*(1-t⁻¹) := by
      linear_combination -mul_inv_cancel₀ (ht.ne_zero (by decide))
    rw [h,mul_pow,mul_pow]
  rw [hX,hY,hu,he]
  simp only [mul_pow,fourth ha,fourth hb,root hρ,hrt,one_mul,mul_one]
  ring

/-- The test allows either numerator to vanish. Thus it imposes no condition
on whether the split prime divides z. -/
theorem quartic_character (hs : IsSolution 7 x y z ε 4)
    (hd : 28 ∣ ℓ - 1) (ht : IsPrimitiveRoot t 7) :
    let X := (x:ZMod ℓ) + t*y
    let Y := (x:ZMod ℓ) + t⁻¹*y
    X = 0 ∨ Y = 0 ∨ X ^ ((ℓ-1)/4) = ((-1:ZMod ℓ)^ε)^((ℓ-1)/4) * Y ^ ((ℓ-1)/4) := by
  let K := CyclotomicField 7 ℚ
  have : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
  have : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {7})
    ⟨7,Set.mem_singleton _,by decide⟩
  let ξ := IsCyclotomicExtension.zeta 7 ℚ K
  have hξ : IsPrimitiveRoot ξ 7 := IsCyclotomicExtension.zeta_spec 7 ℚ K
  obtain ⟨u,β,hβ⟩ := hs.cyclotomic_factor_seven hξ
  obtain ⟨ρ,hρ,hu⟩ := unit_quotient hξ u
  obtain ⟨f,hf⟩ := exists_split_evaluation hξ (by omega : 7 ∣ ℓ - 1) ht
  have hc : f (conjugation K hξ.toInteger) = t⁻¹ := by
    apply mul_left_cancel₀ (ht.ne_zero (by decide))
    rw [conj_root hξ,map_pow,hf,← pow_succ',ht.pow_eq_one,mul_inv_cancel₀ (ht.ne_zero (by decide))]
  have hX := congrArg f hβ
  have hY := congrArg f (congrArg (conjugation K) hβ)
  simp only [map_add,map_intCast,map_mul,map_pow,map_sub,map_one,hf,hc] at hX hY
  dsimp only
  rw [mul_comm t (y:ZMod ℓ),mul_comm t⁻¹ (y:ZMod ℓ)]
  have hr : (f ρ)^7 = 1 := by rw [← map_pow,hρ,map_one]
  have he : f u = f ρ * f (conjugation K u) := by simpa only [map_mul] using congrArg f hu
  exact evaluate_character hd ht hr he hX hY

end CyclotomicForms.Section8.Fourth
