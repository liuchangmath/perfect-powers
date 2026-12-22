import CyclotomicForms.Section3.RealDescent23
import CyclotomicForms.Section3.RealUnits23Count
import CyclotomicForms.Section3.RealUnits23Signs
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits

/-! All totally positive units of the maximal real subfield of ℚ(ζ₂₃) are squares. -/
noncomputable section
namespace CyclotomicForms.Section3
open NumberField NumberField.IsCMField
namespace RealUnits23

variable {K : Type*} [Field K] [NumberField K] {ξ : K}
local notation "K⁺" => maximalRealSubfield K

private theorem small_coprime : ∀ i : Fin 11, Nat.Coprime (i.val + 1) 23 := by decide

private theorem exists_embedding [IsCyclotomicExtension {23} ℚ K]
    (hξ : IsPrimitiveRoot ξ 23) (j : Fin 11) :
    ∃ σ : K →+* ℂ, σ ξ = omega23 ^ (j.val+1) := by
  let h := Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 23)
  let ω : primitiveRoots 23 ℂ :=
    ⟨omega23 ^ (j.val+1), (mem_primitiveRoots (by decide : 0 < 23)).mpr
      (primitive_omega23.pow_of_coprime _ (small_coprime j))⟩
  let e := hξ.embeddingsEquivPrimitiveRoots ℂ h
  exact ⟨(e.symm ω).toRingHom, congrArg Subtype.val (e.apply_symm_apply ω)⟩

variable [IsCMField K]

private theorem real_degree [IsCyclotomicExtension {23} ℚ K] :
    Module.finrank ℚ K⁺ = 11 := by
  have h := Module.finrank_mul_finrank ℚ K⁺ K
  rw [Algebra.IsQuadraticExtension.finrank_eq_two K⁺ K,
    IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 23)),
    Nat.totient_prime (by decide : Nat.Prime 23)] at h
  omega

/-- A primitive root plus its inverse is a real unit, as it is a root of unity
times 1 + ξ², the length-two cyclotomic unit of ξ². -/
private theorem trace_unit (hξ : IsPrimitiveRoot ξ 23) :
    ∃ v : (𝓞 K⁺)ˣ, algebraMap (𝓞 K⁺) K (v : 𝓞 K⁺) = ξ + complexConj K ξ := by
  let a := hξ.toInteger
  have h : IsPrimitiveRoot a 23 := hξ.toInteger_isPrimitiveRoot
  have h2 : IsUnit (1 + a^2) := by
    simpa [Finset.sum_range_succ] using
      (h.pow_of_coprime 2 (by decide)).geom_sum_isUnit (by decide)
        (by decide : Nat.Coprime 2 23)
  have ht : IsUnit (a + a^22) := by
    have he : a^22 * (1 + a^2) = a + a^22 := by
      rw [mul_add, mul_one, ← pow_add, show 22+2 = 23+1 by rfl, pow_succ a 23, h.pow_eq_one,
        one_mul, add_comm]
    exact he ▸ ((h.isUnit (by decide)).pow 22).mul h2
  have hv : algebraMap (𝓞 K) K (ht.unit : 𝓞 K) = ξ + complexConj K ξ := by
    rw [IsUnit.unit_spec, map_add, ← RealDescent23.conj_root hξ]
    rfl
  have hc : complexConj K (algebraMap (𝓞 K) K (ht.unit : 𝓞 K)) =
      algebraMap (𝓞 K) K (ht.unit : 𝓞 K) := by
    rw [hv, map_add, complexConj_apply_apply, add_comm]
  obtain ⟨v,he⟩ := (IsCMField.Units.complexConj_eq_self_iff K ht.unit).mp hc
  exact ⟨v, he.trans hv⟩

omit [IsCMField K] in
private def real_eval (σ : K →+* ℂ) : (𝓞 K⁺)ˣ →* ℝ where
  toFun u := (σ (algebraMap (𝓞 K⁺) K (u : 𝓞 K⁺))).re
  map_one' := by simp
  map_mul' := by
    intro u v
    let τ := (IsTotallyReal.complexEmbedding_isReal
      (σ.comp (algebraMap K⁺ K))).embedding
    simp only [_root_.Units.val_mul, map_mul (algebraMap (𝓞 K⁺) K),
      IsScalarTower.algebraMap_apply (𝓞 K⁺) K⁺ K]
    exact map_mul τ _ _

private theorem positive [IsCyclotomicExtension {23} ℚ K]
    {u : (𝓞 K⁺)ˣ} (hu : ∀ σ : K →+* ℂ,
      0 < (σ (algebraMap (𝓞 K⁺) K (u : 𝓞 K⁺))).re) : IsSquare u := by
  let ξ := IsCyclotomicExtension.zeta 23 ℚ K
  have hξ : IsPrimitiveRoot ξ 23 := IsCyclotomicExtension.zeta_spec 23 ℚ K
  choose σ hσ using exists_embedding hξ
  choose v hv using fun k : Fin 11 => trace_unit (hξ.pow_of_coprime _ (small_coprime k))
  refine square_of_signs (fun j => real_eval (σ j)) real_degree ?_ (fun i => hu (σ i))
  refine singleton_signs _ (-1) ?_ v ?_
  · intro j
    change (σ j (algebraMap (𝓞 K⁺) K ((-1 : (𝓞 K⁺)ˣ) : 𝓞 K⁺))).re = -1
    simp
  · intro j k
    change (σ j (algebraMap (𝓞 K⁺) K (v k : 𝓞 K⁺))).re < 0 ↔ _
    rw [hv k, map_add, complexEmbedding_complexConj, map_pow, hσ, ← pow_mul, Complex.add_re,
      Complex.conj_re, ← two_mul]
    exact omega23_negative j k

end RealUnits23

theorem square_of_positive23 {u : (𝓞 (maximalRealSubfield Field23))ˣ}
    (hu : ∀ σ : Field23 →+* ℂ,
      0 < (σ (algebraMap (𝓞 (maximalRealSubfield Field23)) Field23
        (u : 𝓞 (maximalRealSubfield Field23)))).re) : IsSquare u := by
  have : IsCyclotomicExtension {23} ℚ Field23 := CyclotomicField.isCyclotomicExtension 23 ℚ
  have : IsCMField Field23 := IsCyclotomicExtension.Rat.isCMField Field23 (S := {23})
    ⟨23, Set.mem_singleton _, by decide⟩
  exact RealUnits23.positive hu

end CyclotomicForms.Section3

