import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-!
# §3. The product of the Galois conjugates of an ideal class

For an integral ideal, the extension of its norm is contained in the
product of the conjugates by the element norm formula. The absolute norms
of the two ideals agree, so the inclusion is an equality. The norm ideal
of the base field is principal.
-/

open NumberField IsIntegralClosure
open scoped nonZeroDivisors

namespace CyclotomicForms.Section3.RealOrbit23

variable (F : Type) [Field F]
local notation "R" => 𝓞 F
local notation "G" => (R ≃ₐ[ℤ] R)

noncomputable def act (σ : G) : ClassGroup R ≃* ClassGroup R :=
  ClassGroup.mulEquiv σ.toRingEquiv

theorem act_one (a : ClassGroup R) : act F 1 a = a :=
  ClassGroup.map_id a

theorem act_mul (σ τ : G) (a : ClassGroup R) :
    act F (σ * τ) a = act F σ (act F τ a) :=
  (ClassGroup.map_map τ.toRingEquiv.toRingHom τ.injective
    σ.toRingEquiv.toRingHom σ.injective a).symm

variable [NumberField F]

private theorem conjugate_norm (σ : G) (I : Ideal R) :
    Ideal.absNorm (I.map σ) = Ideal.absNorm I := by
  rw [← Ideal.absNorm_relNorm ℤ R (I.map σ), Ideal.relNorm_map_algEquiv, Ideal.absNorm_relNorm]

variable [IsGalois ℚ F]

theorem card_aut : Nat.card G = Module.finrank ℚ F := by
  rw [← Nat.card_congr (galRestrict ℤ ℚ F R).toEquiv, IsGalois.card_aut_eq_finrank]

attribute [local instance] FractionRing.liftAlgebra in
theorem norm_product_equal (I : (Ideal R)⁰) :
    (∏ σ : G, I.val.map σ) = Ideal.map (algebraMap ℤ R) (Ideal.relNorm ℤ I.val) := by
  have : IsGalois (FractionRing ℤ) (FractionRing R) := by
    refine IsGalois.of_equiv_equiv (f := (FractionRing.algEquiv ℤ ℚ).toRingEquiv.symm)
      (g := (FractionRing.algEquiv R F).toRingEquiv.symm) <|
        RingHom.ext fun _ ↦ IsFractionRing.algEquiv_commutes (FractionRing.algEquiv ℤ ℚ).symm
          (FractionRing.algEquiv R F).symm _
  let P := ∏ σ : G, I.val.map σ
  let J := Ideal.map (algebraMap ℤ R) (Ideal.relNorm ℤ I.val)
  have hle : J ≤ P := by
    unfold J P
    rw [Ideal.map_relNorm, Ideal.span_le]
    rintro _ ⟨x,hx,rfl⟩
    simp only [Function.comp_apply]
    rw [Algebra.algebraMap_intNorm_of_isGalois]
    exact Ideal.prod_mem_prod fun σ _ ↦ Ideal.mem_map_of_mem σ hx
  have hp : Ideal.absNorm P = Ideal.absNorm I.val ^ Module.finrank ℚ F := by
    unfold P
    rw [map_prod]
    simp only [conjugate_norm, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      card_aut]
  have hj : Ideal.absNorm J = Ideal.absNorm P := by
    rw [hp]
    unfold J
    rw [Ideal.absNorm_algebraMap, Ideal.absNorm_relNorm, RingOfIntegers.rank]
  obtain ⟨L,hl⟩ := Ideal.dvd_iff_le.mpr hle
  have hne : Ideal.absNorm P ≠ 0 := by
    rw [hp]
    exact pow_ne_zero _ (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr I.property)
  rw [hl,map_mul] at hj
  have hL : Ideal.absNorm L = 1 := mul_left_cancel₀ hne (by rw [hj,mul_one])
  rw [Ideal.absNorm_eq_one_iff] at hL
  change P = J
  rw [hl,hL, ← Ideal.one_eq_top,mul_one]

theorem prod_action (a : ClassGroup R) : ∏ σ : G, act F σ a = 1 := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective a
  let J (σ : G) : (Ideal R)⁰ := ⟨I.val.map σ,
    Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by
      rw [conjugate_norm]
      exact Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr I.property)⟩
  have he (σ : G) : act F σ (ClassGroup.mk0 I) = ClassGroup.mk0 (J σ) :=
    ClassGroup.mulEquiv_mk0 σ.toRingEquiv I
  simp_rw [he]
  rw [← map_prod]
  apply (ClassGroup.mk0_eq_one_iff (∏ σ, J σ).property).mpr
  rw [Submonoid.coe_finsetProd]
  change Submodule.IsPrincipal (∏ σ : G, I.val.map σ)
  rw [norm_product_equal, Ideal.relNorm_int, Ideal.map_span, Set.image_singleton]
  exact ⟨_,rfl⟩

end CyclotomicForms.Section3.RealOrbit23
