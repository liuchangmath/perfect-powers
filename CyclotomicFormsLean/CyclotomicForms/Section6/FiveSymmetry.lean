import CyclotomicForms.Section6.CubeUnitFive
import Mathlib.NumberTheory.Cyclotomic.Gal

/-! Fix the field and the two actions that occur in §6. The point
conditions below involve no hidden assumptions about the Galois group. -/
namespace CyclotomicForms.Section6.FiveSymmetry
open IsCyclotomicExtension Polynomial
noncomputable section

abbrev K := CyclotomicField 5 ℚ
local instance : IsCyclotomicExtension {5} ℚ K := CyclotomicField.isCyclotomicExtension 5 ℚ
def root : K := zeta 5 ℚ K
theorem primitive : IsPrimitiveRoot root 5 := zeta_spec 5 ℚ K

def sigma : K ≃ₐ[ℚ] K :=
  fromZetaAut (primitive.pow_of_coprime 2 (by decide)) (cyclotomic.irreducible_rat (by decide))

def kappa : K ≃ₐ[ℚ] K :=
  fromZetaAut (primitive.pow_of_coprime 4 (by decide)) (cyclotomic.irreducible_rat (by decide))

theorem sigma_apply : sigma root = root^2 :=
  fromZetaAut_spec (primitive.pow_of_coprime 2 (by decide)) (cyclotomic.irreducible_rat (by decide))

theorem kappa_apply : kappa root = root^4 :=
  fromZetaAut_spec (primitive.pow_of_coprime 4 (by decide)) (cyclotomic.irreducible_rat (by decide))

theorem kappa_kappa (a : K) : kappa (kappa a) = a := by
  have hh : kappa.toAlgHom.comp kappa.toAlgHom = AlgHom.id ℚ K := by
    apply (primitive.powerBasis ℚ).algHom_ext
    rw [primitive.powerBasis_gen ℚ]
    change kappa (kappa root) = root
    rw [kappa_apply,map_pow,kappa_apply,← pow_mul,
      show 4*4 = 5*3+1 by decide, pow_succ,pow_mul,primitive.pow_eq_one,one_pow,one_mul]
  exact DFunLike.congr_fun hh a

/-- No real affine point on E(φ⁻¹), since φ⁻¹ = ξ + ξ⁴. -/
def RealFifthCurve : Prop :=
  ∀ u v : K, kappa u = u → kappa v = v → u^3+v^3 ≠ root+root^4

/-- An affine formulation of the reality of all K-points of E(1).
Interchanging the variables also gives reality of the second coordinate. -/
def FermatReality : Prop :=
  ∀ a b : K, a^3+b^3 = 1 → kappa a = a

end
end CyclotomicForms.Section6.FiveSymmetry
