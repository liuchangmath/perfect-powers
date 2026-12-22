import CyclotomicForms.Section6.SevenScale
import Mathlib.NumberTheory.Cyclotomic.Gal

/-! Fix the field and the two actions that occur in §6. The point
conditions below involve no hidden assumptions about the Galois group. -/
namespace CyclotomicForms.Section6.SevenSymmetry
open IsCyclotomicExtension Polynomial
noncomputable section

abbrev K := CyclotomicField 7 ℚ
local instance : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
def root : K := zeta 7 ℚ K
theorem primitive : IsPrimitiveRoot root 7 := zeta_spec 7 ℚ K

def sigma : K ≃ₐ[ℚ] K :=
  fromZetaAut (primitive.pow_of_coprime 2 (by decide)) (cyclotomic.irreducible_rat (by decide))

def kappa : K ≃ₐ[ℚ] K :=
  fromZetaAut (primitive.pow_of_coprime 6 (by decide)) (cyclotomic.irreducible_rat (by decide))

theorem sigma_apply : sigma root = root^2 :=
  fromZetaAut_spec (primitive.pow_of_coprime 2 (by decide)) (cyclotomic.irreducible_rat (by decide))

theorem kappa_apply : kappa root = root^6 :=
  fromZetaAut_spec (primitive.pow_of_coprime 6 (by decide)) (cyclotomic.irreducible_rat (by decide))

theorem kappa_kappa (a : K) : kappa (kappa a) = a := by
  have hh : kappa.toAlgHom.comp kappa.toAlgHom = AlgHom.id ℚ K := by
    apply (primitive.powerBasis ℚ).algHom_ext
    rw [primitive.powerBasis_gen ℚ]
    change kappa (kappa root) = root
    rw [kappa_apply,map_pow,kappa_apply,← pow_mul,
      show 6*6 = 7*5+1 by decide, pow_succ,pow_mul,primitive.pow_eq_one,one_pow,one_mul]
  exact DFunLike.congr_fun hh a

def SevenReality : Prop :=
  ∀ a b : K, a^3+b^3 = 7 → kappa a = a

def FixedMinor : Prop := SevenFixedMinor root sigma

end
end CyclotomicForms.Section6.SevenSymmetry
