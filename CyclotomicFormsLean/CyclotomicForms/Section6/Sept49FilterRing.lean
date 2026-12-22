import CyclotomicForms.Section6.SeptLocalThree
import CyclotomicForms.Section6.SevenFilterRing
import CyclotomicForms.Section6.SevenUnit

/-! The Frobenius lift at three and a first-order character on units of ℤ[ζ₇]. -/

namespace CyclotomicForms.Section6.Sept49Filter
open NumberField SevenSymmetry SevenFilter IsCyclotomicExtension
local notation "R" => 𝓞 K
noncomputable section

local instance : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ

abbrev p : Ideal R := Ideal.span {(3 : R)}
abbrev F := R ⧸ p
scoped instance ideal_prime : p.IsPrime :=
  (Ideal.span_singleton_prime SeptLocalThree.prime3.ne_zero).mpr SeptLocalThree.prime3

def ρ : R →+* F := Ideal.Quotient.mk p

theorem red_zero {a : R} : ρ a = 0 ↔ (3:R) ∣ a :=
  (Ideal.Quotient.eq_zero_iff_mem).trans Ideal.mem_span_singleton

theorem zero3 : (3:F) = 0 := by
  rw [← map_ofNat ρ]
  exact red_zero.mpr dvd_rfl

scoped instance char_three : CharP F 3 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr (by simpa using zero3)

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

def fr : K ≃ₐ[ℚ] K :=
  fromZetaAut (primitive.pow_of_coprime 3 (by decide)) (Polynomial.cyclotomic.irreducible_rat
    (by decide))
def φ : R →+* R := RingOfIntegers.mapRingHom fr.toRingEquiv.toRingHom
def conj : R →+* R := RingOfIntegers.mapRingHom kappa.toRingEquiv.toRingHom
abbrev w : R := primitive.toInteger

theorem phi_w : φ w = w^3 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow]
  change fr root = root^3
  exact fromZetaAut_spec (primitive.pow_of_coprime 3 (by decide))
    (Polynomial.cyclotomic.irreducible_rat (by decide))

private theorem red_hom_ext (f g : R →+* F) (h : f w = g w) (x : R) : f x = g x := by
  obtain ⟨v,hv⟩ := represent primitive x
  change x = v.atRoot w at hv
  rw [hv]
  simp only [V.atRoot,map_add,map_mul,map_pow,map_intCast,h]

theorem red_phi (x : R) : ρ (φ x) = (ρ x)^3 := by
  apply red_hom_ext (ρ.comp φ) ((frobenius F 3).comp ρ) _ x
  change ρ (φ w) = (ρ w)^3
  rw [phi_w,map_pow]

theorem red_conj (x : R) : ρ (conj x) = (ρ x)^27 := by
  have hw : conj w = w^6 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow]
    exact kappa_apply
  have he : conj w = φ (φ (φ w)) := by
    rw [hw,phi_w,map_pow,phi_w,map_pow,map_pow,phi_w,← pow_mul,← pow_mul,
      show 3*3*3 = 7*3+6 by decide,pow_add,pow_mul,
      primitive.toInteger_isPrimitiveRoot.pow_eq_one,one_pow,one_mul]
  have hr : ρ (conj x) = ρ (φ (φ (φ x))) :=
    red_hom_ext (ρ.comp conj) (ρ.comp (φ.comp (φ.comp φ))) (congrArg ρ he) x
  rw [hr,red_phi,red_phi,red_phi,← pow_mul,← pow_mul]

theorem cube_add (a b : F) : (a+b)^3 = a^3+b^3 := map_add (frobenius F 3) a b
theorem cube_sub (a b : F) : (a-b)^3 = a^3-b^3 := map_sub (frobenius F 3) a b

theorem cube_nat (a : ℕ) : (a:F)^3 = a := map_natCast (frobenius F 3) a

def u : R := 1+w
def v : R := 1+w+w^2
def q : R := -(w^2+2*w^3+2*w^4+w^5)

private theorem geom : 1+w+w^2+w^3+w^4+w^5+w^6 = 0 := by
  simpa [Finset.sum_range_succ] using primitive.toInteger_isPrimitiveRoot.geom_sum_eq_zero
    (by decide)

theorem q_cube : (ρ q)^3 = ρ q + 1 := by
  have eq : φ q = q+1+3*(w^3+w^4) := by
    simp only [q,map_neg,map_add,map_pow,map_mul,map_ofNat,phi_w]
    linear_combination (-1+w+w^2-2*w^3+2*w^5-2*w^6+w^8-w^9)*geom
  rw [← red_phi,eq,map_add,map_add,map_mul,map_one,map_ofNat,zero3,zero_mul,add_zero]

/-- The character is recorded integrally, so the identity also applies at
nonunits in a primitive triple. -/
def Good (a g : R) : Prop := ∃ h : R, a^3 = φ a + 3*g*φ a + 9*h

theorem good_u : Good u q := by
  refine ⟨0,?_⟩
  simp only [u,q,map_add,map_one,phi_w]
  linear_combination (3*w+3*w^2)*geom

theorem good_v : Good v (-1-q) := by
  refine ⟨0,?_⟩
  simp only [v,q,map_add,map_one,map_pow,phi_w]
  linear_combination (3-3*w^4-3*w^5)*geom

end
end CyclotomicForms.Section6.Sept49Filter
