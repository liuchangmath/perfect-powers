import CyclotomicForms.Section6.CubeFiveZero
import CyclotomicForms.Section6.FiveSymmetry

/-!
# Ratios and strict descent in the fifth cyclotomic field

A common unit cancels from the ratios of the three factors. The cube map
is injective, so conjugation relations on these ratios pass to the new
point. Divisibility by three times its denominator gives strict descent.
-/

namespace CyclotomicForms.Section6.FiveTransfer
open NumberField FiveSymmetry

local instance : IsCyclotomicExtension {5} ℚ K := CyclotomicField.isCyclotomicExtension 5 ℚ

theorem ratio {d e x z X Z : 𝓞 K} (he : IsUnit e) (hd : IsUnit d)
    (hZ : Z ≠ 0) (hx : x=e*X^3) (hz : z= -d*e*Z^3) :
    ((X:K)/(Z:K))^3 = -(d:K) * ((x:K)/(z:K)) := by
  have hen : (e:K) ≠ 0 := (he.map (algebraMap (𝓞 K) K)).ne_zero
  have hdn : (d:K) ≠ 0 := (hd.map (algebraMap (𝓞 K) K)).ne_zero
  have hZn : (Z:K) ≠ 0 := RingOfIntegers.coe_eq_zero_iff.not.mpr hZ
  rw [hx,hz]
  simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow,map_neg]
  change ((X:K)/(Z:K))^3 =
    -(d:K) * (((e:K)*(X:K)^3) / (-(d:K)*(e:K)*(Z:K)^3))
  field_simp

theorem transfer {d e x y z X Y Z : 𝓞 K} (he : IsUnit e) (hd : IsUnit d)
    (hdκ : kappa (d:K) = (d:K)) (hZ : Z ≠ 0)
    (hx : x=e*X^3) (hy : y=e*Y^3) (hz : z= -d*e*Z^3)
    (hr : kappa ((x:K)/(z:K)) = (y:K)/(z:K)) :
    kappa ((X:K)/(Z:K)) = (Y:K)/(Z:K) := by
  apply CubeFiveZero.cube_injective
  rw [← map_pow,ratio he hd hZ hx hz,ratio he hd hZ hy hz,map_mul,map_neg,hdκ,hr]

theorem decrease (C : 𝓞 K) (hC : C ≠ 0) (Z : 𝓞 K) (hZ : Z ≠ 0) (h : 3 * Z ∣ C) :
    (Algebra.norm ℤ Z).natAbs < (Algebra.norm ℤ C).natAbs := by
  have norm3 : Algebra.norm ℤ (3 : 𝓞 K) = 81 := by
    change Algebra.norm ℤ ((3:ℕ) : 𝓞 K) = 81
    rw [Algebra.norm_natCast,RingOfIntegers.rank,
      IsCyclotomicExtension.Rat.finrank 5 K,Nat.totient_prime Nat.prime_five]
    norm_num
  have hn : 0 < (Algebra.norm ℤ C).natAbs :=
    Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hC)
  have hz : 0 < (Algebra.norm ℤ Z).natAbs :=
    Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hZ)
  have hd := Int.natAbs_dvd_natAbs.mpr (map_dvd (Algebra.norm ℤ) h)
  rw [map_mul,norm3,Int.natAbs_mul] at hd
  have hl := Nat.le_of_dvd hn hd
  change 81 * (Algebra.norm ℤ Z).natAbs ≤ (Algebra.norm ℤ C).natAbs at hl
  omega

end CyclotomicForms.Section6.FiveTransfer
