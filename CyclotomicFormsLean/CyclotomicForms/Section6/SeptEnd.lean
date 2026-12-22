import CyclotomicForms.Section6.SeptEndMatch
import CyclotomicForms.Section6.SeptLocalThree

/-! From a primitive triple with an aligned pair of cube classes to the next
point. Keep the product formula for c as well as divisibility by the new
denominator. The mod-three restriction is used only in the final step. -/

namespace CyclotomicForms.Section6.SeptEnd
open NumberField SevenSymmetry
local notation "R" => 𝓞 K

theorem complete {d c x y z e X Y : R} (hd : IsUnit d)
    (hs : x+y+z=0) (hc : IsCoprime x y) (hp : x*y*z=d*c^3) (hn : x*y*z ≠ 0)
    (he : IsUnit e) (hx : x=e*X^3) (hy : y=e*Y^3) :
    ∃ Z : R, Z ≠ 0 ∧ IsCoprime X Y ∧ X^3+Y^3=d*Z^3 ∧
      z= -d*e*Z^3 ∧ c= -e*X*Y*Z := by
  have hdv : e*X*Y ∣ c := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    apply hd.dvd_mul_left.mp
    rw [← hp,hx,hy]
    obtain ⟨u,hu⟩ := he
    refine ⟨↑u⁻¹*z,?_⟩
    have hi : e*(↑u⁻¹:R) = 1 := by rw [← hu,Units.mul_inv]
    linear_combination -(e^2*X^3*Y^3*z) * hi
  obtain ⟨a,ha⟩ := hdv
  have hz : z = -d*e*(-a)^3 := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul hn)
    rw [hp,hx,hy,ha]
    ring
  have ha0 : -a ≠ 0 := by
    intro h
    exact hn (by rw [hz,h]; ring)
  refine ⟨-a,ha0,?_,?_,hz,by rw [ha]; ring⟩
  · rw [hx,hy] at hc
    exact (hc.of_isCoprime_of_dvd_left ((dvd_pow_self X (by decide : 3 ≠ 0)).mul_left _)
      ).of_isCoprime_of_dvd_right ((dvd_pow_self Y (by decide : 3 ≠ 0)).mul_left _)
  · apply mul_left_cancel₀ he.ne_zero
    rw [hx,hy,hz] at hs
    linear_combination hs

theorem ratio {d e x z X Z : R} (he : IsUnit e) (hd : IsUnit d)
    (hZ : Z ≠ 0) (hx : x=e*X^3) (hz : z= -d*e*Z^3) :
    ((X:K)/(Z:K))^3 = -(d:K) * ((x:K)/(z:K)) := by
  have hen : (e:K) ≠ 0 := (he.map (algebraMap R K)).ne_zero
  have hdn : (d:K) ≠ 0 := (hd.map (algebraMap R K)).ne_zero
  have hZn : (Z:K) ≠ 0 := RingOfIntegers.coe_eq_zero_iff.not.mpr hZ
  rw [hx,hz]
  simp only [map_mul,map_pow,map_neg]
  change ((X:K)/(Z:K))^3 =
    -(d:K) * (((e:K)*(X:K)^3) / (-(d:K)*(e:K)*(Z:K)^3))
  field_simp

theorem scale {d δ C c x y z : R} (hd : IsUnit d) (hw : d*δ^3=7)
    (hk : kappa (d:K)=(d:K)) (hs : x+y+z=0) (hc : IsCoprime x y)
    (hp : x*y*z=d*c^3) (hdiv : 3*c ∣ C) (hn : x*y*z ≠ 0)
    (hr : kappa ((x:K)/(z:K)) = (y:K)/(z:K)) (hxy : ¬ (3:R) ∣ x-y) :
    ∃ X Y Z : R, Z≠0 ∧ IsCoprime X Y ∧ X^3+Y^3=d*Z^3 ∧
      kappa ((X:K)/(Z:K))=(Y:K)/(Z:K) ∧ 3*Z ∣ C ∧ (3:R) ∣ Z := by
  obtain ⟨e,X,Y,he,hx,hy⟩ := aligned hd hs hc hp hn hr
  obtain ⟨Z,hZ,hcop,hsum,hz,hc'⟩ := complete hd hs hc hp hn he hx hy
  refine ⟨X,Y,Z,hZ,hcop,hsum,?_,?_,?_⟩
  · apply cube_injective
    rw [← map_pow,ratio he hd hZ hx hz,ratio he hd hZ hy hz,map_mul,map_neg,hk,hr]
  · have hdv : Z ∣ c := by rw [hc']; exact dvd_mul_left _ _
    exact (mul_dvd_mul_left 3 hdv).trans hdiv
  · by_contra h₃
    obtain ⟨q,hq⟩ := SeptLocalThree.equal_mod_three hw hsum h₃
    apply hxy
    rw [hx,hy]
    exact ⟨e*q*(X^2+X*Y+Y^2),by linear_combination e*(X^2+X*Y+Y^2)*hq⟩

end CyclotomicForms.Section6.SeptEnd
