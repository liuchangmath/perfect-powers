import CyclotomicForms.Section6.FiveRotate
import CyclotomicForms.Section6.FifteenKernel

/-! Passage from a relative cube to a primitive triple with zero sum.
The divisibility conclusion on the new denominator provides a strict descent. -/
namespace CyclotomicForms.Section6.FiveFrame
open NumberField FiveSymmetry FifteenBasis
local notation "R" => 𝓞 K
local notation "P" => FiveRotate.F

structure Triple (d C c x y z : R) : Prop where
  sum : x+y+z = 0
  cop : IsCoprime x y
  prod : x*y*z = d*c^3
  div : 3*c ∣ C
  nz : x*y*z ≠ 0

variable {d C c x y z : R}

theorem Triple.rot (h : Triple d C c x y z) : Triple d C c y z x := by
  refine ⟨by linear_combination h.sum,?_,by rw [← h.prod]; ring,h.div,?_⟩
  · rw [eq_neg_of_add_eq_zero_right h.sum]
    simpa only [mul_one] using (h.cop.symm.add_mul_left_right 1).neg_right
  · rw [show y*z*x = x*y*z by ring]
    exact h.nz

theorem Triple.ne (h : Triple d C c x y z) : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  simpa only [mul_ne_zero_iff,and_assoc] using h.nz

theorem Triple.scale (h : Triple d C c x y z) (hd : IsUnit d)
    {e X Y : R} (he : IsUnit e) (hx : x = e*X^3) (hy : y = e*Y^3) :
    ∃ Z : R, Z ≠ 0 ∧ 3*Z ∣ C ∧ IsCoprime X Y ∧ X^3+Y^3 = d*Z^3 ∧ z = -d*e*Z^3 := by
  have hdv : e*X*Y ∣ c := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    apply hd.dvd_mul_left.mp
    rw [← h.prod,hx,hy]
    obtain ⟨u,hu⟩ := he
    refine ⟨↑u⁻¹*z,?_⟩
    have hi : e*(↑u⁻¹:R) = 1 := by rw [← hu,Units.mul_inv]
    linear_combination -(e^2*X^3*Y^3*z) * hi
  obtain ⟨a,ha⟩ := hdv
  have hz : z = -d*e*(-a)^3 := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul h.nz)
    rw [h.prod,hx,hy,ha]
    ring
  have ha0 : -a ≠ 0 := by
    intro hn
    exact h.ne.2.2 (by rw [hz,hn]; ring)
  have hc : -a ∣ c := by rw [ha]; exact neg_dvd.mpr (dvd_mul_left _ _)
  refine ⟨-a,ha0,(mul_dvd_mul_left 3 hc).trans h.div,?_,?_,hz⟩
  · have hxy := h.cop
    rw [hx,hy] at hxy
    exact (hxy.of_isCoprime_of_dvd_left ((dvd_pow_self X (by decide : 3 ≠ 0)).mul_left _)
      ).of_isCoprime_of_dvd_right ((dvd_pow_self Y (by decide : 3 ≠ 0)).mul_left _)
  · apply mul_left_cancel₀ he.ne_zero
    have hs := h.sum
    rw [hx,hy,hz] at hs
    linear_combination hs

theorem from_forms {A B e : R} (hd : IsUnit d) (hC : C ≠ 0)
    (hp : IsCoprime A B) (hh : A^3+B^3=d*C^3) (ha : A=e*P x y) (hb : B=e*P y x) :
    ∃ c : R, Triple d C c x y (-(x+y)) := by
  let g := 3*e*(x^2+x*y+y^2)
  have hi : g^3 * (x*y*(-(x+y))) = d*C^3 := by
    rw [← hh,ha,hb]
    unfold g FiveRotate.F
    ring
  have hn : g^3 * (x*y*(-(x+y))) ≠ 0 := hi.symm ▸ mul_ne_zero hd.ne_zero (pow_ne_zero 3 hC)
  have hg : g ∣ C := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    (hd.dvd_mul_left.mp ⟨_,hi.symm⟩)
  obtain ⟨c,hc⟩ := hg
  refine ⟨c,by ring,?_,?_,?_,right_ne_zero_of_mul hn⟩
  · obtain ⟨u,v,huv⟩ := hp
    rw [ha,hb] at huv
    unfold FiveRotate.F at huv
    refine ⟨u*e*(x^2-3*x*y-6*y^2)-v*e*x^2,v*e*(y^2-3*y*x-6*x^2)-u*e*y^2,?_⟩
    linear_combination huv
  · apply mul_left_cancel₀ (left_ne_zero_of_mul hn)
    rw [hi,hc]; ring
  · rw [hc]
    exact mul_dvd_mul_right ((dvd_mul_right (3:R) e).mul_right _) c

theorem forms {H B e : R}
    (h : 3*f H*(2+w)-f B = f e*(f x-w*f y)^3) :
    9*H-B = e*P x y ∧ B = e*P y x := by
  have he : f (6*H-B) + w*f (3*H) =
      f (e*(x^3-y^3-3*x*y^2)) + w*f (3*e*x*y*(-(x+y))) := by
    simp only [map_mul,map_sub,map_pow,map_ofNat,map_neg,map_add]
    linear_combination h + 3*f e*f x*(f y)^2*w_poly - f e*(f y)^3*w_primitive.pow_eq_one
  obtain ⟨h1,h2⟩ := FifteenBasis.unique he
  unfold FiveRotate.F
  constructor
  · linear_combination h1 + h2
  · linear_combination -h1 + 2*h2

end CyclotomicForms.Section6.FiveFrame
