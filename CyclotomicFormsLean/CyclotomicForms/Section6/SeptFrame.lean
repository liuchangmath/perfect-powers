import CyclotomicForms.Section6.SeptLocalThree
import CyclotomicForms.Section6.SeptRotate
import CyclotomicForms.Section6.TwentyOneKernel

/-! Passage from a relative cube to a primitive triple with zero sum.
The divisibility conclusion on the new denominator provides a strict descent. -/
namespace CyclotomicForms.Section6.SeptFrame
open NumberField SevenSymmetry TwentyOneBasis
local notation "R" => 𝓞 K
local notation "P" => SeptRotate.F

structure Triple (d C c x y z : R) : Prop where
  sum : x+y+z = 0
  cop : IsCoprime x y
  prod : x*y*z = d*c^3
  div : 3*c ∣ C
  nz : x*y*z ≠ 0
  diff : ¬ (3:R) ∣ x-y

variable {d C c x y z : R}

theorem Triple.rot (h : Triple d C c x y z) : Triple d C c y z x := by
  refine ⟨by linear_combination h.sum,?_,by rw [← h.prod]; ring,h.div,?_,?_⟩
  · rw [eq_neg_of_add_eq_zero_right h.sum]
    simpa only [mul_one] using (h.cop.symm.add_mul_left_right 1).neg_right
  · rw [show y*z*x = x*y*z by ring]
    exact h.nz
  · rintro ⟨t,ht⟩
    exact h.diff ⟨t-y,by linear_combination ht+h.sum⟩

theorem Triple.ne (h : Triple d C c x y z) : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  simpa only [mul_ne_zero_iff,and_assoc] using h.nz

theorem from_forms {A B e : R} (hd : IsUnit d) (hC : C ≠ 0) (h3 : IsCoprime (3:R) B)
    (hp : IsCoprime A B) (hh : A^3+B^3=d*C^3) (ha : A=e*P x y) (hb : B=e*P y x) :
    ∃ c : R, Triple d C c x y (-(x+y)) ∧ C=3*e*(x^2+x*y+y^2)*c := by
  let g := 3*e*(x^2+x*y+y^2)
  have hi : g^3 * (x*y*(-(x+y))) = d*C^3 := by
    rw [← hh,ha,hb]
    unfold g SeptRotate.F
    ring
  have hn : g^3 * (x*y*(-(x+y))) ≠ 0 := hi.symm ▸ mul_ne_zero hd.ne_zero (pow_ne_zero 3 hC)
  have hg : g ∣ C := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    (hd.dvd_mul_left.mp ⟨_,hi.symm⟩)
  obtain ⟨c,hc⟩ := hg
  refine ⟨c,⟨by ring,?_,?_,?_,right_ne_zero_of_mul hn,?_⟩,hc⟩
  · obtain ⟨u,v,huv⟩ := hp
    rw [ha,hb] at huv
    unfold SeptRotate.F at huv
    refine ⟨u*e*(x^2-3*x*y-6*y^2)-v*e*x^2,v*e*(y^2-3*y*x-6*x^2)-u*e*y^2,?_⟩
    linear_combination huv
  · apply mul_left_cancel₀ (left_ne_zero_of_mul hn)
    rw [hi,hc]; ring
  · rw [hc]
    exact mul_dvd_mul_right ((dvd_mul_right (3:R) e).mul_right _) c

  · rintro ⟨a,ha⟩
    have hdv : (3:R) ∣ B := by
      rw [hb,show x = y+3*a by linear_combination ha]
      apply dvd_mul_of_dvd_right
      unfold SeptRotate.F
      exact ⟨-3*y^3-18*a*y^2-27*a^2*y-9*a^3, by ring⟩
    exact SeptLocalThree.prime3.not_isUnit (h3.isUnit_of_dvd' dvd_rfl hdv)

theorem forms {H B e : R}
    (h : 3*f H*(2+w)-f B = f e*(f x-w*f y)^3) :
    9*H-B = e*P x y ∧ B = e*P y x := by
  have he : f (6*H-B) + w*f (3*H) =
      f (e*(x^3-y^3-3*x*y^2)) + w*f (3*e*x*y*(-(x+y))) := by
    simp only [map_mul,map_sub,map_pow,map_ofNat,map_neg,map_add]
    linear_combination h + 3*f e*f x*(f y)^2*w_poly - f e*(f y)^3*w_primitive.pow_eq_one
  obtain ⟨h1,h2⟩ := TwentyOneBasis.unique he
  unfold SeptRotate.F
  constructor
  · linear_combination h1 + h2
  · linear_combination -h1 + 2*h2

end CyclotomicForms.Section6.SeptFrame
