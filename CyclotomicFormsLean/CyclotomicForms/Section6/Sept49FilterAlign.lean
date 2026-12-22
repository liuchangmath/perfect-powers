import CyclotomicForms.Section6.Sept49FilterClass

/-! The local test when one of the three components vanishes modulo three.
The characters of the other two must coincide, so a cyclic rotation
puts a pair of equal cube classes first. -/

namespace CyclotomicForms.Section6.Sept49Filter
open NumberField SevenSymmetry
local notation "R" => 𝓞 K

variable {D c x y z : R}

def Aligned (x y z : R) : Prop :=
  (3:R) ∣ z ∧ ∃ e X Y : R, IsUnit e ∧ x=e*X^3 ∧ y=e*Y^3

theorem cop_rot (hs : x+y+z=0) (hc : IsCoprime x y) : IsCoprime y z := by
  rw [eq_neg_of_add_eq_zero_right hs]
  simpa only [mul_one] using (hc.symm.add_mul_left_right 1).neg_right

theorem triple (hd : IsUnit D) (hs : x+y+z=0) (hc : IsCoprime x y) (hp : x*y*z=D*c^3) :
    ∃ (i j k l m n : Fin 3) (X Y Z : R),
      x=unit i j*X^3 ∧ y=unit k l*Y^3 ∧ z=unit m n*Z^3 ∧
      Good x (char i j) ∧ Good y (char k l) ∧ Good z (char m n) := by
  have hyz := cop_rot hs hc
  have hzx := cop_rot (by linear_combination hs : y+z+x=0) hyz
  obtain ⟨i,j,X,hx⟩ := factor hd (by rw [← mul_assoc,hp] : x*(y*z)=D*c^3)
    (hc.mul_right hzx.symm)
  obtain ⟨k,l,Y,hy⟩ := factor hd (by rw [mul_left_comm,← mul_assoc,hp] : y*(x*z)=D*c^3)
    (hc.symm.mul_right hyz)
  obtain ⟨m,n,Z,hz⟩ := factor hd (by rw [mul_comm,hp] : z*(x*y)=D*c^3)
    (hzx.mul_right hyz.symm)
  refine ⟨i,j,k,l,m,n,X,Y,Z,hx,hy,hz,?_,?_,?_⟩
  · rw [hx]; exact unit_good _ _ _
  · rw [hy]; exact unit_good _ _ _
  · rw [hz]; exact unit_good _ _ _

theorem align_last (hd : IsUnit D) (hs : x+y+z=0) (hc : IsCoprime x y) (hp : x*y*z=D*c^3)
    (hz : (3:R) ∣ z) : Aligned x y z := by
  obtain ⟨i,j,k,l,m,n,X,Y,Z,hx,hy,_,hg,hh,ht⟩ := triple hd hs hc hp
  have he := hg.sum hh ht hs
  have h0 := red_zero.mpr hz
  have h1 : ρ y = -ρ x := by
    have h := congrArg ρ hs
    rw [map_add,map_add,map_zero,h0,add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hne : ρ x ≠ 0 := by
    intro h
    have hy0 : ρ y = 0 := by rw [h1,h,neg_zero]
    exact SeptLocalThree.prime3.not_isUnit
      (hc.isUnit_of_dvd' (red_zero.mp h) (red_zero.mp hy0))
  have heq : ρ (char i j) = ρ (char k l) := by
    rw [h0,h1] at he
    apply mul_right_cancel₀ (pow_ne_zero 3 hne)
    linear_combination -he
  obtain ⟨rfl,rfl⟩ := char_inj heq
  exact ⟨hz,_,X,Y,unit_isUnit _ _,hx,hy⟩

theorem rotate (hd : IsUnit D) (hs : x+y+z=0) (hc : IsCoprime x y) (hp : x*y*z=D*c^3)
    (_hn : x*y*z≠0) (h3 : (3:R) ∣ c) :
    Aligned x y z ∨ Aligned y z x ∨ Aligned z x y := by
  have hdv : (3:R) ∣ x*y*z := hp.symm ▸ (h3.pow (by decide : 3 ≠ 0)).mul_left _
  rcases SeptLocalThree.prime3.dvd_or_dvd hdv with hxy|hz
  · have hyz := cop_rot hs hc
    have hyzx : y+z+x = 0 := by linear_combination hs
    have hzx := cop_rot hyzx hyz
    right
    rcases SeptLocalThree.prime3.dvd_or_dvd hxy with hx|hy
    · exact .inl (align_last hd hyzx hyz (by rw [← hp]; ring : y*z*x=D*c^3) hx)
    · exact .inr (align_last hd (by linear_combination hs) hzx
        (by rw [← hp]; ring : z*x*y=D*c^3) hy)
  exact .inl (align_last hd hs hc hp hz)

end CyclotomicForms.Section6.Sept49Filter
