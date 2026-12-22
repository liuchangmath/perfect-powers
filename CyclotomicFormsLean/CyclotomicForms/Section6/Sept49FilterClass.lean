import CyclotomicForms.Section6.Sept49FilterRing

/-! First-order Frobenius characters distinguish all nine unit classes.
Their Frobenius differences belong to the prime field. -/
namespace CyclotomicForms.Section6.Sept49Filter
open NumberField SevenSymmetry
local notation "R" => 𝓞 K
noncomputable section

local instance : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ

variable {a b g h : R}

theorem Good.mul (ha : Good a g) (hb : Good b h) : Good (a*b) (g+h) := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  refine ⟨s*b^3 + (φ a+3*g*φ a)*t + g*h*φ a*φ b,?_⟩
  rw [mul_pow,map_mul]
  linear_combination b^3*hs + (φ a+3*g*φ a)*ht

theorem Good.pow (ha : Good a g) (n : ℕ) : Good (a^n) (n*g) := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul]
    exact ⟨0,by simp⟩
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul ha

theorem good_cube (x : R) : Good (x^3) 0 := by
  have hd : (3:R) ∣ x^3-φ x := red_zero.mp (by rw [map_sub,map_pow,red_phi,sub_self])
  obtain ⟨s,hs⟩ := hd
  refine ⟨s*(φ x)^2+3*s^2*φ x+3*s^3,?_⟩
  rw [map_pow,show x^3=φ x+3*s by linear_combination hs]
  ring

theorem Good.unique (hg : Good a g) (hh : Good a h) (hne : ρ a ≠ 0) : ρ g = ρ h := by
  obtain ⟨s,hs⟩ := hg
  obtain ⟨t,ht⟩ := hh
  have hd : (3:R) ∣ (g-h)*φ a := by
    refine ⟨t-s,?_⟩
    apply mul_left_cancel₀ SeptLocalThree.prime3.ne_zero
    linear_combination ht - hs
  have he := red_zero.mpr hd
  rw [map_mul,map_sub,red_phi] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (pow_ne_zero 3 hne))

theorem Good.sum {x y z i j k : R} (hx : Good x i) (hy : Good y j) (hz : Good z k)
    (hs : x+y+z=0) :
    ρ x*ρ y*ρ z = ρ i*(ρ x)^3 + ρ j*(ρ y)^3 + ρ k*(ρ z)^3 := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs'⟩ := hy
  obtain ⟨t,ht⟩ := hz
  have he : φ x+φ y+φ z=0 := by rw [← map_add,← map_add,hs,map_zero]
  have hd : (3:R) ∣ x*y*z-(i*φ x+j*φ y+k*φ z) := by
    refine ⟨r+s+t,?_⟩
    apply mul_left_cancel₀ SeptLocalThree.prime3.ne_zero
    linear_combination hr + hs' + ht + he - (x^2+y^2+z^2-x*y-y*z-z*x)*hs
  have h := red_zero.mpr hd
  simp only [map_sub,map_add,map_mul,red_phi] at h
  exact sub_eq_zero.mp h

def unit (i j : ℕ) : R := u^i*v^j
def char (i j : ℕ) : R := i*q+j*(-1-q)

theorem unit_good (i j : ℕ) (X : R) : Good (unit i j * X^3) (char i j) := by
  have h := ((good_u.pow i).mul (good_v.pow j)).mul (good_cube X)
  rw [add_zero] at h
  exact h

theorem unit_isUnit (i j : ℕ) : IsUnit (unit i j) := by
  obtain ⟨U,V,hU,hV⟩ := SevenUnit.explicit_units primitive.toInteger_isPrimitiveRoot
  have hu : IsUnit u := ⟨U,hU⟩
  have hv : IsUnit v := ⟨V,hV⟩
  exact (hu.pow i).mul (hv.pow j)

theorem char_diff (i j : ℕ) :
    (ρ (char i j))^3-ρ (char i j) = (i:F)-j := by
  simp only [char,map_add,map_mul,map_natCast,map_sub,map_neg,map_one,cube_add,cube_sub,
    mul_pow,cube_nat,q_cube]
  ring

theorem char_inj {i j k l : Fin 3} (h : ρ (char i j) = ρ (char k l)) :
    i=k ∧ j=l := by
  have hd : (i.val:F)-j.val = (k.val:F)-l.val := by rw [← char_diff,← char_diff,h]
  simp only [char,map_add,map_mul,map_natCast,map_sub,map_neg,map_one] at h
  have hj : (j.val:F) = l.val := by linear_combination ρ q*hd - h
  have hi : (i.val:F) = k.val := by linear_combination hd + hj
  exact ⟨Fin.ext (CharP.natCast_injOn_Iio F 3 i.isLt k.isLt hi),
    Fin.ext (CharP.natCast_injOn_Iio F 3 j.isLt l.isLt hj)⟩

theorem factor {a b c d : R} (hd : IsUnit d) (h : a*b=d*c^3) (hab : IsCoprime a b) :
    ∃ (i j : Fin 3) (X : R), a = unit i j*X^3 := by
  have : IsPrincipalIdealRing R := classNumber_eq_one_iff.mp (classNumber_seven K)
  have hassoc : Associated (c^3) (a*b) := ⟨hd.unit,by rw [hd.unit_spec,mul_comm,h]⟩
  obtain ⟨v,U,hU⟩ := exists_associated_pow_of_associated_pow_mul hab hassoc
  obtain ⟨i,j,y,hi,hj,hy⟩ := seven_cube_units primitive U
  refine ⟨⟨i,hi⟩,⟨j,hj⟩,y*v,?_⟩
  rw [← hU,hy,mul_pow]
  change _ = ((1+w)^i*(1+w+w^2)^j)*_
  dsimp [w]
  ring

end
end CyclotomicForms.Section6.Sept49Filter
