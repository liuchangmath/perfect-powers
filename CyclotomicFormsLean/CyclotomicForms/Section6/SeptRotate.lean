import CyclotomicForms.Section6.SevenSymmetry

/-!
# The three cyclic possibilities on the seventh-field descent

The cross difference of the two cubic forms splits into three bilinear
factors. For a conjugation-invariant ratio, applying the involution again
to either of the last two equalities already fixes one coordinate ratio.
The relation x + y + z = 0 then fixes the other ratio as well.
-/

namespace CyclotomicForms.Section6.SeptRotate
open NumberField SevenSymmetry

def F {R : Type*} [CommRing R] (x y : R) := x^3-y^3-3*x^2*y-6*x*y^2

private theorem cross {x y u v w : K} (ht : u+v+w=0)
    (he : F x y * F v u = F y x * F u v) :
    x*v = y*u ∨ x*w = y*v ∨ x*u = y*w := by
  have hf : F x y * F v u - F y x * F u v =
      9*(x*v-y*u)*(x*w-y*v)*(x*u-y*w) := by
    rw [eq_neg_of_add_eq_zero_right ht]
    unfold F
    ring
  have hzero := hf.symm.trans (sub_eq_zero.mpr he)
  simpa only [mul_eq_zero,sub_eq_zero,show (9:K) ≠ 0 by norm_num,false_or,or_assoc] using hzero

private theorem conj_F (x y : K) : kappa (F x y) = F (kappa x) (kappa y) := by
  simp only [F,map_sub,map_mul,map_pow,map_ofNat]

theorem real {x y z : K} (hs : x+y+z=0) (_hx : x≠0) (_hy : y≠0) (hz : z≠0)
    (he : kappa (F x y)*F y x = kappa (F y x)*F x y) :
    kappa (x/z) = x/z ∧ kappa (y/z) = y/z := by
  have ht : kappa x + kappa y + kappa z = 0 := by rw [← map_add,← map_add,hs,map_zero]
  have he' : F x y * F (kappa y) (kappa x) = F y x * F (kappa x) (kappa y) := by
    rw [← conj_F,← conj_F,mul_comm,← he,mul_comm]
  have hdiff : x*kappa z-z*kappa x + (y*kappa z-z*kappa y) = 0 := by
    linear_combination kappa z * hs - z * ht
  have hreal : x*kappa z = z*kappa x := by
    rcases cross ht he' with h | h | h
    · linear_combination x*ht - kappa x*hs - h
    · have h' := congrArg kappa h
      simp only [map_mul,kappa_kappa] at h'
      linear_combination h-h'
    · have h' := congrArg kappa h
      simp only [map_mul,kappa_kappa] at h'
      linear_combination hdiff + h - h'
  have hzn : kappa z ≠ 0 := (map_ne_zero_iff kappa kappa.injective).mpr hz
  rw [map_div₀,map_div₀,div_eq_div_iff hzn hz,div_eq_div_iff hzn hz]
  constructor
  · linear_combination -hreal
  · linear_combination hreal - hdiff

theorem anti {x y z : K} (hs : x+y+z=0) (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (he : kappa (F x y)*F x y = kappa (F y x)*F y x) :
    kappa (x/z) = y/z ∨ kappa (y/x) = z/x ∨ kappa (z/y) = x/y := by
  have ht : kappa y + kappa x + kappa z = 0 := by
    rw [add_comm (kappa y),← map_add,← map_add,hs,map_zero]
  have he' : F x y * F (kappa x) (kappa y) = F y x * F (kappa y) (kappa x) := by
    rw [← conj_F,← conj_F,mul_comm,he,mul_comm]
  rcases cross ht he' with h | h | h
  · left
    rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff kappa kappa.injective).mpr hz) hz]
    linear_combination kappa x*hs - y*ht - h
  · right; left
    rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff kappa kappa.injective).mpr hx) hx]
    linear_combination x*ht - kappa x*hs - h
  · right; right
    rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff kappa kappa.injective).mpr hy) hy]
    linear_combination -h

end CyclotomicForms.Section6.SeptRotate
