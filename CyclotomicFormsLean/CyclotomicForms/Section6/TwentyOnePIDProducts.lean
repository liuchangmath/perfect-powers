import CyclotomicForms.Section1.CyclotomicProduct

/-!
# Products of generators at conductor 21

Pairing the conjugates by the eighth power fixes the seventh root and
interchanges the two cube roots. For the generator of norm 64 we instead
pair each seventh root with its inverse. Each resulting product reduces
to the homogeneous product formula for the seventh roots of unity.
-/

namespace CyclotomicForms.Section6.TwentyOne

open Finset

/-- Representatives of 1 through 6 modulo 7, all prime to 21. -/
def rep (i : Fin 6) : ℕ :=
  if i.val + 1 = 3 ∨ i.val + 1 = 6 then i.val + 8 else i.val + 1

theorem rep_coprime : ∀ i, (rep i).Coprime 21 := by decide

variable {R : Type*} [CommRing R] [IsDomain R] {z y : R}

def pairedProduct (z : R) (g : R → R) (m : ℕ) : R :=
  ∏ i : Fin 6, g (z ^ rep i) * g ((z ^ rep i)^m)

omit [IsDomain R] in
private theorem paired_reduce (hz : IsPrimitiveRoot z 21) (g H : R → R) (m : ℕ)
    (hp : ∀ a, IsPrimitiveRoot a 21 → g a * g (a^m) = H (a^3)) :
    pairedProduct z g m = ∏ i : Fin 6, H ((z^3)^(i.val+1)) := by
  apply prod_congr rfl
  intro i _
  rw [hp _ (hz.pow_of_coprime _ (rep_coprime i))]
  congr 1
  rw [← pow_mul,← pow_mul]
  unfold rep
  split
  · rw [show (i.val+8)*3 = 21 + 3*(i.val+1) by omega, pow_add,hz.pow_eq_one,one_mul]
  · rw [mul_comm]

omit [IsDomain R] in
private theorem root_prod (hy : IsPrimitiveRoot y 7) :
    (∏ i : Fin 6, y^(i.val+1)) = 1 := by
  rw [prod_pow_eq_pow_sum,show ∑ i : Fin 6, (i.val+1) = 21 by decide,
    show 21 = 7*3 by decide,pow_mul,hy.pow_eq_one,one_pow]

private theorem plus_one (hy : IsPrimitiveRoot y 7) (k : ℕ) (hk : k.Coprime 7) :
    (∏ i : Fin 6, (1 + (y^(i.val+1))^k)) = 1 := by
  have h := cyclotomic_product Nat.prime_seven (by decide) (hy.pow_of_coprime _ hk) 1 1
  rw [show F 7 1 1 = 1 by decide] at h
  simpa only [Int.cast_one,one_mul,pow_right_comm y k] using h

private theorem plus_two (hy : IsPrimitiveRoot y 7) :
    (∏ i : Fin 6, (2 + (y^(i.val+1))^3)) = 43 := by
  have h := cyclotomic_product Nat.prime_seven (by decide) (hy.pow_of_coprime 3 (by decide)) 2 1
  rw [show F 7 2 1 = 43 by decide] at h
  simpa only [Int.cast_one,Int.cast_ofNat,one_mul,pow_right_comm y 3] using h

private theorem rel3 (hz : IsPrimitiveRoot z 21) : z + z^8 + z^15 = 0 := by
  have h := (hz.pow (by decide) (show 21 = 7*3 by decide)).geom_sum_eq_zero (by decide)
  simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one] at h
  linear_combination z*h

private theorem rel7 (hy : IsPrimitiveRoot y 7) :
    1 + y + y^2 + y^3 + y^4 + y^5 + y^6 = 0 := by
  simpa only [sum_range_succ,sum_range_zero,pow_zero,pow_one,zero_add] using
    hy.geom_sum_eq_zero (by decide)

omit [IsDomain R] in
private theorem eighth (hz : IsPrimitiveRoot z 21) : (z^8)^3 = z^3 := by
  rw [← pow_mul,show 8*3 = 21+3 by decide,pow_add,hz.pow_eq_one,one_mul]

private theorem pair7 (hz : IsPrimitiveRoot z 21) :
    (1-z+z^3)*(1-z^8+(z^8)^3) = z^3*(1-(z^3)^3) := by
  rw [eighth hz]
  have h := rel7 (hz.pow (by decide) (show 21 = 3*7 by decide))
  linear_combination h - (1+z^3)*rel3 hz

private theorem pair43 (hz : IsPrimitiveRoot z 21) :
    (1+z-z^3)*(1+z^8-(z^8)^3) = -(z^3)^5*(1+(z^3)^3)*(2+(z^3)^3) := by
  have h7 := rel7 (hz.pow (by decide) (show 21 = 3*7 by decide))
  have h8 : (z^3)^8 = z^3 := by rw [pow_right_comm, eighth hz]
  have h11 : (z^3)^11 = (z^3)^4 := by
    rw [show 11 = 8+3 by decide,pow_add,h8]; ring
  rw [eighth hz]
  linear_combination h7 + (1-z^3)*rel3 hz + 3*h8 + h11

private theorem pair64 (hz : IsPrimitiveRoot z 21) :
    (1-z^3-z^9)*(1-(z^20)^3-(z^20)^9) = 2*(1+(z^3)^2)*(1+(z^3)^5) := by
  have h1 : (z^20)^3 = (z^3)^6 := by
    rw [← pow_mul,show 20*3 = 21*2+3*6 by decide,pow_add,pow_mul,hz.pow_eq_one,one_pow,
      one_mul,pow_mul]
  have h2 : (z^20)^9 = (z^3)^4 := by
    rw [← pow_mul,show 20*9 = 21*8+3*4 by decide,pow_add,pow_mul,hz.pow_eq_one,one_pow,
      one_mul,pow_mul]
  rw [h1,h2]
  have h := rel7 (hz.pow (by decide) (show 21 = 3*7 by decide))
  linear_combination ((z^3)^3-(z^3)^2-1)*h

theorem prod7 (hz : IsPrimitiveRoot z 21) :
    pairedProduct z (fun a ↦ 1-a+a^3) 8 = 7 := by
  have hy := hz.pow (by decide) (show 21 = 3*7 by decide)
  rw [paired_reduce hz _ (fun y ↦ y*(1-y^3)) _ (fun _ ha ↦ pair7 ha),
    prod_mul_distrib,root_prod hy,one_mul]
  simpa only [Nat.cast_ofNat,pow_right_comm (z^3) 3] using
    cyclotomic_product_one Nat.prime_seven (by decide) (hy.pow_of_coprime 3 (by decide))

theorem prod43 (hz : IsPrimitiveRoot z 21) :
    pairedProduct z (fun a ↦ 1+a-a^3) 8 = 43 := by
  have hy := hz.pow (by decide) (show 21 = 3*7 by decide)
  rw [paired_reduce hz _ (fun y ↦ -y^5*(1+y^3)*(2+y^3)) _ (fun _ ha ↦ pair43 ha),
    prod_mul_distrib,prod_mul_distrib,prod_neg,prod_pow,
    root_prod hy,plus_one hy 3 (by decide),plus_two hy]
  norm_num

theorem prod64 (hz : IsPrimitiveRoot z 21) :
    pairedProduct z (fun a ↦ 1-a^3-a^9) 20 = 64 := by
  have hy := hz.pow (by decide) (show 21 = 3*7 by decide)
  rw [paired_reduce hz _ (fun y ↦ 2*(1+y^2)*(1+y^5)) _ (fun _ ha ↦ pair64 ha),
    prod_mul_distrib,prod_mul_distrib,prod_const,plus_one hy 2 (by decide),plus_one hy 5 (by decide)]
  norm_num

end CyclotomicForms.Section6.TwentyOne
