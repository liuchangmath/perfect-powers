import CyclotomicForms.Section6.CubeFiveZero
import CyclotomicForms.Section6.FiveSymmetry
import CyclotomicForms.Section6.FiveLocalPrime

/-!
# A conjugation reduction on the Fermat cubic over the fifth cyclotomic field

The involution swaps the coordinates and conjugates both. If no affine point
is fixed by this involution, the third intersection of a chord joining a point
to its image lies at infinity. Its direction determines the sum of coordinates,
and hence both coordinates up to permutation.
-/

namespace CyclotomicForms.Section6.FiveAnti
open NumberField FiveSymmetry

local instance : IsCyclotomicExtension {5} ℚ K := CyclotomicField.isCyclotomicExtension 5 ℚ

private theorem third_point {A B C D t : K}
    (hp : (A+C)^3 + (B+D)^3 = 8)
    (hq : (A-C)^3 + (B-D)^3 = 8)
    (ht : 3*(A*C^2 + B*D^2) + t*(C^3+D^3) = 0) :
    ((A+t*C)/2)^3 + ((B+t*D)/2)^3 = 1 := by
  linear_combination (1+t)/16 * hp + (1-t)/16 * hq + (t^2-1)/8 * ht

private theorem direction {a b : K} (hp : a^3+b^3 = 1)
    (hq : (kappa b)^3+(kappa a)^3 = 1)
    (h : ∀ a b : K, a^3+b^3 = 1 → kappa a = b → False) :
    (a-kappa b)^3+(b-kappa a)^3 = 0 := by
  let A := a+kappa b
  let B := b+kappa a
  let C := a-kappa b
  let D := b-kappa a
  have ha : kappa A = B := by simp [A,B,kappa_kappa,add_comm]
  have hb : kappa B = A := by simp [A,B,kappa_kappa,add_comm]
  have hc : kappa C = -D := by simp [C,D,kappa_kappa]
  have hd : kappa D = -C := by simp [C,D,kappa_kappa]
  let M := 3*(A*C^2 + B*D^2)
  let N := C^3 + D^3
  by_contra hne
  change N ≠ 0 at hne
  let t := -(M / N)
  have hm : kappa M = M := by simp [map_ofNat,M,ha,hb,hc,hd,add_comm]
  have hn : kappa N = -N := by
    simp only [N,map_add,map_pow,hc,hd]
    ring
  have ht : kappa t = -t := by simp [t,map_div₀,hm,hn,div_neg]
  apply h ((A+t*C)/2) ((B+t*D)/2)
  · apply third_point
    · dsimp [A,B,C,D]; linear_combination 8*hp
    · dsimp [A,B,C,D]; linear_combination 8*hq
    · change M + -(M/N) * N = 0
      rw [neg_mul,div_mul_cancel₀ _ hne,add_neg_cancel]
  · simp [map_ofNat,map_div₀,ha,ht,hc]

theorem of_no_anti (h : ∀ a b : K, a^3+b^3 = 1 → kappa a = b → False) :
    FermatReality := by
  intro a b hp
  have hq : (kappa b)^3+(kappa a)^3 = 1 := by
    rw [add_comm,← map_pow,← map_pow,← map_add,hp,map_one]
  have he : a-kappa b = -(b-kappa a) := by
    apply CubeFiveZero.cube_injective
    linear_combination direction hp hq h
  have hv : kappa b = a+b-kappa a := by linear_combination -he
  have hn : a+b ≠ 0 := by
    intro hab
    rw [eq_neg_of_add_eq_zero_left hab] at hp
    apply (zero_ne_one : (0:K) ≠ 1)
    linear_combination hp
  rw [hv] at hq
  have hz : 3*(a+b)*(a-kappa a)*(kappa a-b) = 0 := by linear_combination hp-hq
  have hne : kappa a-b ≠ 0 := sub_ne_zero.mpr (h a b hp)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hne)).resolve_left
    (mul_ne_zero (by norm_num) hn))).symm

private theorem denominator_of_divisor {a b : K} (hκ : kappa a = b) {A B C : 𝓞 K}
    (ha : a * (C:K) = (A:K)) (hb : b * (C:K) = (B:K))
    (hcop : IsCoprime A B) (hp : Prime (3:𝓞 K)) (hd : (3:𝓞 K) ∣ B) :
    (3:𝓞 K) ∣ C := by
  let f := RingOfIntegers.mapRingHom kappa.toRingEquiv.toRingHom
  have he : f A * C = B * f C := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul]
    change kappa (A:K) * (C:K) = (B:K) * kappa (C:K)
    rw [← ha,← hb,map_mul,hκ]
    ring
  have hd' : (3:𝓞 K) ∣ f A * C := by rw [he]; exact hd.mul_right _
  rcases hp.dvd_or_dvd hd' with hA | hC
  · have hff : f (f A) = A := RingOfIntegers.ext (kappa_kappa (A:K))
    have hh := map_dvd f hA
    rw [hff,map_ofNat] at hh
    exact (hp.not_isUnit (hcop.isUnit_of_dvd' hh hd)).elim
  · exact hC

theorem anti_denominator
    {a b : K} (he : a^3+b^3=1) (hκ : kappa a = b) {A B C : 𝓞 K}
    (ha : a * (C:K) = (A:K)) (hb : b * (C:K) = (B:K))
    (_hc : C ≠ 0) (hcop : IsCoprime A B) : (3:𝓞 K) ∣ C := by
  have heq : A^3+B^3=C^3 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_add,map_pow,
      map_pow,map_pow]
    change (A:K)^3+(B:K)^3=(C:K)^3
    rw [← ha,← hb,mul_pow,mul_pow,← add_mul,he,one_mul]
  rcases FiveLocal.unit_case heq with hA | hB | hC
  · have hκ' : kappa b = a := by rw [← hκ,kappa_kappa]
    exact denominator_of_divisor hκ' hb ha hcop.symm FiveLocal.prime3 hA
  · exact denominator_of_divisor hκ ha hb hcop FiveLocal.prime3 hB
  · exact hC

end CyclotomicForms.Section6.FiveAnti
