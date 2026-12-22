import CyclotomicForms.Section6.Sept49Norm

/-! The real chord construction respects conjugation: all three new
coordinates scale by the square of the original conjugation multiplier. -/

namespace CyclotomicForms.Section6.Sept49
open NumberField SevenSymmetry
local notation "R" => 𝓞 K

theorem move_real {r A B T J H M L : R} (hr : RealPt A B (3*H)) (hc : 3*H ≠ 0)
    (ht : T = A-B) (hj : A+B=9*J) (hkr : kappa (r:K)=(r:K))
    (hm : M = 26*r*T + 250*J - 588*H)
    (hl : L = 26*T*J+r*T^2+81*r*J^2-588*r*H^2) :
    RealPt (9*(M*J-L*r)+(M*T-L*13)) (9*(M*J-L*r)-(M*T-L*13)) (6*(M*H-L*r)) := by
  let g : R →+* K := algebraMap R K
  let f := kappa.toRingEquiv.toRingHom.comp g
  let w := f (3*H)/g (3*H)
  have hg : g (3*H) ≠ 0 := nzK hc
  have hf : f (3*H) ≠ 0 := (map_ne_zero_iff kappa kappa.injective).mpr hg
  have hw : w ≠ 0 := div_ne_zero hf hg
  have hC : f (3*H)=w*g (3*H) := (div_mul_cancel₀ _ hg).symm
  have aux (X : R) (hx : kappa ((X:K)/((3*H:R):K))=(X:K)/((3*H:R):K)) :
      f X=w*g X := by
    rw [map_div₀] at hx
    change f X/f (3*H)=g X/g (3*H) at hx
    rw [div_eq_div_iff hf hg] at hx
    apply mul_right_cancel₀ hg
    rw [hx,hC]
    ring
  have hA := aux A hr.1
  have hB := aux B hr.2
  have hT : f T=w*g T := by rw [ht,map_sub,map_sub,hA,hB,mul_sub]
  have hJ : f J=w*g J := by
    apply mul_left_cancel₀ (show (9:K) ≠ 0 by norm_num)
    have ha : f (A+B)=w*g (A+B) := by rw [map_add,map_add,hA,hB,mul_add]
    rw [hj,map_mul,map_mul,map_ofNat,map_ofNat] at ha
    linear_combination ha
  have hH : f H=w*g H := by
    apply mul_left_cancel₀ (show (3:K) ≠ 0 by norm_num)
    rw [map_mul,map_mul,map_ofNat,map_ofNat] at hC
    linear_combination hC
  have hR : f r=g r := hkr
  have hM : f M=w*g M := by
    rw [hm]
    simp only [map_add,map_sub,map_mul,map_ofNat,hR,hT,hJ,hH]
    ring
  have hL : f L=w^2*g L := by
    rw [hl]
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,hR,hT,hJ,hH]
    ring
  have fixed (X Y : R) (hx : f X=w^2*g X) (hy : f Y=w^2*g Y) :
      kappa ((X:K)/(Y:K))=(X:K)/(Y:K) := by
    rw [map_div₀]
    change f X/f Y=g X/g Y
    rw [hx,hy,mul_div_mul_left _ _ (pow_ne_zero _ hw)]
  constructor <;> apply fixed <;>
    simp only [map_add,map_sub,map_mul,map_ofNat,hM,hL,hR,hT,hJ,hH] <;> ring

end CyclotomicForms.Section6.Sept49
