import CyclotomicForms.Section6.Sept49Gain

/-! Pass from the original real coordinates to the auxiliary cubic.
The minor involving H loses one power of three, and the derivative
coefficient for J is a unit modulo three. -/

namespace CyclotomicForms.Section6.Sept49
open NumberField SevenSymmetry
local notation "R" => 𝓞 K

theorem move_precision {n : ℕ} {T J H : R} (he : J*T^2+27*J^3=196*H^3)
    (ht : ¬(3:R) ∣ T) (hn : Near (n+1) (9*J+T) (9*J-T) (6*H)) : Near n T J H := by
  have hT := cop3 ht
  have hs := copS hT
  have hTH : (3:R)^n ∣ S T*H-T*S H := by
    have h4 : IsCoprime (3:R) 4 := ⟨-1,1,by ring⟩
    apply h4.pow_left.dvd_of_dvd_mul_left
    obtain ⟨r,hr⟩ := dvd_sub hn.2.1 hn.2.2
    simp only [map_add,map_sub,map_mul,map_ofNat,pow_succ] at hr
    refine ⟨r,?_⟩
    apply mul_left_cancel₀ SeptLocalThree.prime3.ne_zero
    linear_combination hr
  have hTJ : (3:R)^n ∣ S T*J-T*S J := by
    let a := S T*J
    let b := T*S J
    let q := a^2+a*b+b^2
    have hp : IsCoprime (3:R) ((T*S T)^2+27*q) := by
      rw [show (27:R)*q=9*q*3 by ring]
      exact (hT.mul_right hs).pow_right.add_mul_right_right (9*q)
    apply hp.pow_left.dvd_of_dvd_mul_left
    have he' := congrArg S he
    simp only [map_add,map_mul,map_pow,map_ofNat] at he'
    convert (congr3.mp ((congr3.mpr hTH).pow 3)).mul_left (196:R) using 1
    dsimp [q,a,b]
    linear_combination (S T)^3*he - T^3*he'
  refine ⟨hTJ,hTH,?_⟩
  apply hs.pow_left.dvd_of_dvd_mul_left
  convert dvd_sub (hTH.mul_left (S J)) (hTJ.mul_left (S H)) using 1
  ring

theorem move_weak {n : ℕ} {T J H : R} (hn : Near n T J H) :
    Near (n+1) (9*J+T) (9*J-T) (6*H) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := hn
  simp only [Near,map_add,map_sub,map_mul,map_ofNat,pow_succ]
  refine ⟨⟨6*a,?_⟩,⟨18*c+2*b,?_⟩,⟨18*c-2*b,?_⟩⟩
  · linear_combination 18*ha
  · linear_combination 54*hc + 6*hb
  · linear_combination 54*hc - 6*hb

end CyclotomicForms.Section6.Sept49
