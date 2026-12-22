import CyclotomicForms.Section6.Sept49Gain

/-!
# Chords on the auxiliary real cubic

In coordinates (T,J,H) the curve is J T² + 27 J³ = 196 H³.
The chord through (13,r,r), with r² = 1, sends a point P to
M P - L (13,r,r). Applying it twice gives M³ P.
-/
namespace CyclotomicForms.Section6.Sept49.MoveChord

open NumberField SevenSymmetry
local notation "R" => 𝓞 K

noncomputable def lin (r T J H : R) := 26*r*T + 250*J - 588*H
noncomputable def quad (r T J H : R) := 26*T*J + r*T^2 + 81*r*J^2 - 588*r*H^2

variable {r T J H M L : R} {n : ℕ}

theorem cubic (hs : r^2=1) (he : J*T^2+27*J^3=196*H^3)
    (hm : M = lin r T J H) (hl : L = quad r T J H) :
    (M*J-L*r)*(M*T-L*13)^2 + 27*(M*J-L*r)^3 = 196*(M*H-L*r)^3 := by
  unfold lin at hm
  unfold quad at hl
  linear_combination M^3*he + M^2*L*hl - M*L^2*hm +
    (M*L^2*(81*J-588*H)+169*r*L^3)*hs

theorem lin_again (hm : M = lin r T J H) (L : R) :
    lin r (M*T-L*13) (M*J-L*r) (M*H-L*r) = M^2 := by
  unfold lin at *
  linear_combination -M*hm

theorem quad_again (hs : r^2=1) (hm : M = lin r T J H) (hl : L = quad r T J H) :
    quad r (M*T-L*13) (M*J-L*r) (M*H-L*r) = -M^2*L := by
  unfold lin at hm
  unfold quad at *
  linear_combination -M^2*hl + 2*M*L*hm -
    (2*M*L*(81*J-588*H)+507*r*L^2)*hs

theorem local_units (hs : r^2=1) (he : J*T^2+27*J^3=196*H^3)
    (ht : ¬(3:R) ∣ T) (hh : (3:R) ∣ H+r*T)
    (hm : M = lin r T J H) (hl : L = quad r T J H) :
    ¬(3:R) ∣ M ∧ ¬(3:R) ∣ M*T-L*13 ∧ (3:R) ∣ M*H-L*r := by
  have hp := SeptLocalThree.prime3
  have hr : ¬(3:R) ∣ r := by
    intro h
    exact hp.not_isUnit (isUnit_of_dvd_one ((h.pow (by decide : 2 ≠ 0)).trans (by rw [hs])))
  obtain ⟨h,hh⟩ := hh
  have hj : (3:R) ∣ J+r*T := by
    apply (cop3 ht).pow_right.dvd_of_dvd_mul_right (y := J+r*T) (z := T^2)
    refine ⟨65*H^3-9*J^3+h*(H^2-r*T*H+(r*T)^2),?_⟩
    linear_combination he + (H^2-r*T*H+(r*T)^2)*hh - r*T^3*hs
  obtain ⟨j,hj⟩ := hj
  have hm' : M-r*T = 3*(121*r*T+250*j-588*h) := by
    unfold lin at hm
    linear_combination hm + 250*hj - 588*hh
  have hl' : L+r*T^2 = 3*(-8*r*T^2+26*T*j+27*r*J^2-196*r*H^2) := by
    unfold quad at hl
    linear_combination hl + 26*T*hj
  generalize hu : 121*r*T+250*j-588*h = u at hm'
  generalize hv : -8*r*T^2+26*T*j+27*r*J^2-196*r*H^2 = v at hl'
  refine ⟨?_,?_,?_⟩
  · intro hM
    have h₀ : (3:R) ∣ r*T := by
      simpa only [sub_sub_cancel] using dvd_sub hM (show (3:R) ∣ M-r*T from ⟨_,hm'⟩)
    exact ht ((hp.dvd_or_dvd h₀).resolve_left hr)
  · intro hX
    have h₁ : (3:R) ∣ M*T-L*13 + r*T^2 := by
      refine ⟨5*r*T^2+u*T-13*v,?_⟩
      linear_combination T*hm' - 13*hl'
    have h₂ : (3:R) ∣ r*T^2 := by simpa only [add_sub_cancel_left] using dvd_sub h₁ hX
    exact ht (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h₂).resolve_left hr))
  · refine ⟨u*H+r*T*h-r*v,?_⟩
    linear_combination H*hm' + r*T*hh - r*hl'

private theorem minor {a b l r : R} (hl : IsCoprime (3:R) l) (hr : IsCoprime (3:R) r)
    (ha : l*S a ≡ r*a [SMOD I n]) (hb : l*S b ≡ r*b [SMOD I n]) :
    (3:R)^n ∣ S a*b-a*S b := by
  apply (hl.mul_right hr).pow_left.dvd_of_dvd_mul_left
  convert congr3.mp (ha.mul hb.symm) using 1
  ring

theorem near_chord (hs : S r = r) (ht : ¬(3:R) ∣ T)
    (hm : M = lin r T J H) (hl : L = quad r T J H)
    (hn : Near n T J H) :
    Near n (M*T-L*13) (M*J-L*r) (M*H-L*r) := by
  have ht' : T*S T ≡ S T*T [SMOD I n] := by rw [mul_comm]
  have hj : T*S J ≡ S T*J [SMOD I n] := (congr3.mpr hn.1).symm
  have hh : T*S H ≡ S T*H [SMOD I n] := (congr3.mpr hn.2.1).symm
  have hm' : T*S M ≡ S T*M [SMOD I n] := by
    convert (((SModEq.refl (26*r)).mul ht').add ((SModEq.refl 250).mul hj)).sub
      ((SModEq.refl 588).mul hh) using 1 <;>
      simp only [hm,lin,map_sub,map_add,map_mul,map_ofNat,hs] <;> ring
  have hl' : T^2*S L ≡ (S T)^2*L [SMOD I n] := by
    convert ((((SModEq.refl 26).mul ht').mul hj).add ((SModEq.refl r).mul (ht'.pow 2)) |>.add
      ((SModEq.refl (81*r)).mul (hj.pow 2))).sub
      ((SModEq.refl (588*r)).mul (hh.pow 2)) using 1 <;>
      simp only [hl,quad,map_sub,map_add,map_mul,map_pow,map_ofNat,hs] <;> ring
  have hxy (a b : R) (ha : T*S a ≡ S T*a [SMOD I n]) (hb : S b = b) :
      T^2*S (M*a-L*b) ≡ (S T)^2*(M*a-L*b) [SMOD I n] := by
    convert (hm'.mul ha).sub (hl'.mul (SModEq.refl b)) using 1 <;>
      (try simp only [map_sub,map_mul,hb]) <;> ring
  have hX := hxy T 13 ht' (by rw [map_ofNat])
  have hY := hxy J r hj hs
  have hZ := hxy H r hh hs
  have hU : IsCoprime (3:R) (T^2) := (cop3 ht).pow_right
  have hV : IsCoprime (3:R) ((S T)^2) := (copS (cop3 ht)).pow_right
  exact ⟨minor hU hV hX hY,minor hU hV hX hZ,minor hU hV hY hZ⟩

theorem recover (hs : r^2=1) (hr : S r=r) (hM : ¬(3:R) ∣ M) (ht : ¬(3:R) ∣ M*T-L*13)
    (hm : M = lin r T J H) (hl : L = quad r T J H)
    (hn : Near n (M*T-L*13) (M*J-L*r) (M*H-L*r)) :
    Near n T J H := by
  have h := near_chord hr ht (lin_again hm L).symm (quad_again hs hm hl).symm hn
  rw [show M^2*(M*T-L*13)- -M^2*L*13=M^3*T by ring,
    show M^2*(M*J-L*r)- -M^2*L*r=M^3*J by ring,
    show M^2*(M*H-L*r)- -M^2*L*r=M^3*H by ring] at h
  exact h.cancel (cop3 hM).pow_right

end CyclotomicForms.Section6.Sept49.MoveChord
