import CyclotomicForms.Section6.Sept49AntiRoot
import CyclotomicForms.Section6.SeptEndUnits

/-!
# Passing to the chord through a fixed point

Write M and L for the two mixed terms of the cubic at P and the fixed
point Q. The third point is M P − L Q. Repeating this construction
gives M³ P. The chosen ordering makes M and the new first coordinate
prime to three, while the third coordinate vanishes modulo three.
-/

namespace CyclotomicForms.Section6.Sept49.AntiChord
open NumberField SevenSymmetry SeptLocalThree
local notation "R" => 𝓞 K

noncomputable def lin (u v A B C : R) := u^2*A+v^2*B-49*C
noncomputable def quad (u v A B C : R) := u*A^2+v*B^2-49*C^2

variable {u v A B C M L : R}

theorem cubic (h : Fixed u v) (he : A^3+B^3=49*C^3)
    (hm : lin u v A B C=M) (hl : quad u v A B C=L) :
    (M*A-L*u)^3 + (M*B-L*v)^3 = 49*(M*C-L)^3 := by
  unfold lin at hm
  unfold quad at hl
  linear_combination M^3*he - L^3*h.cubic - 3*M^2*L*hl + 3*M*L^2*hm

theorem lin_again (h : Fixed u v) (hm : lin u v A B C=M) (L : R) :
    lin u v (M*A-L*u) (M*B-L*v) (M*C-L) = M^2 := by
  unfold lin at hm ⊢
  linear_combination M*hm - L*h.cubic

theorem quad_again (h : Fixed u v) (hm : lin u v A B C=M) (hl : quad u v A B C=L) :
    quad u v (M*A-L*u) (M*B-L*v) (M*C-L) = -(M^2*L) := by
  unfold lin at hm
  unfold quad at hl ⊢
  linear_combination M^2*hl - 2*M*L*hm + L^2*h.cubic

theorem congruences (h : Fixed u v) (hn : ¬(3:R) ∣ C)
    (ha : (3:R) ∣ A-v*C) (hb : (3:R) ∣ B-u*C)
    (hm : lin u v A B C=M) (hl : quad u v A B C=L) :
    ¬(3:R) ∣ M ∧ ¬(3:R) ∣ M*A-L*u ∧ (3:R) ∣ M*C-L := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  unfold lin at hm
  unfold quad at hl
  have h1 : (3:R) ∣ M-C := by
    refine ⟨u^2*r+v^2*s+16*C,?_⟩
    linear_combination u^2*hr + v^2*hs + C*h.mixed - hm
  have h2 : (3:R) ∣ L-C^2 := by
    refine ⟨u*r*(A+v*C)+v*s*(B+u*C)+16*C^2,?_⟩
    linear_combination u*(A+v*C)*hr + v*(B+u*C)*hs + C^2*h.mixed - hl
  have hm' : ¬(3:R) ∣ M := by
    intro hd
    exact hn (by simpa only [sub_sub_cancel] using dvd_sub hd h1)
  obtain ⟨p,hp⟩ := h1
  obtain ⟨q,hq⟩ := h2
  have hz : (3:R) ∣ M*C-L := ⟨p*C-q,by linear_combination C*hp - hq⟩
  refine ⟨hm',?_,hz⟩
  intro hd
  obtain ⟨a,ha⟩ := hd
  have hbad : (3:R) ∣ (v-u)*C^2 := by
    refine ⟨a-p*A+q*u-C*r,?_⟩
    linear_combination ha - A*hp + u*hq - C*hr
  exact hn (prime3.dvd_of_dvd_pow ((prime3.dvd_or_dvd hbad).resolve_left h.distinct))

private theorem conj_mixed (h : Fixed u v) (hc : C ≠ 0) (hk : AntiPt A B C)
    (hm : lin u v A B C=M) (hl : quad u v A B C=L) :
    kappa (M:K)*(C:K)=(M:K)*kappa (C:K) ∧
    kappa (L:K)*(C:K)^2=(L:K)*(kappa (C:K))^2 := by
  have hC : (C:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hc
  have hC' := (map_ne_zero_iff kappa kappa.injective).mpr hC
  have hk' : kappa ((B:K)/(C:K))=(A:K)/(C:K) := by
    rw [← show kappa ((A:K)/(C:K))=(B:K)/(C:K) from hk,kappa_kappa]
  unfold AntiPt at hk
  rw [map_div₀,div_eq_div_iff hC' hC] at hk hk'
  have hM : (M:K)=(u:K)^2*(A:K)+(v:K)^2*(B:K)-49*(C:K) := by
    simpa only [lin,map_sub,map_add,map_pow,map_mul,map_ofNat] using
      congrArg (algebraMap R K) hm.symm
  have hL : (L:K)=(u:K)*(A:K)^2+(v:K)*(B:K)^2-49*(C:K)^2 := by
    simpa only [quad,map_sub,map_add,map_pow,map_mul,map_ofNat] using
      congrArg (algebraMap R K) hl.symm
  rw [hM,hL]
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,h.conj,h.conj']
  constructor
  · linear_combination (v:K)^2*hk + (u:K)^2*hk'
  · linear_combination (v:K)*(kappa (A:K)*(C:K)+(B:K)*kappa (C:K))*hk +
      (u:K)*(kappa (B:K)*(C:K)+(A:K)*kappa (C:K))*hk'

theorem conj_point (h : Fixed u v) (hc : C ≠ 0) (hk : AntiPt A B C)
    (hm : lin u v A B C=M) (hl : quad u v A B C=L) (hz : M*C-L ≠ 0) :
    AntiPt (M*A-L*u) (M*B-L*v) (M*C-L) := by
  have hC : (C:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hc
  have hC' := (map_ne_zero_iff kappa kappa.injective).mpr hC
  obtain ⟨hM,hL⟩ := conj_mixed h hc hk hm hl
  unfold AntiPt at hk ⊢
  rw [map_div₀,div_eq_div_iff hC' hC] at hk
  have hX : kappa ((M*A-L*u:R):K)*(C:K)^2 = ((M*B-L*v:R):K)*(kappa (C:K))^2 := by
    simp only [RingOfIntegers.coe_eq_algebraMap,map_sub,map_mul]
    change (kappa (M:K)*kappa (A:K)-kappa (L:K)*kappa (u:K))*(C:K)^2 =
      ((M:K)*(B:K)-(L:K)*(v:K))*(kappa (C:K))^2
    rw [h.conj]
    linear_combination kappa (A:K)*(C:K)*hM + (M:K)*kappa (C:K)*hk - (v:K)*hL
  have hZ : kappa ((M*C-L:R):K)*(C:K)^2 = ((M*C-L:R):K)*(kappa (C:K))^2 := by
    simp only [RingOfIntegers.coe_eq_algebraMap,map_sub,map_mul]
    change (kappa (M:K)*kappa (C:K)-kappa (L:K))*(C:K)^2 =
      ((M:K)*(C:K)-(L:K))*(kappa (C:K))^2
    linear_combination kappa (C:K)*(C:K)*hM - hL
  have hz' := RingOfIntegers.coe_ne_zero_iff.mpr hz
  rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff kappa kappa.injective).mpr hz') hz']
  apply mul_left_cancel₀ (pow_ne_zero 2 hC)
  linear_combination ((M*C-L:R):K)*hX - ((M*B-L*v:R):K)*hZ

theorem at_infinity {X Y Z : R} {n : ℕ} (he : X^3+Y^3=49*Z^3) (hz : Z=0) :
    Near n X Y Z := by
  subst Z
  have hxy : X = -Y := by
    apply RingOfIntegers.ext
    apply SeptEnd.cube_injective
    have hh : (X:K)^3+(Y:K)^3=0 := by
      rw [zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero] at he
      simpa only [map_add,map_pow,map_zero] using congrArg (algebraMap R K) he
    rw [RingOfIntegers.coe_eq_algebraMap (x := -Y),map_neg]
    linear_combination hh
  subst X
  simp [Near,mul_comm]

end CyclotomicForms.Section6.Sept49.AntiChord
