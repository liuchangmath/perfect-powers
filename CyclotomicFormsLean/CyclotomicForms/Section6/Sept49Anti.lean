import CyclotomicForms.Section6.Sept49AntiChord

/-!
# Transferring congruences back along the fixed chord

The second chord construction is quadratic, so the projective congruence
of the first point is preserved with a common square multiplier. Both
the pivot and M are prime to three, and clearing the multipliers loses
no precision.
-/

namespace CyclotomicForms.Section6.Sept49
open NumberField SevenSymmetry SeptLocalThree
local notation "R" => 𝓞 K
local instance : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
local instance : IsPrincipalIdealRing R := classNumber_eq_one_iff.mp (classNumber_seven K)

namespace AntiChord
variable {n : ℕ} {u v A B C M L X Y Z : R}

private theorem scaled (h : Fixed u v) (hn : Near n X Y Z) {a w : R}
    (ha : (3:R)^n ∣ S X*a-X*S a) (hw : S w=w) :
    (3:R)^n ∣ (S X)^2*(lin u v X Y Z*a - quad u v X Y Z*w) -
      X^2*S (lin u v X Y Z*a - quad u v X Y Z*w) := by
  obtain ⟨r,hr⟩ := hn.1
  obtain ⟨s,hs⟩ := hn.2.1
  obtain ⟨t,ht⟩ := ha
  have hm : S X * lin u v X Y Z - X * S (lin u v X Y Z) = (3:R)^n*(v^2*r-49*s) := by
    simp only [lin,map_sub,map_add,map_mul,map_pow,map_ofNat,h.left,h.right]
    linear_combination v^2*hr - 49*hs
  let q := v*r*(S X*Y+X*S Y)-49*s*(S X*Z+X*S Z)
  have hl : (S X)^2 * quad u v X Y Z - X^2*S (quad u v X Y Z) = (3:R)^n*q := by
    simp only [q,quad,map_sub,map_add,map_mul,map_pow,map_ofNat,h.left,h.right]
    linear_combination v*(S X*Y+X*S Y)*hr - 49*(S X*Z+X*S Z)*hs
  refine ⟨(S X*a)*(v^2*r-49*s) + X*S (lin u v X Y Z)*t - w*q,?_⟩
  rw [map_sub,map_mul,map_mul,hw]
  linear_combination (S X*a)*hm + X*S (lin u v X Y Z)*ht - w*hl

private theorem recover (h : Fixed u v) (hm : lin u v A B C=M) (hl : quad u v A B C=L)
    (hn : Near n (M*A-L*u) (M*B-L*v) (M*C-L))
    (hM : ¬(3:R) ∣ M) (hX : ¬(3:R) ∣ M*A-L*u) : Near n A B C := by
  let X := M*A-L*u
  let Y := M*B-L*v
  let Z := M*C-L
  change Near n X Y Z at hn
  have hS : IsCoprime (3:R) (S X) := by
    have hh := (prime3.coprime_iff_not_dvd.mpr hX).map S
    rwa [map_ofNat] at hh
  have hp : IsCoprime ((3:R)^n) ((S X)^2*M^3) :=
    (hS.pow_right.mul_right (prime3.coprime_iff_not_dvd.mpr hM).pow_right).pow_left
  have lift (a w D : R) (hw : S w=w) (hD : D=M*a-L*w) (hd : (3:R)^n ∣ S X*D-X*S D) :
      (3:R)^n ∣ (S X)^2*(M^3*a) - X^2*((S M)^3*S a) := by
    have hh : lin u v X Y Z*D - quad u v X Y Z*w = M^3*a := by
      rw [show lin u v X Y Z = M^2 from lin_again h hm L,
        show quad u v X Y Z = -(M^2*L) from quad_again h hm hl,hD]
      ring
    have he := scaled h hn hd hw
    rwa [hh,map_mul,map_pow] at he
  have clear (a b : R)
      (ha : (3:R)^n ∣ (S X)^2*(M^3*a) - X^2*((S M)^3*S a))
      (hb : (3:R)^n ∣ (S X)^2*(M^3*b) - X^2*((S M)^3*S b)) :
      (3:R)^n ∣ S a*b-a*S b := by
    obtain ⟨r,hr⟩ := ha
    obtain ⟨s,hs⟩ := hb
    apply hp.dvd_of_dvd_mul_left
    refine ⟨S a*s-S b*r,?_⟩
    linear_combination S a*hs - S b*hr
  have h1 := lift A u X h.left rfl (by rw [mul_comm (S X),sub_self]; exact dvd_zero _)
  have h2 := lift B v Y h.right rfl hn.1
  have h3 := lift C 1 Z (map_one S) (by rw [mul_one]) hn.2.1
  exact ⟨clear A B h1 h2,clear A C h1 h3,clear B C h2 h3⟩

end AntiChord

open AntiChord

theorem anti_move {n : ℕ} (deep : ∀ A B C : R, A^3+B^3=49*C^3 → C≠0 → AntiPt A B C →
    (3:R) ∣ C → ¬(3:R) ∣ A → Near n A B C)
    (A B C : R) (he : A^3+B^3=49*C^3) (hc : C≠0) (hk : AntiPt A B C)
    (hn : ¬(3:R) ∣ C) : Near n A B C := by
  obtain ⟨u,v,h,ha,hb⟩ := choose_fixed he hn
  let M := lin u v A B C
  let L := quad u v A B C
  have hm : lin u v A B C=M := rfl
  have hl : quad u v A B C=L := rfl
  obtain ⟨hM,hX,hZ⟩ := congruences h hn ha hb hm hl
  have hq := cubic h he hm hl
  apply AntiChord.recover h hm hl _ hM hX
  by_cases hz : M*C-L=0
  · exact at_infinity hq hz
  · exact deep _ _ _ hq hz (conj_point h hc hk hm hl hz) hZ hX

end CyclotomicForms.Section6.Sept49
