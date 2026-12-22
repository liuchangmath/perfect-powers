import CyclotomicForms.Section6.Sept49MoveChord
import CyclotomicForms.Section6.Sept49MovePrecision
import CyclotomicForms.Section6.Sept49MoveReal

/-!
# Moving a real point on the cubic of value 49

Use T = A - B and J = (A + B)/9 to put the curve in integral form.
A chord through one of the two rational points (13,±1,±1) moves H to
a multiple of three. The same chord recovers the original point, up to
a scalar prime to three. The case of a zero moved denominator is included.
-/
namespace CyclotomicForms.Section6.Sept49

open NumberField SevenSymmetry MoveChord
local notation "R" => 𝓞 K

variable {A B H T J : R} {n : ℕ}

private theorem auxiliary (he : A^3+B^3=49*(3*H)^3) (ha : ¬(3:R) ∣ A) :
    ∃ J : R, A+B=9*J ∧ ¬(3:R) ∣ A-B ∧ J*(A-B)^2+27*J^3=196*H^3 := by
  have hp := SeptLocalThree.prime3
  have hsum : (3:R) ∣ A+B := by
    apply hp.dvd_of_dvd_pow (n := 3)
    refine ⟨441*H^3+A*B*(A+B),?_⟩
    linear_combination he
  have hb : ¬(3:R) ∣ B := by
    intro h
    exact ha (by simpa only [add_sub_cancel_right] using dvd_sub hsum h)
  obtain ⟨s,hs⟩ := hsum
  have hs' : A*B*s = 3*(s^3-49*H^3) := by
    apply mul_left_cancel₀ (by norm_num : (9:R) ≠ 0)
    linear_combination -he + ((A+B)^2+(A+B)*(3*s)+(3*s)^2-3*A*B)*hs
  have hd : (3:R) ∣ A*B*s := ⟨_,hs'⟩
  obtain ⟨J,hJ⟩ := (hp.dvd_or_dvd hd).resolve_left (fun h ↦ (hp.dvd_or_dvd h).elim ha hb)
  have hj : A+B=9*J := by rw [hs,hJ]; ring
  refine ⟨J,hj,?_,?_⟩
  · rintro ⟨t,ht⟩
    apply ha
    refine ⟨A-3*J-t,?_⟩
    linear_combination -hj-ht
  · apply mul_left_cancel₀ (by norm_num : (27:R) ≠ 0)
    linear_combination 4*he - ((A+B)^2+(A+B)*(9*J)+(9*J)^2+3*(A-B)^2)*hj

private theorem at_depth
    (deep : ∀ A B C : R, A^3+B^3=49*C^3 → C ≠ 0 → RealPt A B C →
      (9:R) ∣ C → ¬(3:R) ∣ A → Near (n+1) A B C)
    (he : J*T^2+27*J^3=196*H^3) (ht : ¬(3:R) ∣ T) (hh : (3:R) ∣ H)
    (hr : RealPt (9*J+T) (9*J-T) (6*H)) : Near n T J H := by
  by_cases hz : H = 0
  · have h : J*(T^2+27*J^2) = 0 := by rw [hz] at he; linear_combination he
    have hj : J = 0 := (mul_eq_zero.mp h).resolve_right (by
      intro hh
      exact ht (SeptLocalThree.prime3.dvd_of_dvd_pow (n := 2)
        ⟨-9*J^2,by linear_combination hh⟩))
    simp [Near,hj,hz]
  apply move_precision he ht
  apply deep _ _ _ _ (mul_ne_zero (by norm_num) hz) hr
  · obtain ⟨k,hk⟩ := hh
    exact ⟨2*k,by rw [hk]; ring⟩
  · rintro ⟨k,hk⟩
    exact ht ⟨k-3*J,by linear_combination hk⟩
  · linear_combination 54*he

/-- Transfer the deep-point bound to the two remaining real residue classes. -/
theorem real_move
    (deep : ∀ A B C : R, A^3+B^3=49*C^3 → C ≠ 0 → RealPt A B C →
      (9:R) ∣ C → ¬(3:R) ∣ A → Near n A B C)
    {A B H : R} (he : A^3+B^3=49*(3*H)^3) (hc : 3*H≠0)
    (hr : RealPt A B (3*H)) (ha : ¬(3:R) ∣ A)
    (hres : (3:R) ∣ H-(A-B) ∨ (3:R) ∣ H+(A-B)) : Near n A B (3*H) := by
  cases n with
  | zero => simp [Near]
  | succ n =>
    obtain ⟨J,hj,ht,he'⟩ := auxiliary he ha
    obtain ⟨r,hs,hkr,hsr,hh⟩ :
        ∃ r : R, r^2=1 ∧ kappa (r:K)=(r:K) ∧ S r=r ∧ (3:R) ∣ H+r*(A-B) := by
      rcases hres with h|h
      · refine ⟨-1,by norm_num,?_,by simp,by simpa [sub_eq_add_neg] using h⟩
        simp [RingOfIntegers.coe_eq_algebraMap]
      · refine ⟨1,by norm_num,?_,by simp,by simpa using h⟩
        simp [RingOfIntegers.coe_eq_algebraMap]
    let M := lin r (A-B) J H
    let L := quad r (A-B) J H
    have hm : M = lin r (A-B) J H := rfl
    have hl : L = quad r (A-B) J H := rfl
    obtain ⟨hM,hT,hH⟩ := local_units hs he' ht hh hm hl
    have hv := move_real hr hc rfl hj hkr hm hl
    have hu := at_depth deep (cubic hs he' hm hl) hT hH hv
    have h := move_weak (recover hs hsr hM hT hm hl hu)
    rw [show 9*J+(A-B)=2*A by linear_combination -hj,
      show 9*J-(A-B)=2*B by linear_combination -hj,
      show 6*H=2*(3*H) by ring] at h
    exact h.cancel ⟨1,-1,by ring⟩

end CyclotomicForms.Section6.Sept49
