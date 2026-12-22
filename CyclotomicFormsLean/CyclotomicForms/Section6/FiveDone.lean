import CyclotomicForms.Section6.FiveStep
import CyclotomicForms.Section6.CubeFiveCurves

/-! The two curve inputs at p = 5 by infinite descent, without assuming any rank
computations or point classifications. -/
namespace CyclotomicForms.Section6
open NumberField FiveSymmetry FiveUnitClass FiveLift
local notation "R" => 𝓞 K

namespace FiveDone

private theorem infinite_descent (d : R) (test : R → R → R → Prop)
    (step : ∀ {A B C : R}, A^3+B^3=d*C^3 → C ≠ 0 → IsCoprime A B → test A B C →
      ∃ X Y Z : R, Z ≠ 0 ∧ IsCoprime X Y ∧ X^3+Y^3=d*Z^3 ∧ test X Y Z ∧ 3*Z ∣ C)
    {A B C : R} (hp : A^3+B^3=d*C^3) (hC : C ≠ 0) (hc : IsCoprime A B)
    (ht : test A B C) : False := by
  classical
  let found (n : ℕ) := ∃ a b c : R, c ≠ 0 ∧ IsCoprime a b ∧ a^3+b^3=d*c^3 ∧
    test a b c ∧ (Algebra.norm ℤ c).natAbs = n
  have h : ∃ n, found n := ⟨_,A,B,C,hC,hc,hp,ht,rfl⟩
  obtain ⟨a,b,c,hn,hco,he,hr,hs⟩ := Nat.find_spec h
  obtain ⟨X,Y,Z,hZ,hxy,hh,ht',hd⟩ := step he hn hco hr
  exact Nat.find_min h (hs ▸ FiveTransfer.decrease c hn Z hZ hd) ⟨X,Y,Z,hZ,hxy,hh,ht',rfl⟩

theorem real_fifth : RealFifthCurve := by
  intro a b ha hb he
  have h : a^3+b^3 = (theta:K) := by
    rw [theta,RingOfIntegers.coe_eq_algebraMap,map_add,map_pow]
    exact he
  obtain ⟨A,B,C,hC,hp,hA,hB,hq⟩ := FivePrimitive.clear theta_unit h
  have hn : (C:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hC
  apply infinite_descent theta Fixed FiveStep.fixed_step hq hC hp
  unfold Fixed
  rw [← hA,← hB,mul_div_cancel_right₀ _ hn,mul_div_cancel_right₀ _ hn]
  exact ⟨ha,hb⟩

theorem fermat_reality : FermatReality := by
  apply FiveAnti.of_no_anti
  intro a b he hk
  have h : a^3+b^3 = ((1:R):K) := by simpa using he
  obtain ⟨A,B,C,hC,hp,hA,hB,hq⟩ := FivePrimitive.clear isUnit_one h
  have hn : (C:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hC
  apply infinite_descent 1 Swapped FiveStep.swapped_step hq hC hp
  unfold Swapped
  rw [← hA,← hB,mul_div_cancel_right₀ _ hn,mul_div_cancel_right₀ _ hn,hk]

end FiveDone

theorem trivial_five_cube {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 3) :
    IsTrivialSolution x y z ε 3 :=
  trivial_five_cube_of_curves FiveDone.real_fifth FiveDone.fermat_reality hs

end CyclotomicForms.Section6
