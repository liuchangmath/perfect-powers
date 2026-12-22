import CyclotomicForms.Section5.FourthFlags
import CyclotomicForms.Section5.FourthEnvelope
import CyclotomicForms.Section5.FourthFinite
import CyclotomicForms.Section9.FifthComplete
import CyclotomicForms.Section7.Five

/-! The p = 5, n = 4 part of Proposition 5.1 and its use in §7. -/
namespace CyclotomicForms.Section5
open Section9 Real OAI.NumberTheory.Beal.Cyclic

theorem fourth_comparison : ComparisonFive := by
  intro x y z hs hn
  obtain ⟨X,Y,h,_,hx,_,hy,_⟩ := hs.normalization hn
  have hx' : max |(x:ℝ)| |(y:ℝ)| = (X:ℝ) := by rw [hx]; push_cast; rfl
  rw [hx']
  have hfin := fourth_finite (@fourth_flags) h (fun hw => jets_of_solution h hw)
  have hr := fourth_rotation_bound (fourth_envelope h hy hfin)
  rw [show log (√3) = Shape.hex.delta by norm_num [Shape.delta, Shape.e]]
  exact hr.compared (by norm_num)

theorem fourth_height : Fourth.SmallFieldBound :=
  smallField_of_comparison fourth_comparison

theorem no_fourth : NoFourth := noFourth_of_smallField fourth_height

theorem trivial_four_dvd {x y z : ℤ} {n ε : ℕ}
    (hs : IsSolution 5 x y z ε n) (hd : 4 ∣ n) : IsTrivialSolution x y z ε n := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  rcases hs.hε with rfl|rfl
  · exact no_fourth (hs.reduceExponent (by decide) hd) hn
  · exact no_twisted_even_five (dvd_trans (by decide : 2 ∣ 4) hd) hs

end CyclotomicForms.Section5
