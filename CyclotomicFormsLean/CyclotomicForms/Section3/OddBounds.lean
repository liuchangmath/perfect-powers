import CyclotomicForms.Section2.Applications
import CyclotomicForms.Section3.OddJets

/-! §3.1 without any external height or local hypothesis. -/
namespace CyclotomicForms.Section3
variable {p q ε : ℕ} {x y z : ℤ}

theorem odd_bounds (hs : IsSolution p x y z ε q) (hp : 11 ≤ p) (hq : 3 ≤ q)
    (hn : |x| ≠ |y|) :
    p < oddLimit q ∧ max |x| |y| < oddCap p q := by
  obtain ⟨X,Y,h,_,he,_,hy,_⟩ := hs.normalization hn
  have hc := odd_comparison_local h hy (odd_local h (by omega) hq)
  rw [he] at hc
  exact odd_cutoff_of_gains hs hn hp hq hc

theorem trivial_of_cutoff (hs : IsSolution p x y z ε q) (hp : 11 ≤ p)
    (hq : 3 ≤ q) (hc : oddLimit q ≤ p) : IsTrivialSolution x y z ε q := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  exact (not_lt.mpr hc) (odd_bounds hs hp hq hn).1

theorem trivial_ge97 (hs : IsSolution p x y z ε q) (hp : 97 ≤ p)
    (hq : 3 ≤ q) : IsTrivialSolution x y z ε q :=
  trivial_of_cutoff hs (by omega) hq (by unfold oddLimit; split_ifs <;> omega)

theorem trivial_ge67 (hs : IsSolution p x y z ε q) (hp : 67 ≤ p)
    (hq : 4 ≤ q) : IsTrivialSolution x y z ε q :=
  trivial_of_cutoff hs (by omega) (by omega) (by unfold oddLimit; split_ifs <;> omega)

theorem trivial_ge59 (hs : IsSolution p x y z ε q) (hp : 59 ≤ p)
    (hq : 5 ≤ q) : IsTrivialSolution x y z ε q :=
  trivial_of_cutoff hs (by omega) (by omega) (by unfold oddLimit; split_ifs <;> omega)

end CyclotomicForms.Section3
