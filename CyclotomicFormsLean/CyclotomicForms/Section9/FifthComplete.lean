import CyclotomicForms.Section9.FifthSum
import CyclotomicForms.Section9.FifthTame
import CyclotomicForms.Section9.UnitFive
import CyclotomicForms.Section9.Range

/-! §9. The height bound and the exclusion of large exponents, with
no local estimates or numerical comparisons assumed. The double
cover works for composite exponents too. -/

namespace CyclotomicForms.Section9

open OAI.NumberTheory.Beal.Cyclic Real Section3
open scoped Classical
variable {X x y z : ℤ} {q ε n : ℕ}

theorem jets_of_solution (hs : IsSolution 5 X y z ε q)
    {p : Nat.Primes} {w : PadicAlgCl p.val} (hw : IsPrimitiveRoot w 5) :
    ∃ j, FifthJets w j X y z q ε := by
  by_cases h5 : p.val = 5
  · refine ⟨0,fun t ht => ?_⟩
    obtain ⟨ha,hb,hc⟩ := unit_five h5 hs ht
    have hz := small_slot_zero hs (Or.inr (Or.inr h5))
    simpa [atOrder, slot, hz, cost, h5] using And.intro hb (And.intro hc ha)
  obtain ⟨j,hj⟩ := tame_fifth h5 hw hs
  refine ⟨j, fun t ht => ?_⟩
  simpa only [atOrder, slot, cost, h5, ↓reduceIte, neg_zero] using hj t ht

theorem quintic_cover (hs : IsSolution 5 X y z ε q) (hy : |y| < X) (hq : 5 ≤ q) :
    QuinticCover q X z :=
  cover_of_jets hs hy hq (fun hw => jets_of_solution hs hw)

theorem quintic_height (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) (hq : 5 ≤ q) :
    log (max |x| |y| : ℤ) < logCap q := by
  obtain ⟨X,Y,hs',_,rfl,_,hy,_⟩ := hs.normalization hn
  exact log_height hs hn hq ((quintic_cover hs' hy hq).comparison hq)

theorem quintic_box (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) (hq : 11 ≤ q) :
    q < 67 ∧ 11 ≤ |z| ∧ |z| ≤ zCap q :=
  power_base_bounds hs hn hq (quintic_height hs hn (by omega))

theorem trivial_prime_ge23 (hs : IsSolution 5 x y z ε q) (hq : q.Prime) (hl : 23 ≤ q) :
    IsTrivialSolution x y z ε q := by
  by_cases hn : |x| = |y|
  · exact hs.trivial_of_abs_eq hn
  exact trivial_of_log_cap hs hq hl (quintic_height hs hn (by omega))

theorem trivial_dvd_ge23 (hs : IsSolution 5 x y z ε n) (hq : q.Prime)
    (hl : 23 ≤ q) (hd : q ∣ n) : IsTrivialSolution x y z ε n :=
  hs.trivial_of_abs_eq (trivial_prime_ge23 (hs.reduceExponent hq.one_lt hd) hq hl).abs_eq

theorem trivial_ge67 (hs : IsSolution 5 x y z ε n) (hn : 67 ≤ n) :
    IsTrivialSolution x y z ε n := by
  apply hs.trivial_of_abs_eq
  by_contra hd
  exact (not_lt.mpr hn) (quintic_box hs hd (by omega)).1

end CyclotomicForms.Section9
