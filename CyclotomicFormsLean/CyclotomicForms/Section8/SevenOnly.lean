import CyclotomicForms.Section8.UnitInputs

/-!
# §8. Split-prime sieve at index seven

The two fields below retain the unit coverage and certificate obligations
for the q = 5 box and the 7 ≤ q ≤ 110 box, respectively. The bound on q
itself follows from the comparison at index seven.
-/
namespace CyclotomicForms.Section8

structure SevenInputs : Prop where
  seven5 : UnitData 7 5 (10 ^ 50)
  sevenLarge : ∀ q : ℕ, q.Prime → 7 ≤ q → q ≤ 110 → UnitData 7 q (10 ^ 27)

theorem SevenInputs.seven {q ε : ℕ} {x y z : ℤ} (d : SevenInputs)
    (c : Section5.ComparisonSeven) (hq : q.Prime) (h5 : 5 ≤ q)
    (hs : IsSolution 7 x y z ε q) : IsTrivialSolution x y z ε q := by
  by_cases hn : |x| = |y|
  · exact hs.trivial_of_abs_eq hn
  exfalso
  rcases seven_box c hq h5 hs hn with ⟨rfl, hb⟩ | ⟨h7, hu, hb⟩
  · exact (d.seven5.toFieldData (.inl rfl)).exclude hs (by decide) hn
      (by push_cast; exact hb)
  have hc : (7 - 1).Coprime q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 7 - 1) hd
    omega
  exact ((d.sevenLarge q hq h7 hu).toFieldData (.inl rfl)).exclude hs hc hn
    (by push_cast; exact hb)

end CyclotomicForms.Section8
