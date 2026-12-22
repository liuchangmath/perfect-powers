import CyclotomicForms.Section12.SevenPairs
import CyclotomicForms.Section12.Restricted
import CyclotomicForms.Section6.NinthDone
import CyclotomicForms.Section8.FourthDone

/-! All exponents ≥ 4, including the two composite exponents which
previously required a square or cube hypothesis. -/
namespace CyclotomicForms
open Section6
variable {p n ε : ℕ} {x y z : ℤ}

theorem classification_off_seven (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 1 < n) (hm : (p,n) ∉ sevenPairs) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  by_cases h : (p,n) ∈ nineRaw
  · rw [show nineRaw = insert (5,9) (insert (7,4) sevenPairs) by decide,
      Finset.mem_insert, Finset.mem_insert, Prod.mk.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | hc
    · exact ⟨fun hs ↦ .inr (.inl ⟨by decide, Section6.trivial_five_nine hs⟩),
        fun hc ↦ hc.isSolution hp ho he hn⟩
    · exact ⟨fun hs ↦ .inr (.inl ⟨by decide, Section8.trivial_seven_four hs⟩),
        fun hc ↦ hc.isSolution hp ho he hn⟩
    · exact (hm hc).elim
  exact classification_off_nine hp ho he hn h

/-- This includes the entire Eisenstein parameterization for p = 3. -/
theorem classification_from_four (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 4 ≤ n) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  apply classification_off_seven hp ho he (by omega)
  simp [sevenPairs]
  omega

theorem trivial_from_four (hp : 5 ≤ p) (hn : 4 ≤ n) (hs : IsSolution p x y z ε n) :
    IsTrivialSolution x y z ε n := by
  rcases (classification_from_four hs.hp hs.hodd hs.hε hn).mp hs with
    ⟨h,_⟩ | ⟨_,h⟩ | ⟨_,h,_⟩
  · omega
  · exact h
  · omega

theorem classification_five_except_cube (he : ε = 0 ∨ ε = 1) (hn : 1 < n) (hc : n ≠ 3) :
    IsSolution 5 x y z ε n ↔ Classified 5 x y z ε n := by
  apply classification_off_seven (by decide) (by decide) he hn
  simp [sevenPairs,hc]

/-- Remaining inputs, with all previous restrictions retained. -/
structure RemainingCases : Prop where
  squares : ∀ {p ε : ℕ} {X Y z : ℤ}, p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 →
    IsSolution p X Y z ε 2 → |Y| < X → False
  cube5 : ∀ {X Y z : ℤ} {ε k : ℕ} {v : Fin 4 → ℤ},
    IsSolution 5 X Y z ε 3 → |Y| < X → 100000 < |z| → k < 3 →
    CubeFactor X Y k ε v → FiveCubeFilter.rows ε k X Y → False
  cube7 : ∀ {X Y z : ℤ} {ε : ℕ}, IsSolution 7 X Y z ε 3 → |Y| < X →
    Section8.SevenCube.Remaining X Y z ε → False

theorem classification_iff_remaining : ClassificationTheorem ↔ RemainingCases := by
  rw [classification_iff_restricted]
  constructor
  · exact fun h ↦ ⟨h.squares,h.cube5,h.cube7⟩
  · intro h
    refine ⟨h.squares,?_,h.cube5,h.cube7,?_,?_⟩
    · apply Section3.square23_iff_independent.mp
      intro X Y z ε hs
      exact Section3.trivial_square23 hs
    · intro X Y z a b hs hy
      exact ((hy.trans_le (le_abs_self _)).ne' (Section10.trivial_five_five hs).abs_eq).elim
    · intro X Y z k ε v hs hy
      exact ((hy.trans_le (le_abs_self _)).ne' (Section11.trivial_five_seven hs).abs_eq).elim

end CyclotomicForms
