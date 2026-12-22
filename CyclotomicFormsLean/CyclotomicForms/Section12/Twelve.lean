import CyclotomicForms.Section12.Thirteen
import CyclotomicForms.Section4.SeptDone

/-! Elimination of the entire twisted seventh form, including all composite
exponents. The twelve remaining triples still quantify over all integers. -/
namespace CyclotomicForms
variable {p n ε : ℕ} {x y z : ℤ}

theorem no_twisted_seven : ¬ IsSolution 7 x y z 1 n := by
  intro hs
  rcases (show 2 ≤ n from hs.hn).eq_or_lt with rfl|hn
  · exact Sept.no_twisted_square hs
  exact no_twisted_seven_from_three hn hs

def twelveTriples : Finset ((ℕ × ℕ) × ℕ) := thirteenTriples.erase ((7,2),1)

theorem twelveTriples_card : twelveTriples.card = 12 := by decide

theorem twelveTriples_exact : twelveTriples =
    {((7,2),0), ((11,2),0), ((11,2),1), ((13,2),0), ((13,2),1),
     ((17,2),0), ((17,2),1), ((19,2),0), ((19,2),1),
     ((5,3),0), ((5,3),1), ((7,3),0)} := by decide

def TwelveExclusions : Prop :=
  ∀ {p n ε : ℕ} {x y z : ℤ}, ((p,n),ε) ∈ twelveTriples →
    IsSolution p x y z ε n → IsTrivialSolution x y z ε n

private theorem avoid_seven (hs : IsSolution p x y z ε n) :
    ((p,n),ε) ≠ ((7,2),1) := by
  intro h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl,rfl⟩,rfl⟩
  exact no_twisted_seven hs

theorem classification_iff_twelve : ClassificationTheorem ↔ TwelveExclusions := by
  rw [classification_iff_thirteen]
  exact ⟨fun h _ _ _ _ _ _ hm hs ↦ h (Finset.mem_erase.mp hm).2 hs,
    fun h _ _ _ _ _ _ hm hs ↦ h (Finset.mem_erase.mpr ⟨avoid_seven hs,hm⟩) hs⟩

theorem classification_off_twelve_triples (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 1 < n) (hm : ((p,n),ε) ∉ twelveTriples) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  refine ⟨fun hs ↦ ?_, fun hc ↦ hc.isSolution hp ho he hn⟩
  exact (classification_off_thirteen hp ho he hn
    (fun h ↦ hm (Finset.mem_erase.mpr ⟨avoid_seven hs,h⟩))).mp hs

def RemainingSquarePoints : Prop :=
  (∀ t W : ℚ, Phi 7 t = W^2 → t = -1 ∨ t = 0) ∧
    ∀ p ∈ ({11,13,17,19} : Finset ℕ), RationalSquareInput p

theorem square_points_iff_reduced : SquarePoints ↔ RemainingSquarePoints := by
  constructor
  · intro h
    constructor
    · intro t W ht
      have hh := h 7 (by decide) 0 (.inl rfl) t W (by simpa using ht)
      exact (hh.resolve_right (by simp)).2
    · intro p hp
      exact h p (Finset.mem_insert_of_mem hp)
  · rintro ⟨h₇,h⟩ p hp
    rcases Finset.mem_insert.mp hp with rfl|hp
    · intro ε he t W hw
      rcases he with rfl|rfl
      · exact .inl ⟨rfl,h₇ t W (by simpa using hw)⟩
      · exact .inr ⟨rfl,((Sept.rational_twist t W).mp (by simpa using hw)).1⟩
    exact h p hp

/-- Exact normalized targets for the last two exponents. -/
structure TwelveCases : Prop where
  squares : RemainingSquarePoints
  cube5 : ∀ {X Y z : ℤ} {ε k : ℕ} {v : Fin 4 → ℤ},
    IsSolution 5 X Y z ε 3 → |Y| < X → 100000 < |z| → k < 3 →
    Section6.CubeFactor X Y k ε v → Section6.FiveCubeFilter.rows ε k X Y → False
  cube7 : SharpSevenCube

theorem classification_iff_twelve_cases : ClassificationTheorem ↔ TwelveCases := by
  rw [classification_iff_sharp]
  exact ⟨fun h ↦ ⟨square_points_iff_reduced.mp h.squares,h.cube5,h.cube7⟩,
    fun h ↦ ⟨square_points_iff_reduced.mpr h.squares,h.cube5,h.cube7⟩⟩

end CyclotomicForms
