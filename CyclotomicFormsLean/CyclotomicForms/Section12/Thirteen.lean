import CyclotomicForms.Section12.CurveInputs
import CyclotomicForms.Section8.CubeSplitDone

/-! Exact residual triples, using the unconditional twisted seventh-form
cubic exclusion. The height and unit conditions below are consequences
of a putative counterexample and are not extra hypotheses on the theorem. -/
namespace CyclotomicForms
open Section8.CubeSplit
variable {p n ε : ℕ} {x y z : ℤ}

def thirteenTriples : Finset ((ℕ × ℕ) × ℕ) := fourteenTriples.erase ((7,3),1)

theorem thirteenTriples_card : thirteenTriples.card = 13 := by decide

def ThirteenExclusions : Prop :=
  ∀ {p n ε : ℕ} {x y z : ℤ}, ((p,n),ε) ∈ thirteenTriples →
    IsSolution p x y z ε n → IsTrivialSolution x y z ε n

private theorem avoid_twist (hs : IsSolution p x y z ε n) :
    ((p,n),ε) ≠ ((7,3),1) := by
  intro he
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨⟨rfl,rfl⟩,rfl⟩
  exact no_twist hs

theorem classification_iff_thirteen : ClassificationTheorem ↔ ThirteenExclusions := by
  rw [classification_iff_fourteen]
  exact ⟨fun h _ _ _ _ _ _ hm hs ↦ h (Finset.mem_erase.mp hm).2 hs,
    fun h _ _ _ _ _ _ hm hs ↦ h (Finset.mem_erase.mpr ⟨avoid_twist hs,hm⟩) hs⟩

theorem classification_off_thirteen (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 1 < n) (hm : ((p,n),ε) ∉ thirteenTriples) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  refine ⟨fun hs ↦ ?_, fun hc ↦ hc.isSolution hp ho he hn⟩
  apply (classification_off_seven hp ho he hn _).mp hs
  intro h
  exact hm (Finset.mem_erase.mpr ⟨avoid_twist hs,
    Finset.mem_product.mpr ⟨h,by simpa using he⟩⟩)

theorem classification_twist_from_three_except_five (hp : p.Prime) (ho : Odd p)
    (hn : 3 ≤ n) (hex : (p,n) ≠ (5,3)) :
    IsSolution p x y z 1 n ↔ Classified p x y z 1 n := by
  apply classification_off_thirteen hp ho (.inr rfl) (by omega)
  simp [thirteenTriples,fourteenTriples,sevenPairs] at hex ⊢
  omega

theorem no_twisted_seven_from_three (hn : 3 ≤ n) : ¬ IsSolution 7 x y z 1 n := by
  intro hs
  rcases hn.eq_or_lt with rfl|h
  · exact no_twist hs
  exact (by decide : (1 : ℕ) ≠ 0) (trivial_from_four (by decide) h hs).1

/-- A necessary and sufficient remaining exclusion for the seventh-form cubic. -/
def SharpSevenCube : Prop := ∀ {X Y z : ℤ}, IsSolution 7 X Y z 0 3 → |Y| < X →
    Squarefree z → 185000000000000000 < X → Real.log X < 54.02 →
    Real.log (|z|:ℤ) < 107.81 →
    ((Factor X Y 0 0 ∧ (9 ∣ X ∨ 9 ∣ Y)) ∨
     (Factor X Y 0 1 ∧ 9 ∣ X-Y ∧ 400000000000000000 < X)) → False

theorem seven_cube_iff_sharp :
    (∀ {x y z : ℤ} {ε : ℕ}, IsSolution 7 x y z ε 3 → IsTrivialSolution x y z ε 3) ↔
      SharpSevenCube := by
  constructor
  · intro h X Y z s hy
    exact ((hy.trans_le (le_abs_self _)).ne' (h s).abs_eq).elim
  intro h x y z ε hs
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨X,Y,s,_,_,_,hy,_⟩ := hs.normalization hn
  have hd := (hy.trans_le (le_abs_self X)).ne'
  obtain ⟨rfl,sq,lb,opt⟩ := necessary s hd
  have hl : Real.log (max |X| |Y| : ℤ) < 54.02 ∧ Real.log (|z|:ℤ) < 107.81 := by
    simpa using Section8.SevenCube.height s hd
  rw [max_eq_left (hy.trans_le (le_abs_self X)).le, abs_of_pos ((abs_nonneg Y).trans_lt hy)] at lb opt hl
  exact h s hy sq lb hl.1 hl.2 opt

structure SharpCases : Prop where
  squares : SquarePoints
  cube5 : ∀ {X Y z : ℤ} {ε k : ℕ} {v : Fin 4 → ℤ},
    IsSolution 5 X Y z ε 3 → |Y| < X → 100000 < |z| → k < 3 →
    Section6.CubeFactor X Y k ε v → Section6.FiveCubeFilter.rows ε k X Y → False
  cube7 : SharpSevenCube

theorem classification_iff_sharp : ClassificationTheorem ↔ SharpCases := by
  constructor
  · intro h
    obtain ⟨sq,cu⟩ := classification_iff_points_and_cubes.mp h
    exact ⟨sq,(classification_iff_remaining.mp h).cube5,
      seven_cube_iff_sharp.mp (fun s ↦ cu (.inr rfl) s)⟩
  intro h
  apply classification_iff_remaining.mpr
  refine ⟨?_,h.cube5,?_⟩
  · intro p ε X Y z hp s hy
    have hm : p ∈ squarePrimes := by simpa [squarePrimes] using hp
    have ht := (square_iff_rational s.hp s.hodd (by omega)).mpr (h.squares p hm) s
    exact (hy.trans_le (le_abs_self _)).ne' ht.abs_eq
  · intro X Y z ε s hy _
    exact (hy.trans_le (le_abs_self _)).ne' (seven_cube_iff_sharp.mpr h.cube7 s).abs_eq

end CyclotomicForms
