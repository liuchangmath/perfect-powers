import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Module.Basic

/-!
# Descent through 2E and 4E

The local inputs are explicit hypotheses. A place of residue characteristic 2
is indexed by ι. At a point of positive depth, `safe i X` means that the
leading coefficient of the abscissa is different from 1 and from A*B.
The induction measure uses a fixed place. The witness for the conclusion may
vary from point to point, as is needed when 2 splits for p = 17.
-/
namespace CyclotomicForms.SquareDescent

variable {G ι : Type*} [AddCommGroup G] {P : G}

structure LocalData (G ι : Type*) [AddCommGroup G] (P : G) where
  base : ι
  depth : ι → G → ℕ
  safe : ι → G → Prop
  /-- A half of P is required for rewriting 3P as −P modulo 8E. -/
  half : ∃ R : G, (2:ℕ) • R = P
  /-- All-zero indicators, all-one indicators, or mixed indicators. -/
  split : ∀ S : G, (∃ Y : G, (2:ℕ) • S = (4:ℕ) • Y) ∨
    (∃ Y : G, (2:ℕ) • S = P + (4:ℕ) • Y) ∨
    ∃ i : ι, depth i ((2:ℕ) • S) = 1 ∧ safe i ((2:ℕ) • S)
  four : ∀ i S, (4:ℕ) • S ≠ 0 → 0 < depth i ((4:ℕ) • S)
  double : ∀ i V, 0 < depth i V →
    depth i ((2:ℕ) • V) = depth i V + 1 ∧ (safe i V → safe i ((2:ℕ) • V))
  pivot : 0 < depth base ((2:ℕ) • P) ∧ safe base ((2:ℕ) • P)
  shift : ∀ V, 2 ≤ depth base V →
    0 < depth base ((2:ℕ) • P + V) ∧ safe base ((2:ℕ) • P + V)

namespace LocalData
variable (D : LocalData G ι P)

theorem eight (i : ι) (S : G) (hn : (8:ℕ) • S ≠ 0) :
    2 ≤ D.depth i ((8:ℕ) • S) := by
  have e : (8:ℕ) • S = (2:ℕ) • ((4:ℕ) • S) := (mul_smul (2:ℕ) 4 S)
  have h4 := D.four i S (fun h => hn (by rw [e,h,smul_zero]))
  rw [e,(D.double i _ h4).1]
  exact Nat.succ_le_succ h4

/-- Nonzero fourfold multiples admit a place with a safe leading coefficient. -/
theorem four_safe (S : G) (hn : (4:ℕ) • S ≠ 0) :
    ∃ i, D.safe i ((4:ℕ) • S) := by
  generalize hd : D.depth D.base ((4:ℕ) • S) = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    have e : (4:ℕ) • S = (2:ℕ) • ((2:ℕ) • S) := (mul_smul (2:ℕ) 2 S)
    rcases D.split S with ⟨Y,hY⟩ | ⟨Y,hY⟩ | ⟨i,h1,h2⟩
    · have e' : (4:ℕ) • S = (2:ℕ) • ((4:ℕ) • Y) := by rw [e,hY]
      have hy : (4:ℕ) • Y ≠ 0 := fun h => hn (by rw [e',h,smul_zero])
      have hlt : D.depth D.base ((4:ℕ) • Y) < n := by
        rw [← hd,e',(D.double _ _ (D.four D.base Y hy)).1]
        exact Nat.lt_succ_self _
      obtain ⟨j,hj⟩ := ih _ hlt Y hy rfl
      rw [e']
      exact ⟨j,(D.double _ _ (D.four j Y hy)).2 hj⟩
    · rw [e,hY,smul_add,← mul_smul]
      change ∃ i, D.safe i ((2:ℕ) • P + (8:ℕ) • Y)
      refine ⟨D.base,?_⟩
      by_cases hz : (8:ℕ) • Y = 0
      · rw [hz,add_zero]
        exact D.pivot.2
      exact (D.shift _ (D.eight D.base Y hz)).2
    · rw [e]
      exact ⟨i,(D.double i _ (by rw [h1]; decide)).2 h2⟩

theorem eight_safe (S : G) (hn : (8:ℕ) • S ≠ 0) :
    ∃ i, 2 ≤ D.depth i ((8:ℕ) • S) ∧ D.safe i ((8:ℕ) • S) := by
  obtain ⟨i,hi⟩ := D.four_safe ((2:ℕ) • S) (by rw [← mul_smul]; exact hn)
  rw [← mul_smul] at hi
  exact ⟨i,D.eight i S hn,hi⟩

/-- Either a local obstruction holds, or the point is ±P plus a deep point,
or the point is ±P itself. -/
theorem alternatives (S : G) (hn : (2:ℕ) • S ≠ 0) :
    (∃ i, 0 < D.depth i ((2:ℕ) • S) ∧ D.safe i ((2:ℕ) • S)) ∨
    ∃ U V : G, (2:ℕ) • S = U + V ∧ (U = P ∨ U = -P) ∧
      (V = 0 ∨ ∃ i, 2 ≤ D.depth i V ∧ D.safe i V) := by
  have deep (Y : G) : (8:ℕ) • Y = 0 ∨
      ∃ i, 2 ≤ D.depth i ((8:ℕ) • Y) ∧ D.safe i ((8:ℕ) • Y) :=
    or_iff_not_imp_left.mpr (D.eight_safe Y)
  rcases D.split S with ⟨Y,hY⟩ | ⟨Y,hY⟩ | ⟨i,h1,h2⟩
  · rw [hY] at hn ⊢
    obtain ⟨i,hi⟩ := D.four_safe Y hn
    exact .inl ⟨i,D.four i Y hn,hi⟩
  · right
    rw [hY,show (4:ℕ) • Y = (2:ℕ) • ((2:ℕ) • Y) from (mul_smul (2:ℕ) 2 Y)]
    rcases D.split Y with ⟨V,hV⟩ | ⟨V,hV⟩ | ⟨i,h1,h2⟩
    · rw [hV,← mul_smul]
      exact ⟨_,_,rfl,.inl rfl,deep V⟩
    · obtain ⟨R,hR⟩ := D.half
      refine ⟨-P,_,?_,.inr rfl,deep (V+R)⟩
      rw [hV,← hR]
      abel
    · have hh := D.double i _ (show 0 < D.depth i ((2:ℕ) • Y) by rw [h1]; decide)
      exact ⟨_,_,rfl,.inl rfl,.inr ⟨i,by rw [hh.1,h1],hh.2 h2⟩⟩
  · exact .inl ⟨i,by rw [h1]; decide,h2⟩

theorem only_pivots (B : G → Prop)
    (away : ∀ i X, 0 < D.depth i X → D.safe i X → ¬ B X)
    (near : ∀ i U V, U = P ∨ U = -P → 2 ≤ D.depth i V → D.safe i V → ¬ B (U + V))
    (S : G) (hn : (2:ℕ) • S ≠ 0) (h : B ((2:ℕ) • S)) :
    (2:ℕ) • S = P ∨ (2:ℕ) • S = -P := by
  rcases D.alternatives S hn with ⟨i,h1,h2⟩ | ⟨U,V,he,hU,hV⟩
  · exact (away i _ h1 h2 h).elim
  rw [he] at h ⊢
  rcases hV with rfl | ⟨i,h1,h2⟩
  · rwa [add_zero]
  exact (near i U V hU h1 h2 h).elim

end LocalData
end CyclotomicForms.SquareDescent
