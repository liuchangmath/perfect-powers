import CyclotomicForms.Section7.Fibers
import CyclotomicForms.Section7.PositivePair

/-!
# Infinitely many positive primitive pairs

The proof uses the adjacent multiples construction rather than real compactness.
The set is a set of ordered pairs, not a set of witnesses or just of indices.
-/

namespace CyclotomicForms
open Fourth

def PositivePairs : Set (ℤ × ℤ) :=
  {a | 0 < a.1 ∧ 0 < a.2 ∧ a.1 ≠ a.2 ∧ ∃ z : ℤ, IsSolution 5 a.1 a.2 z 0 2}

def pairRatio (a : ℤ × ℤ) : ℚ := ((a.1 : ℚ) - a.2) / (a.1 + a.2)

theorem large_positive_index (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ ∃ a ∈ PositivePairs, m ∈ fiber (pairRatio a) := by
  obtain ⟨m, hN, hm, U, V, hns, he, hu⟩ := large_positive_multiples N
  obtain ⟨x, y, z, hx, hy, hp⟩ := positive_pair_of_point hns hu
  have hexc : IsExceptionalSquare x y z :=
    ⟨m, U, V, hns, x, y, z, hm, he, hp, Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
  obtain ⟨hv, ha, hb, _⟩ := hp
  obtain ⟨_, hs, hr⟩ := Quintic.primitive_pair (r := U / V) ha hb
  have hr' : pairRatio (x,y) = U / V := by
    change ((x:ℚ) - y) / (x+y) = U / V
    rw [div_eq_iff (by exact_mod_cast hs : (x:ℚ) + y ≠ 0), hr, mul_comm]
  have hne : x ≠ y := by
    intro hxy
    have hnz : U / V ≠ 0 := div_ne_zero (by linarith) hv
    exact hnz (hr'.symm.trans (by simp [pairRatio, hxy]))
  refine ⟨m, hN, (x,y), ⟨hx, hy, hne, z, hexc.to_solution⟩, by omega, ?_⟩
  rw [he, hr']
  rfl

/-- The infinitude assertion of Theorem 1.1(3), without rank or height inputs. -/
theorem positivePairs_infinite : PositivePairs.Infinite := by
  intro hf
  have hs : (⋃ a ∈ PositivePairs, fiber (pairRatio a)).Finite :=
    hf.biUnion fun a _ ↦ fiber_finite (pairRatio a)
  obtain ⟨B, hB⟩ := hs.bddAbove
  obtain ⟨m, hm, a, ha, he⟩ := large_positive_index (B + 1)
  have hmb : m ≤ B := hB (Set.mem_iUnion₂.mpr ⟨a, ha, he⟩)
  omega

end CyclotomicForms
