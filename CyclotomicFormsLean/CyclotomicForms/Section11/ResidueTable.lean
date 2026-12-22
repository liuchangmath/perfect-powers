import CyclotomicForms.Section11.ResidueRing

/-! The seven possible unit exponents, both twists, and every
quadruple of coefficients modulo 7. The first two coordinates are read modulo 49. -/
namespace CyclotomicForms.Section11.Residue

def allowed (ε : ℕ) (k x y : ℤ) : Prop :=
  (ε = 0 ∧ k = 0 ∧ (49 ∣ x ∨ 49 ∣ y)) ∨
  (ε = 0 ∧ k = 1 ∧ 49 ∣ x-y) ∨
  (ε = 0 ∧ k = 3 ∧ 49 ∣ x+y) ∨
  (ε = 1 ∧ k = 0 ∧ 49 ∣ x+y) ∨
  (ε = 1 ∧ k = -3 ∧ (49 ∣ x ∨ 49 ∣ y)) ∨
  (ε = 1 ∧ k = -2 ∧ 49 ∣ x-y)

instance (ε : ℕ) (k x y : ℤ) : Decidable (allowed ε k x y) := by
  unfold allowed
  infer_instance

def test (ε : ℕ) (k : ℤ) (v : V) : Prop :=
  let w := (V.factor ε k).prod v.seven
  49 ∣ w.c → 49 ∣ w.d → (7 ∣ w.a ∧ 7 ∣ w.b) ∨ allowed ε k w.a w.b

instance (ε : ℕ) (k : ℤ) (v : V) : Decidable (test ε k v) := by
  unfold test
  dsimp only
  infer_instance

def row (ε : ℕ) (k : ℤ) (a : Fin 7) : Prop :=
  ∀ b c d : Fin 7, test ε k ⟨a,b,c,d⟩

instance (ε : ℕ) (k : ℤ) (a : Fin 7) : Decidable (row ε k a) := by
  unfold row
  infer_instance

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
-- Tests for each leading coefficient, evaluated by the kernel.
private theorem r0_0_0 : row 0 (-3) 0 := by decide +kernel
private theorem r0_0_1 : row 0 (-3) 1 := by decide +kernel
private theorem r0_0_2 : row 0 (-3) 2 := by decide +kernel
private theorem r0_0_3 : row 0 (-3) 3 := by decide +kernel
private theorem r0_0_4 : row 0 (-3) 4 := by decide +kernel
private theorem r0_0_5 : row 0 (-3) 5 := by decide +kernel
private theorem r0_0_6 : row 0 (-3) 6 := by decide +kernel
private theorem r0_1_0 : row 0 (-2) 0 := by decide +kernel
private theorem r0_1_1 : row 0 (-2) 1 := by decide +kernel
private theorem r0_1_2 : row 0 (-2) 2 := by decide +kernel
private theorem r0_1_3 : row 0 (-2) 3 := by decide +kernel
private theorem r0_1_4 : row 0 (-2) 4 := by decide +kernel
private theorem r0_1_5 : row 0 (-2) 5 := by decide +kernel
private theorem r0_1_6 : row 0 (-2) 6 := by decide +kernel
private theorem r0_2_0 : row 0 (-1) 0 := by decide +kernel
private theorem r0_2_1 : row 0 (-1) 1 := by decide +kernel
private theorem r0_2_2 : row 0 (-1) 2 := by decide +kernel
private theorem r0_2_3 : row 0 (-1) 3 := by decide +kernel
private theorem r0_2_4 : row 0 (-1) 4 := by decide +kernel
private theorem r0_2_5 : row 0 (-1) 5 := by decide +kernel
private theorem r0_2_6 : row 0 (-1) 6 := by decide +kernel
private theorem r0_3_0 : row 0 (0) 0 := by decide +kernel
private theorem r0_3_1 : row 0 (0) 1 := by decide +kernel
private theorem r0_3_2 : row 0 (0) 2 := by decide +kernel
private theorem r0_3_3 : row 0 (0) 3 := by decide +kernel
private theorem r0_3_4 : row 0 (0) 4 := by decide +kernel
private theorem r0_3_5 : row 0 (0) 5 := by decide +kernel
private theorem r0_3_6 : row 0 (0) 6 := by decide +kernel
private theorem r0_4_0 : row 0 (1) 0 := by decide +kernel
private theorem r0_4_1 : row 0 (1) 1 := by decide +kernel
private theorem r0_4_2 : row 0 (1) 2 := by decide +kernel
private theorem r0_4_3 : row 0 (1) 3 := by decide +kernel
private theorem r0_4_4 : row 0 (1) 4 := by decide +kernel
private theorem r0_4_5 : row 0 (1) 5 := by decide +kernel
private theorem r0_4_6 : row 0 (1) 6 := by decide +kernel
private theorem r0_5_0 : row 0 (2) 0 := by decide +kernel
private theorem r0_5_1 : row 0 (2) 1 := by decide +kernel
private theorem r0_5_2 : row 0 (2) 2 := by decide +kernel
private theorem r0_5_3 : row 0 (2) 3 := by decide +kernel
private theorem r0_5_4 : row 0 (2) 4 := by decide +kernel
private theorem r0_5_5 : row 0 (2) 5 := by decide +kernel
private theorem r0_5_6 : row 0 (2) 6 := by decide +kernel
private theorem r0_6_0 : row 0 (3) 0 := by decide +kernel
private theorem r0_6_1 : row 0 (3) 1 := by decide +kernel
private theorem r0_6_2 : row 0 (3) 2 := by decide +kernel
private theorem r0_6_3 : row 0 (3) 3 := by decide +kernel
private theorem r0_6_4 : row 0 (3) 4 := by decide +kernel
private theorem r0_6_5 : row 0 (3) 5 := by decide +kernel
private theorem r0_6_6 : row 0 (3) 6 := by decide +kernel
private theorem r1_0_0 : row 1 (-3) 0 := by decide +kernel
private theorem r1_0_1 : row 1 (-3) 1 := by decide +kernel
private theorem r1_0_2 : row 1 (-3) 2 := by decide +kernel
private theorem r1_0_3 : row 1 (-3) 3 := by decide +kernel
private theorem r1_0_4 : row 1 (-3) 4 := by decide +kernel
private theorem r1_0_5 : row 1 (-3) 5 := by decide +kernel
private theorem r1_0_6 : row 1 (-3) 6 := by decide +kernel
private theorem r1_1_0 : row 1 (-2) 0 := by decide +kernel
private theorem r1_1_1 : row 1 (-2) 1 := by decide +kernel
private theorem r1_1_2 : row 1 (-2) 2 := by decide +kernel
private theorem r1_1_3 : row 1 (-2) 3 := by decide +kernel
private theorem r1_1_4 : row 1 (-2) 4 := by decide +kernel
private theorem r1_1_5 : row 1 (-2) 5 := by decide +kernel
private theorem r1_1_6 : row 1 (-2) 6 := by decide +kernel
private theorem r1_2_0 : row 1 (-1) 0 := by decide +kernel
private theorem r1_2_1 : row 1 (-1) 1 := by decide +kernel
private theorem r1_2_2 : row 1 (-1) 2 := by decide +kernel
private theorem r1_2_3 : row 1 (-1) 3 := by decide +kernel
private theorem r1_2_4 : row 1 (-1) 4 := by decide +kernel
private theorem r1_2_5 : row 1 (-1) 5 := by decide +kernel
private theorem r1_2_6 : row 1 (-1) 6 := by decide +kernel
private theorem r1_3_0 : row 1 (0) 0 := by decide +kernel
private theorem r1_3_1 : row 1 (0) 1 := by decide +kernel
private theorem r1_3_2 : row 1 (0) 2 := by decide +kernel
private theorem r1_3_3 : row 1 (0) 3 := by decide +kernel
private theorem r1_3_4 : row 1 (0) 4 := by decide +kernel
private theorem r1_3_5 : row 1 (0) 5 := by decide +kernel
private theorem r1_3_6 : row 1 (0) 6 := by decide +kernel
private theorem r1_4_0 : row 1 (1) 0 := by decide +kernel
private theorem r1_4_1 : row 1 (1) 1 := by decide +kernel
private theorem r1_4_2 : row 1 (1) 2 := by decide +kernel
private theorem r1_4_3 : row 1 (1) 3 := by decide +kernel
private theorem r1_4_4 : row 1 (1) 4 := by decide +kernel
private theorem r1_4_5 : row 1 (1) 5 := by decide +kernel
private theorem r1_4_6 : row 1 (1) 6 := by decide +kernel
private theorem r1_5_0 : row 1 (2) 0 := by decide +kernel
private theorem r1_5_1 : row 1 (2) 1 := by decide +kernel
private theorem r1_5_2 : row 1 (2) 2 := by decide +kernel
private theorem r1_5_3 : row 1 (2) 3 := by decide +kernel
private theorem r1_5_4 : row 1 (2) 4 := by decide +kernel
private theorem r1_5_5 : row 1 (2) 5 := by decide +kernel
private theorem r1_5_6 : row 1 (2) 6 := by decide +kernel
private theorem r1_6_0 : row 1 (3) 0 := by decide +kernel
private theorem r1_6_1 : row 1 (3) 1 := by decide +kernel
private theorem r1_6_2 : row 1 (3) 2 := by decide +kernel
private theorem r1_6_3 : row 1 (3) 3 := by decide +kernel
private theorem r1_6_4 : row 1 (3) 4 := by decide +kernel
private theorem r1_6_5 : row 1 (3) 5 := by decide +kernel
private theorem r1_6_6 : row 1 (3) 6 := by decide +kernel

theorem test_all {ε : ℕ} {k : ℤ} (he : ε = 0 ∨ ε = 1) (hl : -3 ≤ k)
    (hu : k ≤ 3) (a b c d : Fin 7) : test ε k ⟨a,b,c,d⟩ := by
  suffices h : row ε k a from h b c d
  rcases he with rfl|rfl <;> interval_cases k <;> fin_cases a
  · exact r0_0_0
  · exact r0_0_1
  · exact r0_0_2
  · exact r0_0_3
  · exact r0_0_4
  · exact r0_0_5
  · exact r0_0_6
  · exact r0_1_0
  · exact r0_1_1
  · exact r0_1_2
  · exact r0_1_3
  · exact r0_1_4
  · exact r0_1_5
  · exact r0_1_6
  · exact r0_2_0
  · exact r0_2_1
  · exact r0_2_2
  · exact r0_2_3
  · exact r0_2_4
  · exact r0_2_5
  · exact r0_2_6
  · exact r0_3_0
  · exact r0_3_1
  · exact r0_3_2
  · exact r0_3_3
  · exact r0_3_4
  · exact r0_3_5
  · exact r0_3_6
  · exact r0_4_0
  · exact r0_4_1
  · exact r0_4_2
  · exact r0_4_3
  · exact r0_4_4
  · exact r0_4_5
  · exact r0_4_6
  · exact r0_5_0
  · exact r0_5_1
  · exact r0_5_2
  · exact r0_5_3
  · exact r0_5_4
  · exact r0_5_5
  · exact r0_5_6
  · exact r0_6_0
  · exact r0_6_1
  · exact r0_6_2
  · exact r0_6_3
  · exact r0_6_4
  · exact r0_6_5
  · exact r0_6_6
  · exact r1_0_0
  · exact r1_0_1
  · exact r1_0_2
  · exact r1_0_3
  · exact r1_0_4
  · exact r1_0_5
  · exact r1_0_6
  · exact r1_1_0
  · exact r1_1_1
  · exact r1_1_2
  · exact r1_1_3
  · exact r1_1_4
  · exact r1_1_5
  · exact r1_1_6
  · exact r1_2_0
  · exact r1_2_1
  · exact r1_2_2
  · exact r1_2_3
  · exact r1_2_4
  · exact r1_2_5
  · exact r1_2_6
  · exact r1_3_0
  · exact r1_3_1
  · exact r1_3_2
  · exact r1_3_3
  · exact r1_3_4
  · exact r1_3_5
  · exact r1_3_6
  · exact r1_4_0
  · exact r1_4_1
  · exact r1_4_2
  · exact r1_4_3
  · exact r1_4_4
  · exact r1_4_5
  · exact r1_4_6
  · exact r1_5_0
  · exact r1_5_1
  · exact r1_5_2
  · exact r1_5_3
  · exact r1_5_4
  · exact r1_5_5
  · exact r1_5_6
  · exact r1_6_0
  · exact r1_6_1
  · exact r1_6_2
  · exact r1_6_3
  · exact r1_6_4
  · exact r1_6_5
  · exact r1_6_6

end CyclotomicForms.Section11.Residue
