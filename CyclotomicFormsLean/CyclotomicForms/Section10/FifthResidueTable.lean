import CyclotomicForms.Section11.ResidueRing

/-!
# §10. The four fifth-power classes modulo 25

The four complex embeddings identify the integral power-basis coefficients.
Fifth powers modulo 25 depend only on the input modulo 5. We test the
two twists and all pairs of unit exponents against the resulting residues.
-/
namespace CyclotomicForms.Section10
open Section11.Residue

namespace FifthResidue

def prefactor (ε j k : ℕ) : V :=
  (V.factor ε k).prod ((V.mk 0 1 0 0).power j)

def fifth (v : V) : V :=
  let t := v.prod v
  (t.prod t).prod v

def allowed (ε j k : ℕ) (x y : ℤ) : Prop :=
  (ε = 0 ∧ k = 0 ∧ j = 0 ∧ 25 ∣ y) ∨
  (ε = 0 ∧ k = 0 ∧ j = 1 ∧ 25 ∣ x) ∨
  (ε = 0 ∧ k = 1 ∧ j = 0 ∧ 25 ∣ x - y) ∨
  (ε = 1 ∧ k = 0 ∧ j = 0 ∧ 25 ∣ x + y)

private instance (ε j k : ℕ) (x y : ℤ) : Decidable (allowed ε j k x y) := by
  unfold allowed
  infer_instance

private def row (ε j k : ℕ) : Prop :=
  ∀ a b c d : Fin 5,
    let w := (prefactor ε j k).prod (fifth ⟨a,b,c,d⟩)
    25 ∣ w.c → 25 ∣ w.d → (5 ∣ w.a ∧ 5 ∣ w.b) ∨ allowed ε j k w.a w.b

private instance (ε j k : ℕ) : Decidable (row ε j k) := by
  unfold row
  dsimp only
  infer_instance

set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

-- Each group covers five exponents k and all 625 input residues.
private theorem group00 : ∀ k : Fin 5, row 0 0 k := by decide +kernel
private theorem group01 : ∀ k : Fin 5, row 0 1 k := by decide +kernel
private theorem group02 : ∀ k : Fin 5, row 0 2 k := by decide +kernel
private theorem group03 : ∀ k : Fin 5, row 0 3 k := by decide +kernel
private theorem group04 : ∀ k : Fin 5, row 0 4 k := by decide +kernel
private theorem group10 : ∀ k : Fin 5, row 1 0 k := by decide +kernel
private theorem group11 : ∀ k : Fin 5, row 1 1 k := by decide +kernel
private theorem group12 : ∀ k : Fin 5, row 1 2 k := by decide +kernel
private theorem group13 : ∀ k : Fin 5, row 1 3 k := by decide +kernel
private theorem group14 : ∀ k : Fin 5, row 1 4 k := by decide +kernel

theorem test_all {ε j k : ℕ} (he : ε = 0 ∨ ε = 1) (hj : j < 5) (hk : k < 5)
    (a b c d : Fin 5) :
    let w := (prefactor ε j k).prod (fifth ⟨a,b,c,d⟩)
    25 ∣ w.c → 25 ∣ w.d → (5 ∣ w.a ∧ 5 ∣ w.b) ∨ allowed ε j k w.a w.b := by
  suffices h : row ε j k from h a b c d
  rcases he with rfl | rfl <;> interval_cases j
  · exact group00 ⟨k,hk⟩
  · exact group01 ⟨k,hk⟩
  · exact group02 ⟨k,hk⟩
  · exact group03 ⟨k,hk⟩
  · exact group04 ⟨k,hk⟩
  · exact group10 ⟨k,hk⟩
  · exact group11 ⟨k,hk⟩
  · exact group12 ⟨k,hk⟩
  · exact group13 ⟨k,hk⟩
  · exact group14 ⟨k,hk⟩

end FifthResidue
end CyclotomicForms.Section10
