import CyclotomicForms.Section3.Independent23
import CyclotomicForms.Section3.Sharp23

/-! An alternative to proving that all twelve primes select a common
slope. Each local divisibility can be established separately. -/
namespace CyclotomicForms.Section3

def IndependentSlopes23 : Prop :=
  ∀ {x y z : ℤ} {ε : ℕ}, IsSolution 23 x y z ε 2 → |y| < x → x < 2^28 →
    ∀ ℓ ∈ split23, (ℓ : ℤ) ∣ x*y*(x^2-y^2)

theorem square23_iff_independent :
    (∀ {x y z : ℤ} {ε : ℕ}, IsSolution 23 x y z ε 2 → IsTrivialSolution x y z ε 2) ↔
      IndependentSlopes23 := by
  constructor
  · intro h x y z ε hs hy
    exact ((hy.trans_le (le_abs_self _)).ne (h hs).abs_eq.symm).elim
  · intro h x y z ε hs
    apply hs.trivial_of_abs_eq
    by_contra hn
    obtain ⟨X,Y,hXY,_,_,_,hy,_⟩ := hs.normalization hn
    have hx := square_23_small hXY hy
    obtain ⟨ℓ,hl,hf⟩ := slope_failure_23 hy hXY.y_ne_zero hx
    exact hf (h hXY hy hx ℓ hl)

end CyclotomicForms.Section3
