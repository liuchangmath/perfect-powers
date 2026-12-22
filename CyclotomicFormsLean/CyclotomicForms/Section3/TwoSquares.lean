import CyclotomicForms.Section3.Quad29_1
import CyclotomicForms.Section3.Quad29_29
import CyclotomicForms.Section3.Quad31_1
import CyclotomicForms.Section3.Quad31_31
import CyclotomicForms.Section3.SquareBounds

/-! No squares at indices 29 and 31. -/
namespace CyclotomicForms.Section3
open QuadraticSieve
variable {p ε : ℕ} {x y z : ℤ}

private theorem reject_both (h : IsSolution p x y z ε 2) (hp : p = 29 ∨ p = 31)
    (hy : 0 < y) (hw : y < |x|) (hx : |x| < 1932) : False := by
  rw [← Int.natCast_natAbs] at hw hx
  have hxy : y.toNat < x.natAbs := by omega
  have hX : x = (x.natAbs : ℤ) ∨ x = -(x.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 x with hn | hn
    · exact Or.inl (abs_of_nonneg hn).symm
    · right; rw [abs_of_nonpos hn, neg_neg]
  have hb : x.natAbs < 1932 := by omega
  have he : (x^p + (y.toNat:ℤ)^p)*((x+(y.toNat:ℤ))*((p^ε:ℕ):ℤ)) =
      ((x+y)*(p:ℤ)^ε*z)^2 := by
    rw [Int.toNat_of_nonneg hy.le, ← add_mul_F h.hodd, h.heq]
    push_cast
    ring
  rcases hp with rfl|rfl <;> rcases h.hε with e|e
  · rw [e, pow_zero] at he
    exact impossible validList29_1 he hX (by omega) hxy hb (rows29_1 hb)
  · rw [e, pow_one] at he
    exact impossible validList29_29 he hX (by omega) hxy hb (rows29_29 hb)
  · rw [e, pow_zero] at he
    exact impossible validList31_1 he hX (by omega) hxy hb (rows31_1 hb)
  · rw [e, pow_one] at he
    exact impossible validList31_31 he hX (by omega) hxy hb (rows31_31 hb)

theorem trivial_square_29_31 (hs : IsSolution p x y z ε 2) (hp : p = 29 ∨ p = 31) :
    IsTrivialSolution x y z ε 2 := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨X,Y,h,_,he,_,hy,hX,_⟩ := hs.normalization hn
  have hcap : squareCap p ≤ 1932 := by rcases hp with rfl|rfl <;> decide
  have hb : X < 1932 := by
    rw [he]
    exact (square_bounds hs (by omega) hn).2.trans_le hcap
  have ha : |X| = X := abs_of_pos (by omega)
  rcases lt_or_gt_of_ne h.y_ne_zero with hneg|hpos
  · exact reject_both h.neg_neg hp (by omega) (by rw [abs_neg,ha]; exact (neg_le_abs Y).trans_lt hy)
      (by rwa [abs_neg,ha])
  exact reject_both h hp hpos (by rw [ha]; exact (le_abs_self _).trans_lt hy) (by rwa [ha])

end CyclotomicForms.Section3
