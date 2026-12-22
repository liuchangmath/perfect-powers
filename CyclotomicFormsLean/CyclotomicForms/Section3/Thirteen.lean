import CyclotomicForms.Section3.Mask1
import CyclotomicForms.Section3.Mask13
import CyclotomicForms.Section3.PrimeRange

/-! §3.1. The complete cubic branch for p = 13. -/
namespace CyclotomicForms.Section3
open CubicSieve

variable {p q ε : ℕ} {x y z : ℤ}

private theorem reject_thirteen (h : IsSolution 13 x y z ε 3)
    (hy : 0 < y) (hw : y < |x|) (hx : |x| < 5300) : False := by
  rw [← Int.natCast_natAbs] at hw hx
  have hxy : y.toNat < x.natAbs := by omega
  have hX : x = (x.natAbs : ℤ) ∨ x = -(x.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 x with hn | hn
    · exact Or.inl (abs_of_nonneg hn).symm
    · right; rw [abs_of_nonpos hn, neg_neg]
  have hb : x.natAbs < 5300 := by omega
  have he : (x^13 + (y.toNat:ℤ)^13)*((x+(y.toNat:ℤ))*((13^ε:ℕ):ℤ))^2 =
      ((x+y)*(13:ℤ)^ε*z)^3 := by
    rw [Int.toNat_of_nonneg hy.le, ← add_mul_F h.hodd, h.heq]
    push_cast
    ring
  rcases h.hε with e|e
  · rw [e, pow_zero] at he
    exact impossible validList1 he hX (by omega) hxy hb (rows1 hb)
  · rw [e, pow_one] at he
    exact impossible validList13 he hX (by omega) hxy hb (rows13 hb)

theorem trivial_cubic_13 (hs : IsSolution 13 x y z ε 3) : IsTrivialSolution x y z ε 3 := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨X,Y,h,_,he,_,hy,hX,_⟩ := hs.normalization hn
  have hb : X < 5300 := by
    rw [he]
    exact (odd_bounds hs (by decide) (by decide) hn).2
  have ha : |X| = X := abs_of_pos (by omega)
  rcases lt_or_gt_of_ne h.y_ne_zero with hneg|hpos
  · exact reject_thirteen h.neg_neg (by omega) (by rw [abs_neg,ha]; exact (neg_le_abs Y).trans_lt hy)
      (by rwa [abs_neg,ha])
  exact reject_thirteen h hpos (by rw [ha]; exact (le_abs_self _).trans_lt hy) (by rwa [ha])

theorem trivial_odd_ge13 (hs : IsSolution p x y z ε q) (hp : 13 ≤ p)
    (hq : q.Prime) (ho : Odd q) : IsTrivialSolution x y z ε q := by
  by_cases h5 : 5 ≤ q
  · exact trivial_prime_ge5 hs (by omega) hq h5
  have h3 : q = 3 := by have := hq.two_le; have := Nat.odd_iff.mp ho; omega
  subst q
  by_cases h17 : 17 ≤ p
  · exact trivial_ge17 hs h17 (by decide)
  have hp13 := (small_index hs.hp (by omega) (by omega)).resolve_left (by omega)
  subst p
  exact trivial_cubic_13 hs

end CyclotomicForms.Section3
