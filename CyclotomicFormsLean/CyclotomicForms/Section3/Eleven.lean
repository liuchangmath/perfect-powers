import CyclotomicForms.Section3.ElevenRows1
import CyclotomicForms.Section3.ElevenRows11
import CyclotomicForms.Section3.ElevenSound
import CyclotomicForms.Section3.Complete

/-! §3.1. The complete cubic branch for p = 11. -/
namespace CyclotomicForms.Section3
open Cube11

variable {p q ε : ℕ} {x y z : ℤ}

private theorem reject_eleven (h : IsSolution 11 x y z ε 3)
    (hy : 0 < y) (hw : y < |x|) (hx : |x| < 162000) : False := by
  rw [← Int.natCast_natAbs] at hw hx
  have hxy : y.toNat < x.natAbs := by omega
  have hX : x = (x.natAbs : ℤ) ∨ x = -(x.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 x with hn | hn
    · exact Or.inl (abs_of_nonneg hn).symm
    · right; rw [abs_of_nonpos hn, neg_neg]
  have hb : x.natAbs < 162000 := by omega
  have he : (x^11 + (y.toNat:ℤ)^11)*((x+(y.toNat:ℤ))*((11^ε:ℕ):ℤ))^2 =
      ((x+y)*(11:ℤ)^ε*z)^3 := by
    rw [Int.toNat_of_nonneg hy.le, ← add_mul_F h.hodd, h.heq]
    push_cast
    ring
  rcases h.hε with e|e
  · rw [e, pow_zero] at he
    exact impossible validList1 he hX (by omega) hxy hb (full1 _ (by omega) hb)
  · rw [e, pow_one] at he
    exact impossible validList11 he hX (by omega) hxy hb (full11 _ (by omega) hb)

theorem trivial_cubic_11 (hs : IsSolution 11 x y z ε 3) : IsTrivialSolution x y z ε 3 := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨X,Y,h,_,he,_,hy,hX,_⟩ := hs.normalization hn
  have hb : X < 162000 := by
    rw [he]
    exact (odd_bounds hs (by decide) (by decide) hn).2
  have ha : |X| = X := abs_of_pos (by omega)
  rcases lt_or_gt_of_ne h.y_ne_zero with hneg|hpos
  · exact reject_eleven h.neg_neg (by omega) (by rw [abs_neg,ha]; exact (neg_le_abs Y).trans_lt hy)
      (by rwa [abs_neg,ha])
  exact reject_eleven h hpos (by rw [ha]; exact (le_abs_self _).trans_lt hy) (by rwa [ha])


/-- Uniform unbounded result for every index at least eleven and n ≥ 3. -/
theorem trivial_ge11_three (hs : IsSolution p x y z ε q) (hp : 11 ≤ p)
    (hq : 3 ≤ q) : IsTrivialSolution x y z ε q := by
  by_cases h4 : 4 ≤ q
  · exact trivial_ge11 hs hp h4
  by_cases h13 : 13 ≤ p
  · exact trivial_ge13 hs h13 hq
  have hp11 := (small_index hs.hp hp (by omega)).resolve_right (by omega)
  have hq3 : q = 3 := by omega
  subst p q
  exact trivial_cubic_11 hs

end CyclotomicForms.Section3
