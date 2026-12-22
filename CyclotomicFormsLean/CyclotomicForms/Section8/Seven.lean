import CyclotomicForms.Section8.Rows5_1
import CyclotomicForms.Section8.Rows5_7
import CyclotomicForms.Section8.Rows7_1
import CyclotomicForms.Section8.Rows7_7
import CyclotomicForms.Section8.SevenExtra

/-! The seventh form at exponents 5 and 7, using the rational comparison
and a direct check of the two signed rectangles. -/
namespace CyclotomicForms.Section8
open SevenMask
variable {q ε : ℕ} {x y z : ℤ}

private theorem reject_seven_5 (h : IsSolution 7 x y z ε 5)
    (hy : 0 < y) (hw : y < |x|) (hx : |x| < 330000) : False := by
  rw [← Int.natCast_natAbs] at hw hx
  have hxy : y.toNat < x.natAbs := by omega
  have hX : x = (x.natAbs : ℤ) ∨ x = -(x.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 x with hn | hn
    · exact Or.inl (abs_of_nonneg hn).symm
    · right; rw [abs_of_nonpos hn, neg_neg]
  have hb : x.natAbs < 330000 := by omega
  have he : (x^7 + (y.toNat:ℤ)^7)*((x+(y.toNat:ℤ))*((7^ε:ℕ):ℤ))^4 =
      ((x+y)*(7:ℤ)^ε*z)^5 := by
    rw [Int.toNat_of_nonneg hy.le, ← add_mul_F h.hodd, h.heq]
    push_cast
    ring
  rcases h.hε with e|e
  · rw [e, pow_zero] at he
    exact impossible (q := 5) validList5_1 he hX (by omega) hxy hb (full5_1 _ (by omega) hb)
  · rw [e, pow_one] at he
    exact impossible (q := 5) validList5_7 he hX (by omega) hxy hb (full5_7 _ (by omega) hb)

theorem trivial_seven_5 (hs : IsSolution 7 x y z ε 5) : IsTrivialSolution x y z ε 5 := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨X,Y,h,_,he,_,hy,hX,_⟩ := hs.normalization hn
  have hb : X < 330000 := by
    rw [he]
    exact (seven_rational_box (by decide) hs hn).2
  have ha : |X| = X := abs_of_pos (by omega)
  rcases lt_or_gt_of_ne h.y_ne_zero with hneg|hpos
  · exact reject_seven_5 h.neg_neg (by omega) (by rw [abs_neg,ha]; exact (neg_le_abs Y).trans_lt hy)
      (by rwa [abs_neg,ha])
  exact reject_seven_5 h hpos (by rw [ha]; exact (le_abs_self _).trans_lt hy) (by rwa [ha])


private theorem reject_seven_7 (h : IsSolution 7 x y z ε 7)
    (hy : 0 < y) (hw : y < |x|) (hx : |x| < 330000) : False := by
  rw [← Int.natCast_natAbs] at hw hx
  have hxy : y.toNat < x.natAbs := by omega
  have hX : x = (x.natAbs : ℤ) ∨ x = -(x.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 x with hn | hn
    · exact Or.inl (abs_of_nonneg hn).symm
    · right; rw [abs_of_nonpos hn, neg_neg]
  have hb : x.natAbs < 330000 := by omega
  have he : (x^7 + (y.toNat:ℤ)^7)*((x+(y.toNat:ℤ))*((7^ε:ℕ):ℤ))^6 =
      ((x+y)*(7:ℤ)^ε*z)^7 := by
    rw [Int.toNat_of_nonneg hy.le, ← add_mul_F h.hodd, h.heq]
    push_cast
    ring
  have hg : x.natAbs.gcd y.toNat = 1 := by
    have ht : y.natAbs = y.toNat := by omega
    rw [← ht]
    exact h.hcop
  rcases h.hε with e|e
  · rw [e, pow_zero] at he
    exact primitive_impossible (q := 7) validList7_1 he hX (by omega) hxy hb hg (full7_1 _ (by omega) hb)
  · rw [e, pow_one] at he
    exact primitive_impossible (q := 7) validList7_7 he hX (by omega) hxy hb hg (full7_7 _ (by omega) hb)

theorem trivial_seven_7 (hs : IsSolution 7 x y z ε 7) : IsTrivialSolution x y z ε 7 := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨X,Y,h,_,he,_,hy,hX,_⟩ := hs.normalization hn
  have hb : X < 330000 := by
    rw [he]
    exact (seven_rational_box (by decide) hs hn).2
  have ha : |X| = X := abs_of_pos (by omega)
  rcases lt_or_gt_of_ne h.y_ne_zero with hneg|hpos
  · exact reject_seven_7 h.neg_neg (by omega) (by rw [abs_neg,ha]; exact (neg_le_abs Y).trans_lt hy)
      (by rwa [abs_neg,ha])
  exact reject_seven_7 h hpos (by rw [ha]; exact (le_abs_self _).trans_lt hy) (by rwa [ha])



theorem seven_odd_prime (hs : IsSolution 7 x y z ε q) (hp : q.Prime) (hq : 5 ≤ q) :
    IsTrivialSolution x y z ε q := by
  by_cases h11 : 11 ≤ q
  · exact seven_all_ge_eleven hs h11
  have h : q = 5 ∨ q = 7 := by
    interval_cases q <;> first | exact absurd hp (by decide) | decide
  rcases h with rfl|rfl
  · exact trivial_seven_5 hs
  · exact trivial_seven_7 hs

theorem seven_proved (hs : IsSolution 7 x y z ε q) (hq : q = 5 ∨ q = 7 ∨ 10 ≤ q) :
    IsTrivialSolution x y z ε q := by
  rcases hq with rfl|rfl|h10
  · exact trivial_seven_5 hs
  · exact trivial_seven_7 hs
  by_cases h : 11 ≤ q
  · exact seven_all_ge_eleven hs h
  have he : q = 10 := by omega
  subst q
  exact hs.trivial_of_abs_eq (trivial_seven_5 (hs.reduceExponent (by decide) (by decide : 5 ∣ 10))).abs_eq

end CyclotomicForms.Section8
