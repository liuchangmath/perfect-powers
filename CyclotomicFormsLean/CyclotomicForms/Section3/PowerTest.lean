import CyclotomicForms.Section1.Size

/-! A certificate places the exact integer between two consecutive q-th
powers. Every candidate in the rectangle is evaluated, in both signs of y. -/
namespace CyclotomicForms.Section3

def gapTest (p q : ℕ) (x y : ℤ) (r : ℕ) : Bool :=
  if Int.gcd x y ≠ 1 then true else
    let m := (x + y) * (if (p : ℤ) ∣ x+y then (p : ℤ) else 1)
    let v := x^p + y^p
    decide (m * (r : ℤ)^q < v ∧ v < m * ((r : ℤ)+1)^q)

def rectangleTest (p q B : ℕ) (cert : List (List ℕ)) : Bool :=
  (List.range (B-2)).all fun i =>
    let x := i+2
    (List.range (2*x-1)).all fun j =>
      gapTest p q x ((j : ℤ) - x + 1) ((cert.getD i []).getD j 0)

variable {p q B ε : ℕ} {x y z : ℤ}

theorem no_gap (hs : IsSolution p x y z ε q) (hp : 5 ≤ p) (hy : |y| < x)
    (r : ℕ) : gapTest p q x y r ≠ true := by
  have hxy : 0 < x+y := by linarith [neg_le_abs y]
  have hm : 0 < (x+y) * (p:ℤ)^ε := by have := hs.hp.pos; positivity
  have hv : F p x y = (p:ℤ)^ε * |z|^q := by
    have hf : 0 < F p x y := by
      have := hs.index_lt_F hp (hy.trans_le (le_abs_self _)).ne'
      omega
    rw [← abs_of_pos hf, hs.heq, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg (Int.natCast_nonneg p)]
  have he : (if (p:ℤ) ∣ x+y then (p:ℤ) else 1) = (p:ℤ)^ε := by
    split
    · next h => rw [hs.epsilon_eq_one_iff.mpr h, pow_one]
    · next h => rw [hs.hε.resolve_right (mt hs.epsilon_eq_one_iff.mp h), pow_zero]
  intro h
  simp only [gapTest, hs.hcop, ne_eq, not_true_eq_false, ↓reduceIte, he,
    decide_eq_true_eq, ← add_mul_F hs.hodd, hv, ← mul_assoc] at h
  rcases le_or_gt |z| (r : ℤ) with hle | hlt
  · exact (not_lt.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg z) hle q) hm.le)) h.1
  · exact (not_lt.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ (r : ℤ) + 1) (by omega : (r : ℤ) + 1 ≤ |z|) q) hm.le)) h.2

theorem no_rectangle (hs : IsSolution p x y z ε q) (hp : 5 ≤ p)
    (hx : 2 ≤ x) (hb : x < (B:ℤ)) (hy : |y| < x)
    (cert : List (List ℕ)) (hc : rectangleTest p q B cert = true) : False := by
  have hyl := abs_lt.mp hy
  let i := (x-2).toNat
  let j := (y+x-1).toNat
  have hi : i < B-2 := by unfold i; omega
  have hj : j < 2 * (i+2) - 1 := by unfold i j; omega
  have hx' : (↑(i+2 : ℕ) : ℤ) = x := by unfold i; omega
  have hy' : (j:ℤ) - x + 1 = y := by unfold j; omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  simp only [hx', hy'] at h
  exact no_gap hs hp hy _ h

end CyclotomicForms.Section3
