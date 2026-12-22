import CyclotomicForms.Section6.NinthTypes
import CyclotomicForms.Section11.SevenNormBounds

/-!
# Ninth-power coefficient bounds

The archimedean estimate on x bounds both homogeneous coordinates.
Each polynomial has nonnegative terms after taking the absolute value of b.
-/
namespace CyclotomicForms.Section6.NinthNorm

variable {x y z a b C : ℤ} {ε : ℕ}

private theorem lower_a (ha : 0 < a) (b : ℤ) : a^9 ≤ M₀ a b := by
  unfold M₀
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_add_of_nonneg_right (by positivity)

private theorem lower_b (a b : ℤ) : 625*|b|^9 ≤ |M₁ a b| := by
  unfold M₁
  rw [abs_mul, abs_of_nonneg (by positivity :
    0 ≤ 9*a^8 + 420*a^6*b^2 + 3150*a^4*b^4 + 4500*a^2*b^6 + 625*b^8)]
  have hb : |b|^8 = b^8 := by rw [← abs_pow,abs_of_nonneg (by positivity)]
  rw [show 625*|b|^9 = |b| * (625*|b|^8) by ring, hb]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (abs_nonneg _)

private def limit : ℤ := 256 * 12500 * (112 * 10^26)^2

private theorem box (ha : 0 < a) (h0 : M₀ a b ≤ limit) (h1 : |M₁ a b| ≤ limit) :
    a ≤ 10000000 ∧ |b| ≤ 5000000 := by
  constructor
  · exact (lt_of_pow_lt_pow_left₀ 9 (by decide : (0:ℤ) ≤ 10000000)
      (((lower_a ha b).trans h0).trans_lt (by decide))).le
  · apply le_of_lt
    apply lt_of_pow_lt_pow_left₀ 9 (by decide : (0:ℤ) ≤ 5000000)
    have hl := (lower_b a b).trans h1
    unfold limit at hl
    omega

private theorem sizes (hy : |y| < x) (hH : Real.log x < 64.58) :
    0 < x ∧ x^2 ≤ (112 * 10^26)^2 ∧ y^2 ≤ x^2 ∧ |x*y| ≤ x^2 ∧
    (x-y)^2 ≤ 4*x^2 ∧ (x+y)^2 ≤ 4*x^2 := by
  have hx := (abs_nonneg y).trans_lt hy
  have hh := pow_le_pow_left₀ hx.le (Section11.SevenNorm.height_limit hx hH).le 2
  have hy' := pow_le_pow_left₀ (abs_nonneg y) hy.le 2
  rw [sq_abs] at hy'
  have hp : |x*y| ≤ x^2 := by
    rw [abs_mul,abs_of_pos hx,sq]
    exact mul_le_mul_of_nonneg_left hy.le hx.le
  exact ⟨hx,hh,hy',hp,by linarith [(abs_le.mp hp).1],by linarith [(abs_le.mp hp).2]⟩

private theorem scaled {d t : ℤ} (hc : 0 < C) (hc' : C*d ≤ 12500)
    (hx : x^2 ≤ (112 * 10^26)^2) (ht : t ≤ d*x^2) : 256*C*t ≤ limit := by
  calc
    _ ≤ 256*C*(d*x^2) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = 256*(C*d)*x^2 := by ring
    _ ≤ 256*12500*x^2 := by gcongr
    _ ≤ limit := mul_le_mul_of_nonneg_left hx (by decide)

theorem axis_bounds (hs : IsSolution 5 x y z ε 9) (hy : |y| < x)
    (hH : Real.log x < 64.58) (ha : 0 < a) (hc : C = 1 ∨ C = 625)
    (he : M₀ a b = 256*C*(2*x^2-x*y+2*y^2) ∧ M₁ a b = 256*C*x*y) :
    b ≠ 0 ∧ a ≤ 10000000 ∧ |b| ≤ 5000000 := by
  obtain ⟨hx,hh,hy',hp,_,_⟩ := sizes hy hH
  have hc' : 0 < C := by omega
  refine ⟨?_,box ha ?_ ?_⟩
  · rintro rfl
    have h : 256*C*x*y ≠ 0 := mul_ne_zero (by positivity) hs.y_ne_zero
    exact h (he.2.symm.trans (by simp [M₁]))
  · rw [he.1]
    apply scaled (d := 5) hc' (by omega) hh
    linarith only [hy',(abs_le.mp hp).1]
  · rw [he.2, mul_assoc (256*C), abs_mul, abs_of_pos (by positivity : 0 < 256*C)]
    exact scaled (d := 1) hc' (by omega) hh (by simpa using hp)

theorem plus_bounds (_hs : IsSolution 5 x y z ε 9) (hy : |y| < x)
    (hH : Real.log x < 64.58) (ha : 0 < a) (hc : C = 1 ∨ C = 625)
    (he : M₀ a b = 256*C*(3*x^2-4*x*y+3*y^2) ∧ M₁ a b = -256*C*(x-y)^2) :
    b ≠ 0 ∧ a ≤ 10000000 ∧ |b| ≤ 5000000 := by
  obtain ⟨_,hh,hy',hp,hd,_⟩ := sizes hy hH
  have hc' : 0 < C := by omega
  refine ⟨?_,box ha ?_ ?_⟩
  · rintro rfl
    have ht : x-y ≠ 0 := sub_ne_zero.mpr ((le_abs_self y).trans_lt hy).ne'
    have h : -256*C*(x-y)^2 ≠ 0 := by positivity
    exact h (he.2.symm.trans (by simp [M₁]))
  · rw [he.1]
    apply scaled (d := 10) hc' (by omega) hh
    linarith only [hy',(abs_le.mp hp).1]
  · rw [he.2,neg_mul,neg_mul,abs_neg,abs_of_nonneg (by positivity)]
    exact scaled (d := 4) hc' (by omega) hh hd

theorem minus_bounds (hs : IsSolution 5 x y z ε 9) (hy : |y| < x)
    (hH : Real.log x < 64.58) (ha : 0 < a) (hc : C = 1 ∨ C = 3125)
    (he : M₀ a b = 256*C*(x^2+y^2) ∧ 5*M₁ a b = 256*C*(x+y)^2) :
    b ≠ 0 ∧ a ≤ 10000000 ∧ |b| ≤ 5000000 := by
  obtain ⟨_,hh,hy',_,_,hd⟩ := sizes hy hH
  have hc' : 0 < C := by omega
  refine ⟨?_,box ha ?_ ?_⟩
  · rintro rfl
    have h : 256*C*(x+y)^2 ≠ 0 := mul_ne_zero (by positivity) (pow_ne_zero _ hs.add_ne_zero)
    exact h (he.2.symm.trans (by simp [M₁]))
  · rw [he.1]
    apply scaled (d := 2) hc' (by omega) hh
    linarith only [hy']
  · have hu := he.2.le.trans (scaled (d := 4) hc' (by omega) hh hd)
    have hl : 0 ≤ 5*M₁ a b := he.2.symm ▸ (by positivity : 0 ≤ 256*C*(x+y)^2)
    rw [abs_of_nonneg (show 0 ≤ M₁ a b by omega)]
    omega

end CyclotomicForms.Section6.NinthNorm

