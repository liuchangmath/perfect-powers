import CyclotomicForms.Section11.SevenNorm

/-!
# §11. Bounds for the two integral coordinates

In the axis rows, the ratio of the two coordinates of the seventh power
is at most 1/3 in absolute value. A polynomial inequality on the cone
0 < a ≤ 16 |b| then yields a sharper bound for |b|.
-/

namespace CyclotomicForms.Section11.SevenNorm

variable {x y z a b C : ℤ} {ε : ℕ}

open Real in
theorem height_limit (hx : 0 < x) (h : Real.log x < 64.58) :
    x < 112 * 10^26 := by
  have hl : log (112 * 10^26) > 64.58 := by
    have hh := log_le_sub_one_of_pos
      (by positivity : (0:ℝ) < (2^54 * 5^57) / (112 * 10^26)^2)
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow] at hh
    norm_num at hh
    norm_num
    linarith only [hh, log_two_gt_d9, log_five_gt_d9]
  exact_mod_cast (log_lt_log_iff (by exact_mod_cast hx) (by positivity)).mp (h.trans hl)

private theorem M₀_abs (a b : ℤ) : M₀ a |b| = M₀ a b := by
  unfold M₀
  rw [← abs_pow,← abs_pow,← abs_pow, abs_of_nonneg (show 0 ≤ b^2 by positivity),
    abs_of_nonneg (show 0 ≤ b^4 by positivity), abs_of_nonneg (show 0 ≤ b^6 by positivity)]

private theorem M₁_abs (a b : ℤ) : M₁ a |b| = |M₁ a b| := by
  unfold M₁
  rw [abs_mul,← abs_pow,← abs_pow,← abs_pow, abs_of_nonneg (show 0 ≤ b^2 by positivity),
    abs_of_nonneg (show 0 ≤ b^4 by positivity), abs_of_nonneg (show 0 ≤ b^6 by positivity),
    abs_of_nonneg (show 0 ≤ 7*a^6 + 175*a^4*b^2 + 525*a^2*b^4 + 125*b^6 by positivity)]

private theorem lower_a (ha : 0 < a) (b : ℤ) : a^7 ≤ M₀ a b := by
  unfold M₀
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (by positivity)) (by positivity)) (by positivity)

private theorem lower_b (a b : ℤ) : 125*|b|^7 ≤ |M₁ a b| := by
  rw [← M₁_abs]
  unfold M₁
  rw [show 125*|b|^7 = |b| *(125*|b|^6) by ring]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (abs_nonneg _)

private theorem cone (ha : 0 < a) (hb : a ≤ 16*b) : M₀ a b < 3*M₁ a b := by
  let c := 16*b - a
  have hc : 0 ≤ c := sub_nonneg.mpr hb
  have h₁ : 0 ≤ 222938401*a^2 - 24555405*a*c + 2000000*c^2 := by
    nlinarith only [sq_nonneg (10*a-c),sq_nonneg a,sq_nonneg c]
  have h₂ : 0 ≤ 21835525*a^2 - 1764875*a*c + 100000*c^2 := by
    nlinarith only [sq_nonneg (10*a-c),sq_nonneg a,sq_nonneg c]
  have h₃ : 0 ≤ 227075*a^2 - 11375*a*c + 375*c^2 := by
    nlinarith only [sq_nonneg (20*a-c),sq_nonneg a,sq_nonneg c]
  have hp : 0 < 16^7 * (3*M₁ a b - M₀ a b) := by
    rw [show 16^7 * (3*M₁ a b - M₀ a b) =
      4997575*a^7 +
      a^4*c*(222938401*a^2 - 24555405*a*c + 2000000*c^2) +
      a^2*c^3*(21835525*a^2 - 1764875*a*c + 100000*c^2) +
      c^5*(227075*a^2 - 11375*a*c + 375*c^2) by unfold M₀ M₁ c; ring]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (by positivity) (mul_nonneg (by positivity) h₁)) (mul_nonneg (by positivity) h₂))
      (mul_nonneg (by positivity) h₃)
  exact sub_pos.mp (pos_of_mul_pos_right hp (by positivity))

private theorem axis_lower_b (ha : 0 < a) (h : 3*|M₁ a b| ≤ M₀ a b) :
    (7*16^6)*|b|^7 ≤ |M₁ a b| := by
  have hb : 16*|b| ≤ a := by
    by_contra! he
    have hg := cone ha he.le
    rw [M₀_abs,M₁_abs] at hg
    exact hg.not_ge h
  rw [← M₁_abs,show (7*16^6)*|b|^7 = |b| *(7*(16*|b|)^6) by ring]
  unfold M₁
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg b)
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 6)
    (by decide : (0:ℤ) ≤ 7))
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (by positivity)) (by positivity)) (by positivity)

private theorem simple_bounds (hy : |y| < x) :
    0 < x ∧ y^2 ≤ x^2 ∧ |x*y| ≤ x^2 ∧ (x-y)^2 ≤ 4*x^2 ∧ (x+y)^2 ≤ 4*x^2 := by
  have hx := (abs_nonneg y).trans_lt hy
  have hy' := pow_le_pow_left₀ (abs_nonneg y) hy.le 2
  rw [sq_abs] at hy'
  have hp : |x*y| ≤ x^2 := by
    rw [abs_mul,abs_of_pos hx,sq]
    exact mul_le_mul_of_nonneg_left hy.le hx.le
  exact ⟨hx,hy',hp,by linarith [(abs_le.mp hp).1],by linarith [(abs_le.mp hp).2]⟩

private theorem scaled {d t p : ℤ} (hc : 0 < C) (hc' : C ≤ p) (hd : 0 ≤ d)
    (hx : x^2 ≤ (112 * 10^26)^2) (ht : t ≤ d*x^2) :
    64*C*t ≤ 64*p*(d*(112 * 10^26)^2) := by
  exact (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hx hd))
    (by positivity)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc' (by decide : (0:ℤ) ≤ 64)) (by positivity))

private theorem wide_box (ha : 0 < a)
    (h0 : M₀ a b ≤ 64*625*(10*(112 * 10^26)^2))
    (h1 : |M₁ a b| ≤ 64*625*(4*(112 * 10^26)^2)) :
    a ≤ 1200000000 ∧ |b| ≤ 540000000 := by
  constructor
  · exact (lt_of_pow_lt_pow_left₀ 7 (by decide : (0:ℤ) ≤ 1200000000)
      (((lower_a ha b).trans h0).trans_lt (by decide))).le
  · apply le_of_lt
    apply lt_of_pow_lt_pow_left₀ 7 (by decide : (0:ℤ) ≤ 540000000)
    have hl := (lower_b a b).trans h1
    omega

theorem axis_bounds (hs : IsSolution 5 x y z ε 7) (hy : |y| < x)
    (hH : Real.log x < 64.58) (ha : 0 < a) (hc : C = 1 ∨ C = 125)
    (he : M₀ a b = 64*C*(2*x^2-x*y+2*y^2) ∧ M₁ a b = 64*C*x*y) :
    b ≠ 0 ∧ a ≤ 470000000 ∧ |b| ≤ 27000000 := by
  obtain ⟨hx,hy',hp,_,_⟩ := simple_bounds hy
  have hh := pow_le_pow_left₀ hx.le (height_limit hx hH).le 2
  have hc₁ : 0 < C := by omega
  have hc₂ : C ≤ 125 := by omega
  have hu : |M₁ a b| = 64*C*|x*y| := by
    rw [he.2, mul_assoc (64*C), abs_mul, abs_of_pos (by positivity : 0 < 64*C)]
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    have hh : 64*C*x*y ≠ 0 := mul_ne_zero (by positivity) hs.y_ne_zero
    exact hh (he.2.symm.trans (by simp [M₁]))
  · have h₀ := lower_a ha b
    rw [he.1] at h₀
    have hu₀ := scaled hc₁ hc₂ (by decide : (0:ℤ) ≤ 5) hh
      (show 2*x^2-x*y+2*y^2 ≤ 5*x^2 by linarith [(abs_le.mp hp).1])
    exact (lt_of_pow_lt_pow_left₀ 7 (by decide : (0:ℤ) ≤ 470000000)
      ((h₀.trans hu₀).trans_lt (by decide))).le
  · have h₁ : 3*|M₁ a b| ≤ M₀ a b := by
      rw [hu,he.1,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total 0 (x*y) with he | he
      · rw [abs_of_nonneg he]
        nlinarith [sq_nonneg (x-y)]
      · rw [abs_of_nonpos he]
        nlinarith [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]
    have h₂ := axis_lower_b ha h₁
    rw [hu] at h₂
    have h₃ := h₂.trans (scaled hc₁ hc₂ (by decide : (0:ℤ) ≤ 1) hh (by simpa only [one_mul] using hp))
    apply le_of_lt
    apply lt_of_pow_lt_pow_left₀ 7 (by decide : (0:ℤ) ≤ 27000000)
    omega

theorem plus_bounds (_hs : IsSolution 5 x y z ε 7) (hy : |y| < x)
    (hH : Real.log x < 64.58) (ha : 0 < a) (hc : C = 1 ∨ C = 125 ∨ C = 625)
    (he : M₀ a b = 64*C*(3*x^2-4*x*y+3*y^2) ∧ M₁ a b = -64*C*(x-y)^2) :
    b ≠ 0 ∧ a ≤ 1200000000 ∧ |b| ≤ 540000000 := by
  obtain ⟨hx,hy',hp,hd,_⟩ := simple_bounds hy
  have hh := pow_le_pow_left₀ hx.le (height_limit hx hH).le 2
  have hc₁ : 0 < C := by omega
  have hc₂ : C ≤ 625 := by omega
  refine ⟨?_,wide_box ha ?_ ?_⟩
  · rintro rfl
    have ht : x-y ≠ 0 := sub_ne_zero.mpr ((le_abs_self y).trans_lt hy).ne'
    have hu : -64*C*(x-y)^2 ≠ 0 := by positivity
    exact hu (he.2.symm.trans (by simp [M₁]))
  · rw [he.1]
    apply scaled hc₁ hc₂ (by decide) hh
    linarith [(abs_le.mp hp).1]
  · rw [he.2,neg_mul,neg_mul,abs_neg,abs_of_nonneg (by positivity)]
    exact scaled hc₁ hc₂ (by decide) hh hd

theorem minus_bounds (hs : IsSolution 5 x y z ε 7) (hy : |y| < x)
    (hH : Real.log x < 64.58) (ha : 0 < a) (hc : C = 1 ∨ C = 125 ∨ C = 625)
    (he : M₀ a b = 64*C*(x^2+y^2) ∧ 5*M₁ a b = 64*C*(x+y)^2) :
    b ≠ 0 ∧ a ≤ 1200000000 ∧ |b| ≤ 540000000 := by
  obtain ⟨hx,hy',_,_,hd⟩ := simple_bounds hy
  have hh := pow_le_pow_left₀ hx.le (height_limit hx hH).le 2
  have hc₁ : 0 < C := by omega
  have hc₂ : C ≤ 625 := by omega
  refine ⟨?_,wide_box ha ?_ ?_⟩
  · rintro rfl
    have hu : 64*C*(x+y)^2 ≠ 0 := mul_ne_zero (by positivity) (pow_ne_zero _ hs.add_ne_zero)
    exact hu (he.2.symm.trans (by simp [M₁]))
  · rw [he.1]
    apply scaled hc₁ hc₂ (by decide) hh
    linarith [sq_nonneg x]
  · have hu := he.2.le.trans (scaled hc₁ hc₂ (by decide : (0:ℤ) ≤ 4) hh hd)
    have hl : 0 ≤ 5*M₁ a b := he.2.symm ▸ (by positivity : 0 ≤ 64*C*(x+y)^2)
    rw [abs_of_nonneg (show 0 ≤ M₁ a b by omega)]
    omega

end CyclotomicForms.Section11.SevenNorm
