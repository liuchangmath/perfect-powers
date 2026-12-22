import CyclotomicForms.Section10.Norm

/-!
# Numerator of the real quadratic norm

The positive conjugate factors of F₅ determine the sign of both conjugates of δ.
Their product then determines the numerator of the norm exactly.
-/

namespace CyclotomicForms.Section10

variable {x y z a b : ℤ} {ε : ℕ}

theorem AB_product (x y : ℤ) : A x y * B x y = (F 5 x y : ℝ) := by
  rw [F_five]
  unfold A B phi
  push_cast
  linear_combination -((x : ℝ)^2 * y^2 / 4) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private theorem quadratic_pos {t u v : ℝ} (hu : u ≠ 0) (hl : -2 < t) (hr : t < 2) :
    0 < u^2 + t * u * v + v^2 := by
  have ht := mul_pos (mul_pos (sub_pos.mpr hr) (show 0 < 2 + t by linarith)) (sq_pos_of_ne_zero hu)
  linarith only [ht, sq_nonneg (2 * v + t * u)]

theorem AB_pos (hx : x ≠ 0) (y : ℤ) : 0 < A x y ∧ 0 < B x y := by
  have hφ : 0 < phi := by unfold phi; positivity
  have hφ' : phi < 2 := by
    unfold phi
    have ht : Real.sqrt 5 < 3 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  constructor
  · exact quadratic_pos hx' (by linarith : -2 < phi - 1) (by linarith)
  · unfold B
    rw [sub_eq_add_neg, ← neg_mul, ← neg_mul]
    exact quadratic_pos hx' (by linarith : -2 < -phi) (by linarith)

private theorem norm_factors (h : (ε = 0 ∧ (PureNorm x y a b ∨ UnitNorm x y a b)) ∨
    (ε = 1 ∧ LambdaNorm x y a b)) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u * v = 5^ε ∧
      A x y = u * delta a b ^ 5 ∧ B x y = v * delta a (-b) ^ 5 := by
  have hp : 0 < phi := by unfold phi; positivity
  rcases h with ⟨rfl,h | h⟩ | ⟨rfl,h⟩
  · exact ⟨1,1,one_pos,one_pos,by norm_num,by simpa using h.1,by simpa using h.2⟩
  · refine ⟨phi^2,(phi⁻¹)^2,by positivity,by positivity,?_,h.1,h.2⟩
    rw [← mul_pow, mul_inv_cancel₀ hp.ne', one_pow, pow_zero]
  · refine ⟨Real.sqrt 5 / phi,Real.sqrt 5 * phi,by positivity,by positivity,?_,h.1,h.2⟩
    rw [← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hp.ne', ← sq,
      Real.sq_sqrt (by norm_num), pow_one]

theorem norm_numerator (hs : IsSolution 5 x y z ε 5)
    (h : (ε = 0 ∧ (PureNorm x y a b ∨ UnitNorm x y a b)) ∨ (ε = 1 ∧ LambdaNorm x y a b)) :
    0 < a ∧ a^2 - 5*b^2 = 4*|z| := by
  obtain ⟨u,v,hu,hv,huv,hA,hB⟩ := norm_factors h
  obtain ⟨hA',hB'⟩ := AB_pos hs.x_ne_zero y
  rw [hA] at hA'
  rw [hB] at hB'
  have ho : Odd 5 := by decide
  have hd := ho.pow_pos_iff.mp (pos_of_mul_pos_right hA' hu.le)
  have he := ho.pow_pos_iff.mp (pos_of_mul_pos_right hB' hv.le)
  have hprod : delta a b * delta a (-b) = (z : ℝ) := by
    have hf := AB_product x y
    rw [hs.heq, hA, hB, mul_mul_mul_comm, huv, ← mul_pow] at hf
    push_cast at hf
    exact ho.strictMono_pow.injective (mul_left_cancel₀ (by positivity) hf)
  have hz : 0 < (z : ℝ) := hprod ▸ mul_pos hd he
  constructor
  · have ha : 0 < (a : ℝ) := by
      unfold delta at hd he
      push_cast at he
      linarith only [hd,he]
    exact_mod_cast ha
  · rw [abs_of_pos (by exact_mod_cast hz : 0 < z)]
    have ht : (a : ℝ)^2 - 5 * (b : ℝ)^2 = 4 * (z : ℝ) := by
      unfold delta at hprod
      push_cast at hprod
      linear_combination 4 * hprod + (b : ℝ)^2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    exact_mod_cast ht

end CyclotomicForms.Section10
