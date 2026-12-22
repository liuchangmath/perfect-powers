import CyclotomicForms.Section11.SevenNormAux

/-!
# §11. Three integer conditions for the six surviving rows

Write U = (3 + √5)/2, T = (5 − √5)/2 and S = (5 + √5)/2.
We keep the ordinary norm in rows (0,0), (0,1) and (1,0),
multiply it by S in row (0,3), and by T in the remaining two rows.
The new coordinates are integral by the explicit power-basis formulas.
-/

namespace CyclotomicForms.Section11.SevenNorm
open SevenSplit

variable {a b C x y k : ℤ} {r : ℝ} {ε : ℕ} {v : Fin 4 → ℤ}

private theorem U_inv (hr : r^2 = 5) : U r * U (-r) = 1 := by
  unfold U
  linear_combination -hr / 4

private theorem L_mul (hr : r^2 = 5) : L r * L (-r) = 5 := by
  unfold L
  linear_combination -hr / 4

private theorem S_sq (hr : r^2 = 5) : L (-r) ^ 2 = 5 * U r := by
  unfold L U
  linear_combination hr / 4

private theorem S_seven (hr : r^2 = 5) : L (-r)^7 * L r = 625 * (U r)^3 := by
  calc
    _ = (L (-r)^2)^3 * (L r * L (-r)) := by ring
    _ = _ := by rw [S_sq hr, L_mul hr]; ring

private theorem T_seven (hr : r^2 = 5) : L r ^ 7 = 125 * L r * U r ^ (-3 : ℤ) := by
  have ht := S_sq (r := -r) (by rw [neg_sq,hr])
  rw [neg_neg, show U (-r) = (U r)⁻¹ from (inv_eq_of_mul_eq_one_right (U_inv hr)).symm] at ht
  calc
    _ = (L r ^ 2)^3 * L r := by ring
    _ = _ := by rw [ht]; norm_num; ring

theorem expand (a b : ℤ) (hr : r^2 = 5) :
    128 * delta a b r ^ 7 = (M₀ a b : ℝ) + M₁ a b * r := by
  unfold delta M₀ M₁
  push_cast
  linear_combination
    (21*(a:ℝ)^5*b^2 + 35*(a:ℝ)^3*b^4*(r^2+5) + 7*(a:ℝ)*b^6*(r^4+5*r^2+25) +
      r*(35*(a:ℝ)^4*b^3 + 21*(a:ℝ)^2*b^5*(r^2+5) + (b:ℝ)^7*(r^4+5*r^2+25))) * hr

private theorem coefficients {D P Q : ℤ}
    (h : ∀ r : ℝ, r^2 = 5 →
      (D:ℝ) * (128 * delta a b r ^ 7) = (P:ℝ) + (Q:ℝ) * r) :
    D * M₀ a b = P ∧ D * M₁ a b = Q := by
  have hp : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hn : (-Real.sqrt 5) ^ 2 = 5 := by rw [neg_sq,hp]
  have h₁ := h _ hp
  have h₂ := h _ hn
  rw [expand a b hp] at h₁
  rw [expand a b hn] at h₂
  have e₀ : (D:ℝ) * M₀ a b = (P:ℝ) := by linear_combination (h₁+h₂)/2
  have e₁ : (D:ℝ) * M₁ a b = (Q:ℝ) := by
    apply mul_left_cancel₀ (show Real.sqrt 5 ≠ 0 by positivity)
    linear_combination (h₁-h₂)/2
  exact_mod_cast And.intro e₀ e₁

private theorem pos (hm : 0 < M₀ a b) : 0 < a := by
  have h : M₀ a b = a * (a^6 + 105*a^4*b^2 + 875*a^2*b^4 + 875*b^6) := by
    unfold M₀
    ring
  rw [h] at hm
  by_contra! hn
  exact hm.not_ge (mul_nonpos_of_nonpos_of_nonneg hn (by positivity))

private theorem axis_result (hx : 0 < x) (hc : 0 < C)
    (h : ∀ r : ℝ, r^2 = 5 → delta a b r ^ 7 = (C:ℝ) * A x y r) :
    0 < a ∧ M₀ a b = 64*C*(2*x^2-x*y+2*y^2) ∧ M₁ a b = 64*C*x*y := by
  have he := coefficients (a := a) (b := b) (D := 1)
    (P := 64*C*(2*x^2-x*y+2*y^2)) (Q := 64*C*x*y) (by
      intro r hr
      rw [h r hr]
      unfold A
      push_cast
      ring)
  simp only [one_mul] at he
  refine ⟨pos (b := b) ?_,he⟩
  rw [he.1]
  exact mul_pos (by positivity) (by nlinarith [sq_nonneg (x-y),sq_nonneg y])

private theorem plus_result (hx : 0 < x) (hc : 0 < C)
    (h : ∀ r : ℝ, r^2 = 5 → delta a b r ^ 7 = (C:ℝ) * A x y r * U (-r)) :
    0 < a ∧ M₀ a b = 64*C*(3*x^2-4*x*y+3*y^2) ∧ M₁ a b = -64*C*(x-y)^2 := by
  have he := coefficients (a := a) (b := b) (D := 1)
    (P := 64*C*(3*x^2-4*x*y+3*y^2)) (Q := -64*C*(x-y)^2) (by
      intro r hr
      rw [h r hr]
      unfold A U
      push_cast
      linear_combination -32*(C:ℝ)*x*y*hr)
  simp only [one_mul] at he
  refine ⟨pos (b := b) ?_,he⟩
  rw [he.1]
  exact mul_pos (by positivity) (by nlinarith [sq_nonneg (x-y),sq_nonneg y])

private theorem minus_result (hx : 0 < x) (hc : 0 < C)
    (h : ∀ r : ℝ, r^2 = 5 → 5 * delta a b r ^ 7 = (C:ℝ) * A x y r * L (-r)) :
    0 < a ∧ M₀ a b = 64*C*(x^2+y^2) ∧ 5*M₁ a b = 64*C*(x+y)^2 := by
  have he := coefficients (a := a) (b := b) (D := 5)
    (P := 5*(64*C*(x^2+y^2))) (Q := 64*C*(x+y)^2) (by
      intro r hr
      push_cast
      rw [mul_left_comm, h r hr]
      unfold A L
      linear_combination 32*(C:ℝ)*x*y*hr)
  have he' := mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0) he.1
  refine ⟨pos (b := b) ?_,he',he.2⟩
  rw [he']
  positivity

theorem reduce (hx : 0 < x) (hf : SeventhFactor x y k ε v)
    (hr : axis ε k ∨ plus ε k ∨ minus ε k) :
    ∃ a b C : ℤ, 0 < a ∧
      ((ε = 0 ∧ k = 3 ∧ C = 625) ∨ (ε = 1 ∧ (k = -3 ∨ k = -2) ∧ C = 125) ∨ C = 1) ∧
      (axis ε k → M₀ a b = 64*C*(2*x^2-x*y+2*y^2) ∧ M₁ a b = 64*C*x*y) ∧
      (plus ε k → M₀ a b = 64*C*(3*x^2-4*x*y+3*y^2) ∧ M₁ a b = -64*C*(x-y)^2) ∧
      (minus ε k → M₀ a b = 64*C*(x^2+y^2) ∧ 5*M₁ a b = 64*C*(x+y)^2) := by
  rcases hr with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) |
    (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · obtain ⟨a,b,hab⟩ := ordinary v
    have h := axis_result (a := a) (b := b) (y := y) hx (by decide : (0:ℤ)<1) (by
      intro r h
      rw [hab r h,pair hf h]
      norm_num)
    exact ⟨a,b,1,h.1,by decide, fun _ => h.2,
      fun hp => absurd hp (by decide), fun hm => absurd hm (by decide)⟩
  · obtain ⟨a,b,hab⟩ := scale_T v
    have h := axis_result (a := a) (b := b) (y := y) hx (by decide : (0:ℤ)<125) (by
      intro r h
      rw [hab r h,mul_pow,T_seven h,pair hf h]
      push_cast
      ring)
    exact ⟨a,b,125,h.1,by decide, fun _ => h.2,
      fun hp => absurd hp (by decide), fun hm => absurd hm (by decide)⟩
  · obtain ⟨a,b,hab⟩ := ordinary v
    have h := plus_result (a := a) (b := b) (y := y) hx (by decide : (0:ℤ)<1) (by
      intro r h
      rw [hab r h,pair hf h]
      norm_num
      linear_combination -(gamma v r ^ 7) * U_inv h)
    exact ⟨a,b,1,h.1,by decide, fun ha => absurd ha (by decide),
      fun _ => h.2, fun hm => absurd hm (by decide)⟩
  · obtain ⟨a,b,hab⟩ := scale_T v
    have h := plus_result (a := a) (b := b) (y := y) hx (by decide : (0:ℤ)<125) (by
      intro r h
      rw [hab r h,mul_pow,T_seven h,pair hf h,
        show U (-r) = (U r)⁻¹ from (inv_eq_of_mul_eq_one_right (U_inv h)).symm]
      norm_num
      ring)
    exact ⟨a,b,125,h.1,by decide, fun ha => absurd ha (by decide),
      fun _ => h.2, fun hm => absurd hm (by decide)⟩
  · obtain ⟨a,b,hab⟩ := scale_S v
    have h := minus_result (a := a) (b := b) (y := y) hx (by decide : (0:ℤ)<625) (by
      intro r h
      rw [hab r h,mul_pow,pair hf h]
      norm_num
      linear_combination
        -(L (-r)^7 * gamma v r^7) * L_mul h + (L (-r) * gamma v r^7) * S_seven h)
    exact ⟨a,b,625,h.1,by decide, fun ha => absurd ha (by decide),
      fun hp => absurd hp (by decide), fun _ => h.2⟩
  · obtain ⟨a,b,hab⟩ := ordinary v
    have h := minus_result (a := a) (b := b) (y := y) hx (by decide : (0:ℤ)<1) (by
      intro r h
      rw [hab r h,pair hf h]
      norm_num
      linear_combination -(gamma v r^7) * L_mul h)
    exact ⟨a,b,1,h.1,by decide, fun ha => absurd ha (by decide),
      fun hp => absurd hp (by decide), fun _ => h.2⟩

end CyclotomicForms.Section11.SevenNorm
