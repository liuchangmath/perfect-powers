import CyclotomicForms.Section9.Reconstruction

/-!
# §10. Identities over the real quadratic subfield

The two conjugate norm equations are kept as explicit hypotheses. Their
integer consequences require no floating point evaluation of the embeddings.
-/
namespace CyclotomicForms.Section10

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def delta (a b : ℤ) : ℝ := (a + b * Real.sqrt 5) / 2
noncomputable def A (x y : ℤ) : ℝ := (x : ℝ) ^ 2 + (phi - 1) * x * y + (y : ℝ) ^ 2
noncomputable def B (x y : ℤ) : ℝ := (x : ℝ) ^ 2 - phi * x * y + (y : ℝ) ^ 2

def Q (a b : ℤ) : ℤ := a ^ 4 + 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4
def M₀ (a b : ℤ) : ℤ := a ^ 5 + 50 * a ^ 3 * b ^ 2 + 125 * a * b ^ 4
def M₁ (a b : ℤ) : ℤ := 5 * b * Q a b

def UnitNorm (x y a b : ℤ) : Prop :=
  A x y = phi ^ 2 * delta a b ^ 5 ∧ B x y = (phi⁻¹) ^ 2 * delta a (-b) ^ 5

def LambdaNorm (x y a b : ℤ) : Prop :=
  A x y = (Real.sqrt 5 / phi) * delta a b ^ 5 ∧
  B x y = (Real.sqrt 5 * phi) * delta a (-b) ^ 5

def PureNorm (x y a b : ℤ) : Prop :=
  A x y = delta a b ^ 5 ∧ B x y = delta a (-b) ^ 5

variable {x y a b : ℤ}

private lemma phi_pos : 0 < phi := by unfold phi; positivity

private lemma phi_inv : phi⁻¹ = phi - 1 := by
  apply inv_eq_of_mul_eq_one_right
  unfold phi
  linear_combination (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)) / 4

theorem delta_sum (a b : ℤ) :
    16 * (delta a b ^ 5 + delta a (-b) ^ 5) = (M₀ a b : ℝ) := by
  unfold delta M₀
  push_cast
  linear_combination
    (10 * (a : ℝ) ^ 3 * b ^ 2 + 5 * a * b ^ 4 * (Real.sqrt 5 ^ 2 + 5)) *
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

theorem delta_diff (a b : ℤ) :
    16 * (delta a b ^ 5 - delta a (-b) ^ 5) = Real.sqrt 5 * M₁ a b := by
  unfold delta M₁ Q
  push_cast
  linear_combination
    (Real.sqrt 5 * (10 * (a : ℝ) ^ 2 * b ^ 3 + (b : ℝ) ^ 5 * (Real.sqrt 5 ^ 2 + 5))) *
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private lemma difference (x y : ℤ) :
    phi ^ 2 * B x y - (phi⁻¹) ^ 2 * A x y = Real.sqrt 5 * ((x : ℝ) - y) ^ 2 := by
  have h₁ : phi ^ 2 = (3 + Real.sqrt 5) / 2 := by
    unfold phi
    linear_combination (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)) / 4
  have h₂ : (phi⁻¹) ^ 2 = (3 - Real.sqrt 5) / 2 := by
    rw [phi_inv]
    unfold phi
    linear_combination (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)) / 4
  rw [h₁, h₂]
  unfold A B phi
  ring

private lemma sum (x y : ℤ) :
    phi * A x y - phi⁻¹ * B x y = ((x : ℝ) + y) ^ 2 := by
  rw [phi_inv]
  unfold A B phi
  linear_combination ((x : ℝ) * y / 2) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

theorem UnitNorm.identity (h : UnitNorm x y a b) :
    16 * (x - y) ^ 2 = -5 * b * Q a b := by
  have hd := difference x y
  rw [h.1, h.2, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ phi_pos.ne', one_pow, one_mul,
    ← mul_assoc, ← mul_pow, inv_mul_cancel₀ phi_pos.ne', one_pow, one_mul] at hd
  have goal : 16 * ((x : ℝ) - y) ^ 2 = -(M₁ a b : ℝ) := by
    apply mul_left_cancel₀ (show Real.sqrt 5 ≠ 0 by positivity)
    linear_combination -16 * hd - delta_diff a b
  have h' : 16 * (x - y) ^ 2 = -M₁ a b := by exact_mod_cast goal
  simpa [M₁] using h'

theorem LambdaNorm.identity (h : LambdaNorm x y a b) :
    16 * (x + y) ^ 2 = 25 * b * Q a b := by
  have hd := sum x y
  rw [h.1, h.2, ← mul_assoc, mul_div_cancel₀ _ phi_pos.ne', ← mul_assoc,
    mul_left_comm (phi⁻¹), inv_mul_cancel₀ phi_pos.ne', mul_one] at hd
  have goal : 16 * ((x : ℝ) + y) ^ 2 = 5 * M₁ a b := by
    linear_combination -16 * hd + Real.sqrt 5 * delta_diff a b +
      (M₁ a b : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h' : 16 * (x + y) ^ 2 = 5 * M₁ a b := by exact_mod_cast goal
  rw [h', M₁]
  ring

theorem PureNorm.identities (h : PureNorm x y a b) :
    M₀ a b = 16 * (2 * (x ^ 2 + y ^ 2) - x * y) ∧ M₁ a b = 16 * x * y := by
  have hs := delta_sum a b
  have hd := delta_diff a b
  rw [← h.1, ← h.2] at hs hd
  unfold A B phi at hs hd
  have h₁ : (M₀ a b : ℝ) = 16 * (2 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) - x * y) := by
    linear_combination -hs
  have h₂ : (M₁ a b : ℝ) = 16 * x * y := by
    apply mul_left_cancel₀ (show Real.sqrt 5 ≠ 0 by positivity)
    linear_combination -hd
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

end CyclotomicForms.Section10
