import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Explicit signs from real cyclotomic units

With ω = exp(2πi/23), a conjugate of ζ^k + ζ^(-k) has real value
2 Re(ω^(jk)). For each j, five of these units and -1 give a
negative value at j and positive values at every other place.
-/
noncomputable section
namespace CyclotomicForms.Section3.RealUnits23
open Real

def omega23 : ℂ := Complex.exp (2 * π * Complex.I / 23)

theorem primitive_omega23 : IsPrimitiveRoot omega23 23 := by
  simpa [omega23] using Complex.isPrimitiveRoot_exp 23 (by decide)

private theorem omega23_re (n : ℕ) :
    (omega23 ^ n).re = cos ((n % 23 : ℕ) * (2 * π / 23)) := by
  have hr : omega23 ^ n = omega23 ^ (n % 23) := by
    calc
      _ = omega23 ^ (n % 23 + 23 * (n / 23)) :=
        congrArg (omega23 ^ ·) (Nat.mod_add_div n 23).symm
      _ = _ := by rw [pow_add, pow_mul, primitive_omega23.pow_eq_one, one_pow, mul_one]
  rw [hr, omega23, ← Complex.exp_nat_mul]
  have h : (↑(n % 23) : ℂ) * (2 * π * Complex.I / 23) =
      (↑((n % 23 : ℕ) * (2 * π / 23) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

def neg23 (j k : Fin 11) : Bool :=
  let m := ((j.val + 1) * (k.val + 1)) % 23
  decide (6 ≤ m ∧ m ≤ 17)

theorem omega23_negative (j k : Fin 11) :
    2 * (omega23 ^ ((j.val+1) * (k.val+1))).re < 0 ↔ neg23 j k = true := by
  rw [omega23_re, neg23, decide_eq_true_eq]
  let m := ((j.val+1) * (k.val+1)) % 23
  have hm : m < 23 := Nat.mod_lt _ (by decide)
  change 2 * cos ((m : ℝ) * (2 * π / 23)) < 0 ↔ 6 ≤ m ∧ m ≤ 17
  have hm0 : 0 ≤ (m : ℝ) := by positivity
  have hπ := Real.pi_pos
  by_cases h : 6 ≤ m ∧ m ≤ 17
  · have hl : (6 : ℝ) ≤ m := by exact_mod_cast h.1
    have hu : (m : ℝ) ≤ 17 := by exact_mod_cast h.2
    exact iff_of_true (mul_neg_of_pos_of_neg (by norm_num)
      (cos_neg_of_pi_div_two_lt_of_lt
        (by nlinarith [mul_le_mul_of_nonneg_right hl hπ.le])
        (by nlinarith [mul_le_mul_of_nonneg_right hu hπ.le]))) h
  · suffices 0 < cos ((m : ℝ) * (2 * π / 23)) from
      iff_of_false (not_lt.mpr (by positivity)) h
    by_cases h' : m ≤ 5
    · have hu : (m : ℝ) ≤ 5 := by exact_mod_cast h'
      apply cos_pos_of_mem_Ioo
      constructor <;> nlinarith [mul_le_mul_of_nonneg_right hu hπ.le]
    · have hl : (18 : ℝ) ≤ m := by exact_mod_cast (by omega : 18 ≤ m)
      have hu : (m : ℝ) ≤ 22 := by exact_mod_cast (by omega : m ≤ 22)
      rw [← Real.cos_sub_two_pi]
      apply cos_pos_of_mem_Ioo
      constructor <;> nlinarith [mul_le_mul_of_nonneg_right hl hπ.le,
        mul_le_mul_of_nonneg_right hu hπ.le]

private def pick : Fin 11 → Fin 5 → Fin 11 :=
  ![![1,6,8,9,10], ![0,4,5,6,7], ![2,3,6,9,10], ![2,3,7,8,10],
    ![1,4,5,6,10], ![1,4,5,7,9], ![0,1,2,4,7], ![1,3,5,6,9],
    ![0,3,8,9,10], ![0,2,5,7,8], ![0,2,3,4,8]]

private def pattern (i j : Fin 11) : Bool :=
  let r := pick i
  true ^^ neg23 j (r 0) ^^ neg23 j (r 1) ^^ neg23 j (r 2) ^^ neg23 j (r 3) ^^ neg23 j (r 4)

private theorem pattern_iff : ∀ i j, pattern i j = true ↔ j = i := by decide +kernel

private def negative (x : ℝ) : Bool := decide (x < 0)

private theorem neg_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    negative (x*y) = (negative x ^^ negative y) := by
  rcases lt_or_gt_of_ne hx with hx|hx <;> rcases lt_or_gt_of_ne hy with hy|hy
  · simp [negative, hx, hy, (mul_pos_of_neg_of_neg hx hy).not_gt]
  · simp [negative, hx, hy.not_gt, mul_neg_of_neg_of_pos hx hy]
  · simp [negative, hx.not_gt, hy, mul_neg_of_pos_of_neg hx hy]
  · simp [negative, hx.not_gt, hy.not_gt, (mul_pos hx hy).not_gt]

theorem singleton_signs {U : Type*} [CommGroup U] (σ : Fin 11 → U →* ℝ)
    (w : U) (hw : ∀ j, σ j w = -1) (u : Fin 11 → U)
    (hu : ∀ j k, σ j (u k) < 0 ↔ neg23 j k = true) :
    ∀ i, ∃ v, ∀ j, σ j v < 0 ↔ j = i := by
  intro i
  let r := pick i
  refine ⟨w * u (r 0) * u (r 1) * u (r 2) * u (r 3) * u (r 4), fun j => ?_⟩
  have h0 (v : U) : σ j v ≠ 0 := ((Group.isUnit v).map (σ j)).ne_zero
  have hmul (v t : U) : negative (σ j (v*t)) = (negative (σ j v) ^^ negative (σ j t)) := by
    rw [map_mul, neg_mul (h0 v) (h0 t)]
  have hsign (k) : negative (σ j (u k)) = neg23 j k := by simp [negative, hu]
  have hw' : negative (σ j w) = true := by simp [negative, hw]
  have hs : negative (σ j (w * u (r 0) * u (r 1) * u (r 2) * u (r 3) * u (r 4))) =
      pattern i j := by simp only [hmul, hw', hsign, pattern, r]
  rw [← pattern_iff i j, ← hs]
  simp [negative]

end CyclotomicForms.Section3.RealUnits23

