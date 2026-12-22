import CyclotomicForms.Defs

/-!
# Bounds before cancellation in the duplication formula

Section 7.2. The maximum of the unreduced numerator and denominator
is between H⁴/16 and 44H⁴ for H = max(a,b) and a,b ≥ 0.
-/
namespace CyclotomicForms.Fourth

private lemma lower_num {a b H : ℤ}
    (h : H ^ 2 ≤ 4 * |a ^ 2 - 5 * b ^ 2|) :
    H ^ 4 ≤ 16 * max |(a ^ 2 - 5 * b ^ 2) ^ 2| |4 * a * b * (a ^ 2 - 5 * a * b + 5 * b ^ 2)| := by
  calc
    _ = (H ^ 2) ^ 2 := by ring
    _ ≤ (4 * |a ^ 2 - 5 * b ^ 2|) ^ 2 := by gcongr
    _ = 16 * |(a ^ 2 - 5 * b ^ 2) ^ 2| := by rw [abs_pow]; ring
    _ ≤ _ := by gcongr; exact le_max_left _ _

private lemma lower_den {a b : ℤ} (hb : 0 ≤ b) (hl : 2 * b ≤ a) (hu : a ≤ 3 * b) :
    a ^ 4 ≤ 16 * max |(a ^ 2 - 5 * b ^ 2) ^ 2| |4 * a * b * (a ^ 2 - 5 * a * b + 5 * b ^ 2)| := by
  have ha : 0 ≤ a := by omega
  have hq : b ^ 2 ≤ |a ^ 2 - 5 * a * b + 5 * b ^ 2| := by
    apply le_trans _ (neg_le_abs _)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  calc
    a ^ 4 ≤ (3 * b) ^ 4 := by gcongr
    _ = 81 * b ^ 4 := by ring
    _ ≤ 128 * b ^ 4 := by gcongr; norm_num
    _ = 16 * (4 * (2 * b) * b * b ^ 2) := by ring
    _ ≤ 16 * (4 * a * b * |a ^ 2 - 5 * a * b + 5 * b ^ 2|) := by gcongr
    _ = 16 * |4 * a * b * (a ^ 2 - 5 * a * b + 5 * b ^ 2)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * a * b)]
    _ ≤ _ := by gcongr; exact le_max_right _ _

theorem double_bounds {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let M := max |(a ^ 2 - 5 * b ^ 2) ^ 2| |4 * a * b * (a ^ 2 - 5 * a * b + 5 * b ^ 2)|
    (max |a| |b|) ^ 4 ≤ 16 * M ∧ M ≤ 44 * (max |a| |b|) ^ 4 := by
  dsimp only
  rw [abs_of_nonneg ha, abs_of_nonneg hb]
  let H := max a b
  have hA : a ≤ H := le_max_left _ _
  have hB : b ≤ H := le_max_right _ _
  have hH : 0 ≤ H := ha.trans hA
  constructor
  · by_cases hl : a ≤ 2 * b
    · have h2 : H ^ 2 ≤ (2 * b) ^ 2 :=
        pow_le_pow_left₀ hH (max_le hl (by omega)) 2
      have h3 : a ^ 2 ≤ (2 * b) ^ 2 := by gcongr
      apply lower_num
      apply le_trans _ (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num))
      change H ^ 2 ≤ _
      linarith
    · rw [max_eq_left (by omega : b ≤ a)]
      by_cases hu : a ≤ 3 * b
      · exact lower_den hb (by omega) hu
      · have h3 : (3 * b) ^ 2 ≤ a ^ 2 := by gcongr; omega
        apply lower_num
        apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
        linarith [sq_nonneg b]
  · have hA2 : a ^ 2 ≤ H ^ 2 := by gcongr
    have hB2 : b ^ 2 ≤ H ^ 2 := by gcongr
    have hAB : a * b ≤ H ^ 2 := by rw [pow_two]; gcongr
    apply max_le
    · have hn : |a ^ 2 - 5 * b ^ 2| ≤ 5 * H ^ 2 := by
        rw [abs_le]
        constructor <;> linarith [sq_nonneg a, sq_nonneg b]
      rw [abs_pow]
      calc
        _ ≤ (5 * H ^ 2) ^ 2 := by gcongr
        _ = 25 * H ^ 4 := by ring
        _ ≤ 44 * H ^ 4 := by gcongr; norm_num
    · have hq : |a ^ 2 - 5 * a * b + 5 * b ^ 2| ≤ 11 * H ^ 2 := by
        rw [abs_le]
        constructor <;> linarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * a * b)]
      calc
        _ ≤ 4 * H * H * (11 * H ^ 2) := by gcongr
        _ = 44 * H ^ 4 := by ring

end CyclotomicForms.Fourth
