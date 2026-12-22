import CyclotomicForms.Section5.Constants
import CyclotomicForms.Section1.Size
import CyclotomicForms.Section7.FourthReduction

/-!
# Proposition 5.1 from the unrounded comparison estimates

The hypotheses `ComparisonFive` and `ComparisonSeven` retain the application
of the spectral inequality, including the archimedean and local estimates
for the normalized triples. No formal proof of those hypotheses is assumed
by the environment. Every deduction from them is carried out below.
-/
namespace CyclotomicForms.Section5

open Real

/-- The averaged lower bound on the local gains and the upper bound (4),
with an envelope of size r at most cap, shape parameter n, and zero content. -/
def Compared (rate L loss arch δ T : ℝ) (n cap : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ r ≤ cap ∧
    rate * L - loss ≤ arch + δ + frame T ((n : ℝ) * r / 2)

/-- Unrounded comparison for the four rotations in the fifth field. -/
def ComparisonFive : Prop :=
  ∀ {x y z : ℤ}, IsSolution 5 x y z 0 4 → |x| ≠ |y| →
    Compared (gain rhoHex 4 4 2) (log |(z : ℝ)|) lossFive
      (log (max |(x : ℝ)| |(y : ℝ)|) / 6 + 9) (log (√3)) 4 3 32

/-- Unrounded square and hexagon comparisons for the seventh field.
The two archimedean offsets are log 4 and log (2 · 4^(1/3)). -/
def ComparisonSeven : Prop :=
  (∀ {x y z : ℤ} {ε : ℕ}, IsSolution 7 x y z ε 5 → |x| ≠ |y| →
    Compared (gain rhoSquare (5 / 2) 5 1) (5 * log |(z : ℝ)| / 6) lossSeven
      (max 9 (log (max |(x : ℝ)| |(y : ℝ)|) / 2 + log 4)) (log 2) (5 / 2) 2 24) ∧
  (∀ {x y z : ℤ} {ε q : ℕ}, q.Prime → 7 ≤ q → IsSolution 7 x y z ε q → |x| ≠ |y| →
    Compared (gain rhoHex (13 / 4) q 1) (q * log |(z : ℝ)| / 6) (lossSeven + log 3 / 2)
      (max 9 (log (max |(x : ℝ)| |(y : ℝ)|) / 3 + (log 2 + log 4 / 3)))
      (log (√3)) (13 / 4) 3 24)

/-- Enlarge the envelope to its size bound before rounding the constants. -/
lemma Compared.enlarge {rate L loss arch δ T : ℝ} {n cap : ℕ}
    (h : Compared rate L loss arch δ T n cap) (hn : 0 < n) :
    rate * L - loss ≤ arch + δ + frame T ((n : ℝ) * cap / 2) := by
  obtain ⟨r, hr, hcap, he⟩ := h
  apply he.trans
  apply add_le_add_right
  apply frame_mono T (by positivity)
  gcongr

/-- The elementary size estimate yields the lower bound on log |z|, with
the twist explicitly in the right-hand side. -/
theorem log_lower {p q ε : ℕ} {x y z : ℤ}
    (h : IsSolution p x y z ε q) (hnt : |x| ≠ |y|) :
    ((p - 1 : ℕ) : ℝ) * log (max |(x : ℝ)| |(y : ℝ)|) ≤
      log 2 + ε * log p + q * log |(z : ℝ)| := by
  have hX : (0 : ℝ) < max |(x : ℝ)| |(y : ℝ)| :=
    (abs_pos.mpr (by exact_mod_cast h.x_ne_zero : (x : ℝ) ≠ 0)).trans_le (le_max_left _ _)
  have hz : (0 : ℝ) < |(z : ℝ)| := abs_pos.mpr (by exact_mod_cast h.z_ne_zero)
  have hp : (0 : ℝ) < p := by exact_mod_cast h.hp.pos
  have he : (max |x| |y|) ^ (p - 1) ≤ 2 * ((p : ℤ) ^ ε * |z| ^ q) := by
    refine (h.size_bounds hnt).1.trans ?_
    rw [h.heq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by rw [← abs_pow]; exact le_abs_self _) (by positivity)) (by norm_num)
  have he' : (max |(x : ℝ)| |(y : ℝ)|) ^ (p - 1) ≤
      2 * ((p : ℝ) ^ ε * |(z : ℝ)| ^ q) := by exact_mod_cast he
  have hl := log_le_log (by positivity) he'
  rw [log_pow, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, ← add_assoc] at hl
  exact hl

private lemma log_abs_nonneg {p q ε : ℕ} {x y z : ℤ}
    (h : IsSolution p x y z ε q) : 0 ≤ log |(z : ℝ)| := by
  have hz : 0 < |z| := abs_pos.mpr h.z_ne_zero
  exact log_nonneg (by exact_mod_cast (show 1 ≤ |z| by omega))

/-- The displayed comparison with coefficient 0.21 in Section 5. -/
theorem five_rounded (c : ComparisonFive) {x y z : ℤ}
    (h : IsSolution 5 x y z 0 4) (hnt : |x| ≠ |y|) :
    0.21 * log |(z : ℝ)| ≤
      log (max |(x : ℝ)| |(y : ℝ)|) / 6 + 9 + 0.55 + 4 + 3.55 := by
  have hh := (c h hnt).enlarge (by decide)
  norm_num only [Nat.cast_ofNat, show (3 : ℝ) * 32 / 2 = 48 by norm_num] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right gainFive_lower (log_abs_nonneg h),
    determinant_hex, frameFive_upper, lossFive_upper]

/-- The fourth-power input used by the elliptic argument in Section 7. -/
theorem smallField_of_comparison (c : ComparisonFive) : Fourth.SmallFieldBound := by
  intro x y z h hnt
  have hl := log_lower h hnt
  norm_num at hl
  rw [← log_abs (z : ℝ)] at hl
  linarith only [hl, five_rounded c h hnt, log_two_lt_d9]

lemma seven_lower {x y z : ℤ} {ε q : ℕ}
    (h : IsSolution 7 x y z ε q) (hnt : |x| ≠ |y|) :
    log (max |(x : ℝ)| |(y : ℝ)|) - log 14 / 6 ≤ q * log |(z : ℝ)| / 6 := by
  have hl := log_lower h hnt
  rw [show (14 : ℝ) = 2 * 7 by norm_num, log_mul (by norm_num) (by norm_num)]
  rcases h.hε with e | e <;> rw [e] at hl <;> norm_num at hl <;>
    rw [← log_abs (z : ℝ)] at hl <;>
    linarith only [hl, log_nonneg (by norm_num : (1 : ℝ) ≤ 7)]

lemma seven_five_rounded (c : ComparisonSeven) {x y z : ℤ} {ε : ℕ}
    (h : IsSolution 7 x y z ε 5) (hnt : |x| ≠ |y|) :
    0.567 * (5 * log |(z : ℝ)| / 6) ≤
      max 9 (log (max |(x : ℝ)| |(y : ℝ)|) / 2 + 1.387) + 2.640 + 3.118 := by
  have hh := (c.1 h hnt).enlarge (by decide)
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) * 24 / 2 = 24 by norm_num] at hh
  have hm : log 4 ≤ 1.387 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  have hnr := log_abs_nonneg h
  have hr := mul_le_mul_of_nonneg_right gainSeven_square_lower
    (by positivity : 0 ≤ 5 * log |(z : ℝ)| / 6)
  have ha := max_le_max (le_refl (9 : ℝ))
    (add_le_add_right hm (log (max |(x : ℝ)| |(y : ℝ)|) / 2))
  linarith only [hh, ha, hr, lossSeven_square_upper, frameSeven_square_upper]

lemma seven_large_rounded (c : ComparisonSeven) {x y z : ℤ} {ε q : ℕ}
    (hq : q.Prime) (hl : 7 ≤ q) (h : IsSolution 7 x y z ε q) (hnt : |x| ≠ |y|) :
    0.4573 * (q * log |(z : ℝ)| / 6) ≤
      max 9 (log (max |(x : ℝ)| |(y : ℝ)|) / 3 + 1.156) + 2.865 + 3.444 := by
  have hh := (c.2 hq hl h hnt).enlarge (by decide)
  norm_num only [Nat.cast_ofNat, show (3 : ℝ) * 24 / 2 = 36 by norm_num] at hh
  have hm : log 2 + log 4 / 3 ≤ 1.156 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  have hnr := log_abs_nonneg h
  have hr := mul_le_mul_of_nonneg_right (gainSeven_hex_lower hl)
    (by positivity : 0 ≤ q * log |(z : ℝ)| / 6)
  have ha := max_le_max (le_refl (9 : ℝ))
    (add_le_add_right hm (log (max |(x : ℝ)| |(y : ℝ)|) / 3))
  linarith only [hh, ha, hr, lossSeven_hex_upper, frameSeven_hex_upper]

/-- The q = 5 row of Proposition 5.1. -/
theorem seven_five (c : ComparisonSeven) {x y z : ℤ} {ε : ℕ}
    (h : IsSolution 7 x y z ε 5) (hnt : |x| ≠ |y|) :
    log (max |(x : ℝ)| |(y : ℝ)|) < 111 := by
  have hl := seven_lower h hnt
  push_cast at hl
  have hu := seven_five_rounded c h hnt
  rcases max_choice (9 : ℝ) (log (max |(x : ℝ)| |(y : ℝ)|) / 2 + 1.387) with e | e <;>
    rw [e] at hu <;> linarith only [hu, hl, log_fourteen_upper]

/-- The q ≥ 7 row of Proposition 5.1. -/
theorem seven_large (c : ComparisonSeven) {x y z : ℤ} {ε q : ℕ}
    (hq : q.Prime) (hl : 7 ≤ q) (h : IsSolution 7 x y z ε q) (hnt : |x| ≠ |y|) :
    log (max |(x : ℝ)| |(y : ℝ)|) < 61.85 := by
  have hlow := seven_lower h hnt
  have hu := seven_large_rounded c hq hl h hnt
  rcases max_choice (9 : ℝ) (log (max |(x : ℝ)| |(y : ℝ)|) / 3 + 1.156) with e | e <;>
    rw [e] at hu <;> linarith only [hu, hlow, log_fourteen_upper]

end CyclotomicForms.Section5
