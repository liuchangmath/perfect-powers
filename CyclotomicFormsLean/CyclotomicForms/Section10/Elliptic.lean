import CyclotomicForms.Section10.Squares
import CyclotomicForms.Section7.Parametrization
import CyclotomicForms.Section7.Generators
import Mathlib.Data.Rat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# §10. Recovering b and excluding small elliptic multiples

The rational square tests below are exact. Their scope is the range
2 ≤ m ≤ 21, using the verified recurrence for mP from Section 7.
-/
namespace CyclotomicForms.Section10

open Fourth WeierstrassCurve.Affine

/-- Apply to the absolute value of the slope, reduced by the rational type. -/
def numerator (r : ℚ) : ℤ := scale r.den r.num * r.num

variable {x y a b u v : ℤ}

theorem Coefficients.recover (h : Coefficients a b) :
    numerator |(b : ℚ) / a| = |b| := by
  obtain ⟨u, v, hu, hg, ha, hb⟩ := h.reduced
  have hs : 0 < scale u v := by unfold scale; split <;> norm_num
  have hr : |(b : ℚ) / a| = (|v| : ℤ) / (u : ℚ) := by
    rw [ha, hb, Int.cast_mul, Int.cast_mul, mul_div_mul_left _
      _ (show (scale u v : ℚ) ≠ 0 by exact_mod_cast hs.ne'), abs_div,
      abs_of_pos (show (0 : ℚ) < u by exact_mod_cast hu), Int.cast_abs]
  rw [hr]
  let r : ℚ := (|v| : ℤ) / (u : ℚ)
  have hc : Int.gcd (r.den : ℤ) r.num = 1 := by
    rw [Int.gcd_comm, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact r.reduced
  have hg' : Int.gcd u |v| = 1 := by simpa only [Int.gcd_eq_natAbs, Int.natAbs_abs] using hg
  have hp : 0 < (r.den : ℤ) := by exact_mod_cast r.den_pos
  have he : u * r.num = |v| * (r.den : ℤ) := by
    have hrat : (r.num : ℚ) / r.den = (|v| : ℤ) / (u : ℚ) := Rat.num_div_den r
    rw [div_eq_div_iff (by positivity) (by positivity), mul_comm] at hrat
    exact_mod_cast hrat
  obtain ⟨hu', hv'⟩ | ⟨hu', _⟩ := Quintic.primitive_unique hg' hc he
  · change scale r.den r.num * r.num = |b|
    rw [← hu', ← hv', hb, abs_mul, abs_of_pos hs]
    have hv : |v| % 2 = v % 2 := by rw [Int.abs_eq_natAbs]; omega
    simp only [scale, hv]
  · omega

private def forbidden (p : ℚ × ℚ) : Prop :=
  let r := |p.1 / p.2|
  5 * r ^ 2 < 1 →
    ¬ IsSquare (numerator r : ℚ) ∧ ¬ IsSquare ((numerator r : ℚ) / 5)

private instance (p : ℚ × ℚ) : Decidable (forbidden p) := by
  unfold forbidden
  infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem checked : ∀ k : Fin 20, forbidden (step^[k.val] seed) := by
  decide +kernel

theorem forbidden_multiples {m : ℕ} (hl : 2 ≤ m) (hu : m ≤ 21)
    (hcone : 5 * |ratio (m • E0_P)| ^ 2 < 1) :
    ¬ IsSquare (numerator |ratio (m • E0_P)| : ℚ) ∧
    ¬ IsSquare ((numerator |ratio (m • E0_P)| : ℚ) / 5) := by
  have hc := multiple_coords (k := m - 2) (by omega)
  rw [Nat.sub_add_cancel hl] at hc
  unfold ratio at hcone ⊢
  rw [hc] at hcone ⊢
  exact checked ⟨m - 2, by omega⟩ hcone

private theorem height_le {s : ℤ} {U : ℚ} (hc : Coefficients a b) (hb : b ≠ 0)
    (hs : Q a b = s ^ 2)
    (hu : U = ((s : ℚ) + (a : ℚ) ^ 2 + 5 * (b : ℚ) ^ 2) / (2 * (b : ℚ) ^ 2)) :
    (ratHeight U : ℤ) ≤ 10 * a ^ 2 := by
  have h := hc.cone
  have hb' : b ^ 2 ≤ a ^ 2 := by linarith [sq_nonneg b]
  have hs' : |s| ≤ 4 * a ^ 2 := by
    have hs₁ : s ^ 2 ≤ (4 * a ^ 2) ^ 2 := by
      rw [← hs, Q]
      nlinarith only [mul_le_mul_of_nonneg_left hb' (sq_nonneg a),
        pow_le_pow_left₀ (sq_nonneg b) hb' 2]
    exact (sq_le_sq.mp hs₁).trans (le_of_eq (abs_of_nonneg (by positivity)))
  have hbound := height_of_fraction (a := s + a ^ 2 + 5 * b ^ 2) (b := 2 * b ^ 2)
    (u := U) (by positivity) (by push_cast; exact hu)
  apply hbound.trans
  rw [max_le_iff, abs_le, abs_le]
  rcases abs_le.mp hs' with ⟨hl, hu'⟩
  constructor <;> constructor <;> linarith [sq_nonneg a, sq_nonneg b]

open Real in
private theorem index_limit {m : ℕ} (ha : 0 < a) (hsmall : log (a : ℝ) < 60)
    {U : ℚ} (hh : (ratHeight U : ℤ) ≤ 10 * a ^ 2)
    (hg : 0.258 * (m : ℝ) ^ 2 ≤ logRatHeight U + log 44 / 3) : m ≤ 21 := by
  have h10 : log 10 ≤ 4 * log 2 := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) ≤ 2 ^ 4)
    rw [log_pow] at h
    norm_num at h
    exact h
  have h44 : log 44 ≤ 6 * log 2 := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 44) (by norm_num : (44 : ℝ) ≤ 2 ^ 6)
    rw [log_pow] at h
    norm_num at h
    exact h
  have hgt := ratHeight_pos U
  have hupper := log_le_log (by positivity : (0 : ℝ) < ratHeight U)
    (by exact_mod_cast hh : (ratHeight U : ℝ) ≤ 10 * (a : ℝ) ^ 2)
  rw [log_mul (by norm_num) (by positivity), log_pow] at hupper
  unfold logRatHeight at hg
  by_contra! h
  have h22 : (22 : ℝ) ≤ m := by exact_mod_cast (show 22 ≤ m by omega)
  norm_num at hupper
  linarith only [log_two_lt_d9, h10, h44, hupper, hsmall, hg,
    pow_le_pow_left₀ (by norm_num) h22 2]

/-- The height and elliptic calculation for both non-pure branches. -/
theorem exclude_square (hc : Coefficients a b) (hb : b ≠ 0)
    (hsmall : Real.log (a : ℝ) < 60) (hsq : IsSquare (Q a b))
    (hcond : IsSquare |(b : ℚ)| ∨ IsSquare (|(b : ℚ)| / 5)) : False := by
  obtain ⟨s, U, V, hs, he, hU, hV, hr, hu⟩ := lift_square hc.pos hb hsq
  let R := Point.some U V he
  obtain ⟨m, hm⟩ := generated_E0 R
  have hr' : ratio R = (b : ℚ) / a := hr
  have ha : 0 < (a : ℚ) := by exact_mod_cast hc.pos
  have hcone : 5 * |ratio R| ^ 2 < 1 := by
    rw [hr', sq_abs, div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul]
    exact_mod_cast hc.cone
  have h0 : ratio R ≠ 0 := div_ne_zero hU hV
  have h1 : |ratio R| ≠ 1 := by intro h; rw [h] at hcone; norm_num at hcone
  have hm2 := hm.index_ge_two h0 h1
  obtain ⟨_, hH⟩ := height_exists
  have hm21 := index_limit hc.pos hsmall (height_le hc hb hs hu) (hH.growth R m hm hm2)
  have hbad := forbidden_multiples hm2 hm21 (by rwa [← hm.ratio_abs])
  rw [← hm.ratio_abs, hr', hc.recover, Int.cast_abs] at hbad
  exact hcond.elim hbad.1 hbad.2

private theorem embedding_bounds :
    1 ≤ phi ∧ phi ≤ 2 ∧ 1 / 4 ≤ phi ^ 2 ∧ 1 / 4 ≤ (phi⁻¹) ^ 2 ∧
    1 / 4 ≤ Real.sqrt 5 / phi ∧ 1 / 4 ≤ Real.sqrt 5 * phi := by
  have hl : 2 ≤ Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hu : Real.sqrt 5 ≤ 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hp : 1 ≤ phi := by unfold phi; linarith
  have hp' : phi ≤ 2 := by unfold phi; linarith
  have hpos : 0 < phi := by linarith
  refine ⟨hp, hp', by nlinarith, ?_, ?_, by nlinarith⟩
  · rw [inv_pow, le_inv_comm₀ (by norm_num) (by positivity)]
    norm_num
    nlinarith
  · rw [le_div_iff₀ hpos]
    linarith

private theorem norm_bounds (x y : ℤ) :
    let X := max |(x : ℝ)| |(y : ℝ)|
    A x y ≤ 4 * X ^ 2 ∧ B x y ≤ 4 * X ^ 2 := by
  intro X
  have hx : |(x : ℝ)| ≤ X := le_max_left _ _
  have hy : |(y : ℝ)| ≤ X := le_max_right _ _
  have hxx : (x : ℝ) ^ 2 ≤ X ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hyy : (y : ℝ) ^ 2 ≤ X ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hxy : |(x : ℝ) * y| ≤ X ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  obtain ⟨hp, hp', _⟩ := embedding_bounds
  have hm (u : ℝ) (hu : |u| ≤ 2) : u * x * y ≤ 2 * X ^ 2 := by
    rw [mul_assoc]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hu hxy (abs_nonneg _) (by norm_num)
  unfold A B
  constructor
  · linarith only [hxx, hyy, hm (phi - 1) (by rw [abs_le]; constructor <;> linarith)]
  · linarith only [hxx, hyy, hm (-phi) (by rw [abs_le]; constructor <;> linarith)]

open Real in
theorem coefficient_height (ha : 0 < a)
    (hn : UnitNorm x y a b ∨ LambdaNorm x y a b)
    (hsmall : log (max |(x : ℝ)| |(y : ℝ)|) < 145.52) : log (a : ℝ) < 60 := by
  let X := max |(x : ℝ)| |(y : ℝ)|
  have hn' : ∃ u v : ℝ, 1 / 4 ≤ u ∧ 1 / 4 ≤ v ∧
      A x y = u * delta a b ^ 5 ∧ B x y = v * delta a (-b) ^ 5 := by
    obtain ⟨_, _, h₁, h₂, h₃, h₄⟩ := embedding_bounds
    exact hn.elim (fun h => ⟨_, _, h₁, h₂, h⟩) (fun h => ⟨_, _, h₃, h₄, h⟩)
  obtain ⟨u, v, hu, hv, hA, hB⟩ := hn'
  obtain ⟨ha', hb'⟩ := norm_bounds x y
  have hbnd (d w : ℝ) (hw : 1 / 4 ≤ w) (h : w * d ≤ 4 * X ^ 2) :
      d ≤ 16 * X ^ 2 := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < w)
    nlinarith only [h, mul_le_mul_of_nonneg_right hw (sq_nonneg X)]
  have hd := hbnd _ _ hu (hA ▸ ha' : u * delta a b ^ 5 ≤ 4 * X ^ 2)
  have hd' := hbnd _ _ hv (hB ▸ hb' : v * delta a (-b) ^ 5 ≤ 4 * X ^ 2)
  have hmin : (a : ℝ) ^ 5 ≤ M₀ a b := by
    unfold M₀
    push_cast
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hpow : (a : ℝ) ^ 5 ≤ 2 ^ 9 * X ^ 2 := by
    linarith only [hmin, delta_sum a b, hd, hd']
  have hpos : (0 : ℝ) < a := by exact_mod_cast ha
  have hX : X ≠ 0 := by
    intro e
    rw [e] at hpow
    nlinarith only [hpow, pow_pos hpos 5]
  have hl := log_le_log (pow_pos hpos _) hpow
  rw [log_mul (by norm_num) (pow_ne_zero _ hX), log_pow, log_pow, log_pow] at hl
  norm_num at hl
  change log X < 145.52 at hsmall
  linarith only [hsmall, hl, log_two_lt_d9]

/-- Once the real-quadratic descent and §9 height are supplied, both
non-pure cases are excluded without further hypotheses. -/
theorem exclude_nonpure (hc : Coefficients a b) (hne : |x| ≠ |y|)
    (hn : UnitNorm x y a b ∨ LambdaNorm x y a b)
    (hsmall : Real.log (max |(x : ℝ)| |(y : ℝ)|) < 145.52) : False := by
  have ha := coefficient_height hc.pos hn hsmall
  rcases hn with h | h
  · obtain ⟨hQ, hb⟩ := h.squares hc
    exact exclude_square hc (h.nonzero (fun e => hne (congrArg abs e))) ha hQ (.inr hb)
  · have hd : x + y ≠ 0 := by
      intro e
      apply hne
      rw [eq_neg_of_add_eq_zero_left e, abs_neg]
    obtain ⟨hQ, hb⟩ := h.squares hc
    exact exclude_square hc (h.nonzero hd) ha hQ (.inl hb)

end CyclotomicForms.Section10
