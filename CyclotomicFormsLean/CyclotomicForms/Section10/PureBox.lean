import CyclotomicForms.Section10.PureReduction
import CyclotomicForms.Section10.Pure

/-!
# §10. Coefficient bounds for the pure fifth-power case

The smaller reconstruction box uses the additional height bound 78.43.
For the unconditional box we use the norm identity and the twist-zero
bound on |z|, together with the inequality 11 |b| < a.
-/

namespace CyclotomicForms.Section10

variable {x y z a b : ℤ} {ε : ℕ}

theorem pure_box (hy : |y| < x) (hH : Real.log x < 78.43)
    (hc : Coefficients a b) (hp : PureNorm x y a b) :
    a ≤ 120000000000000 ∧ |b| ≤ 54000000000000 := by
  have hx := (abs_nonneg _).trans_lt hy
  have hm : max |(x:ℝ)| |(y:ℝ)| = x := by
    exact_mod_cast show max |x| |y| = x by rw [abs_of_pos hx,max_eq_left hy.le]
  obtain ⟨ha,hb⟩ := hp.coefficient_box hc (by rwa [hm])
  exact ⟨(le_abs_self _).trans ha.le,hb.le⟩

private theorem outside_cone (ha : 0 < a) (hle : a ≤ 11*b) : M₀ a b < 3*M₁ a b := by
  let c := 11*b-a
  have hc : 0 ≤ c := sub_nonneg.mpr hle
  have h₁ : 0 ≤ 135840*a^2 - 19600*a*c + 3400*c^2 := by
    linarith only [sq_nonneg (10*a-c),sq_nonneg a,sq_nonneg c]
  have h₂ : 0 ≤ 10000*a^2 - 1000*a*c + 75*c^2 := by
    linarith only [sq_nonneg (10*a-c),sq_nonneg a,sq_nonneg c]
  have ht : 0 < 11^5 * (3*M₁ a b - M₀ a b) := by
    rw [show 11^5 * (3*M₁ a b - M₀ a b) =
      8864*a^5 + a^2*c*(135840*a^2 - 19600*a*c + 3400*c^2) +
      c^3*(10000*a^2 - 1000*a*c + 75*c^2) by unfold M₀ M₁ Q c; ring]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (by positivity) h₁)) (mul_nonneg (by positivity) h₂)
  exact sub_pos.mp (pos_of_mul_pos_right ht (by positivity))

theorem PureNorm.narrow_cone (hp : PureNorm x y a b) (ha : 0 < a) :
    11 * |b| < a := by
  have h : 3*|M₁ a b| ≤ M₀ a b := by
    rw [hp.identities.2,hp.identities.1,mul_assoc (16:ℤ),abs_mul,abs_of_pos (by decide : (0:ℤ)<16)]
    rcases le_total 0 (x*y) with h | h
    · rw [abs_of_nonneg h]
      linarith only [sq_nonneg (x-y)]
    · rw [abs_of_nonpos h]
      linarith only [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]
  have h0 : M₀ a |b| = M₀ a b := by
    unfold M₀
    rw [sq_abs,← abs_pow,abs_of_nonneg (by positivity : 0 ≤ b^4)]
  have h1 : M₁ a |b| = |M₁ a b| := by
    have hQ : Q a |b| = Q a b := by
      unfold Q
      rw [sq_abs,← abs_pow,abs_of_nonneg (by positivity : 0 ≤ b^4)]
    rw [M₁,M₁,hQ,abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<5),abs_of_nonneg (Q_nonneg a b)]
  by_contra! he
  have hi := outside_cone ha he
  rw [h0,h1] at hi
  exact hi.not_ge h

open Real in
theorem pure_box_large (hy : |y| < x) (hH : Real.log x < 145.52)
    (hc : Coefficients a b) (hp : PureNorm x y a b) :
    a < 5*10^25 ∧ |b| < 46*10^23 := by
  have hx := (abs_nonneg _).trans_lt hy
  have ha := hc.pos
  have hl : a^5 ≤ M₀ a b := by
    unfold M₀
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  rw [hp.identities.1] at hl
  have hy' := pow_le_pow_left₀ (abs_nonneg _) hy.le 2
  rw [sq_abs] at hy'
  have hR : (a:ℝ)^5 ≤ (2^4*5) * (x:ℝ)^2 := by
    exact_mod_cast show a^5 ≤ (2^4*5) * x^2 by linarith only [hl,hy',sq_nonneg (x+y)]
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have hlog := log_le_log (pow_pos ha' _) hR
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow] at hlog
  norm_num at hlog
  have hu : log (a:ℝ) < log (5*10^25) := by
    rw [show (10:ℝ) = 2*5 by norm_num,log_mul (by positivity) (by positivity),
      log_pow,log_mul (by positivity) (by positivity)]
    norm_num
    linarith only [hlog,hH,log_two_gt_d9,log_five_gt_d9]
  have hA : a < 5*10^25 := by
    exact_mod_cast (log_lt_log_iff ha' (by positivity)).mp hu
  exact ⟨hA, by have := hp.narrow_cone ha; omega⟩

theorem pure_box_of_norm (hc : Coefficients a b) (hp : PureNorm x y a b)
    (hn : a^2 - 5*b^2 = 4*|z|) (hz : |z| < 14 * 10^48) :
    a < 77*10^23 ∧ |b| < 7*10^23 := by
  have ht := pow_lt_pow_left₀ (hp.narrow_cone hc.pos) (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow,sq_abs] at ht
  constructor
  · exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by omega)
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [sq_abs]
    omega

/-- The twist-zero residual case, without a height hypothesis. -/
theorem fifth_remaining_box (hs : IsSolution 5 x y z ε 5) (hn : |x| ≠ |y|) :
    ε = 0 ∧ 100000 < |z| ∧ |z| < 14 * 10^48 ∧
    ∃ a b : ℤ, Coefficients a b ∧ a^2-5*b^2 = 4*|z| ∧
      PureNorm x y a b ∧ (25 ∣ y ∨ 25 ∣ x) ∧ b ≠ 0 ∧ 5 ∣ b ∧
      11 * |b| < a ∧ a < 77*10^23 ∧ |b| < 7*10^23 := by
  obtain ⟨he,hl,hu,a,b,hc,heq,hp,hd,hb,h5⟩ := fifth_remaining hs hn
  exact ⟨he,hl,hu,a,b,hc,heq,hp,hd,hb,h5,hp.narrow_cone hc.pos,pure_box_of_norm hc hp heq hu⟩

end CyclotomicForms.Section10
