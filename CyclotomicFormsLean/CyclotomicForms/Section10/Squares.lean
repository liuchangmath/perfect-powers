import CyclotomicForms.Section10.Norm
import CyclotomicForms.Section7.QuinticSquare

/-!
# §10. The square tests for the two non-pure norm classes

To split off the square, first remove the factor 16 when both coefficients
are even. The remaining quartic is then coprime to the actual b, since
the two reduced coefficients have opposite parity.
-/
namespace CyclotomicForms.Section10

/-- Doubling rule for recovering the actual pair from its primitive slope. -/
def scale (u v : ℤ) : ℤ := if u % 2 = v % 2 then 1 else 2

/-- Arithmetic conditions on the integral coefficients of the real norm. -/
structure Coefficients (a b : ℤ) : Prop where
  pos : 0 < a
  cone : 5 * b ^ 2 < a ^ 2
  unit5 : ¬ (5 : ℤ) ∣ a
  reduced : ∃ u v : ℤ, 0 < u ∧ Int.gcd u v = 1 ∧
    a = scale u v * u ∧ b = scale u v * v

variable {x y a b u v : ℤ}

theorem Q_nonneg (a b : ℤ) : 0 ≤ Q a b := by unfold Q; positivity

theorem Q_scale (u v k : ℤ) : Q (k * u) (k * v) = k ^ 4 * Q u v := by
  unfold Q
  ring

theorem Q_coprime_five (hu : ¬ (5 : ℤ) ∣ u) (v : ℤ) : IsCoprime (Q u v) 5 := by
  have hp : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
  have hc : IsCoprime (u ^ 4) 5 := (hp.coprime_iff_not_dvd.mpr hu).symm.pow_left
  rw [show Q u v = u ^ 4 + (2 * u ^ 2 * v ^ 2 + v ^ 4) * 5 by unfold Q; ring]
  exact hc.add_mul_right_left _

private lemma Q_coprime_two (hu : u % 2 ≠ v % 2) : IsCoprime (Q u v) 2 := by
  have hp : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 2)
  apply IsCoprime.symm
  rw [hp.coprime_iff_not_dvd]
  have he : (u : ZMod 2) ≠ v := mt (ZMod.intCast_eq_intCast_iff _ _ 2).mp hu
  have hh : (Q u v : ZMod 2) ≠ 0 := by
    unfold Q
    push_cast
    exact (show ∀ r s : ZMod 2, r ≠ s → r ^ 4 + 10 * r ^ 2 * s ^ 2 + 5 * s ^ 4 ≠ 0
      by decide) _ _ he
  exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hh

theorem Q_coprime_second (hg : Int.gcd u v = 1) : IsCoprime (Q u v) (scale u v * v) := by
  have hc : IsCoprime (Q u v) v := by
    rw [show Q u v = u ^ 4 + (10 * u ^ 2 * v + 5 * v ^ 3) * v by unfold Q; ring]
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow_left.add_mul_right_left _
  unfold scale
  split
  · simpa using hc
  next h => exact (Q_coprime_two h).mul_right hc

private lemma square_factor {d w m : ℤ} (hc : IsCoprime w m) (he : w * m = d ^ 2) :
    IsSquare |w| := by
  have hg : IsUnit (gcd w.natAbs m.natAbs) :=
    Nat.isUnit_iff.mpr (Int.isCoprime_iff_gcd_eq_one.mp hc)
  have he' := congrArg Int.natAbs he
  rw [Int.natAbs_mul, Int.natAbs_pow] at he'
  obtain ⟨r, hr⟩ := exists_eq_pow_of_mul_eq_pow hg he'
  rw [← Int.natCast_natAbs, hr, Nat.cast_pow]
  exact (isSquare_iff_exists_sq _).mpr ⟨_, rfl⟩

private lemma square_split {d m : ℤ} (hc : Coefficients a b)
    (hm : ∀ w : ℤ, IsCoprime w 5 → IsCoprime w m)
    (he : 16 * d ^ 2 = m * b * Q a b) : IsSquare (Q a b) ∧ IsSquare |m * b| := by
  obtain ⟨u, v, _, hg, ha, hb⟩ := hc.reduced
  have h5 : ¬ (5 : ℤ) ∣ u := fun hd => hc.unit5 (ha.symm ▸ dvd_mul_of_dvd_right hd _)
  have hcop : IsCoprime (Q u v) (m * b) :=
    (hm _ (Q_coprime_five h5 v)).mul_right (hb.symm ▸ Q_coprime_second hg)
  have hQ : Q a b = scale u v ^ 4 * Q u v := by rw [ha, hb, Q_scale]
  rw [hQ] at he
  obtain ⟨D, hD⟩ : ∃ D : ℤ, Q u v * (m * b) = D ^ 2 := by
    unfold scale at he
    split at he
    · exact ⟨4 * d, by linear_combination -he⟩
    · exact ⟨d, by linarith only [he]⟩
  have h := square_factor hcop hD
  rw [abs_of_nonneg (Q_nonneg _ _)] at h
  rw [hQ]
  exact ⟨IsSquare.mul ((isSquare_iff_exists_sq _).mpr ⟨scale u v ^ 2, by ring⟩) h,
    square_factor hcop.symm (by rw [mul_comm]; exact hD : m * b * Q u v = D ^ 2)⟩

private lemma square_div_25 {t : ℤ} (h : IsSquare t) : IsSquare ((t : ℚ) / 25) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r / 5, by rw [hr]; push_cast; ring⟩

theorem UnitNorm.squares (h : UnitNorm x y a b) (hc : Coefficients a b) :
    IsSquare (Q a b) ∧ IsSquare (|(b : ℚ)| / 5) := by
  obtain ⟨hQ, hb⟩ := square_split hc (fun _ h => h.neg_right) h.identity
  refine ⟨hQ, ?_⟩
  convert square_div_25 hb using 1
  rw [abs_mul, show |(-5 : ℤ)| = 5 by norm_num]
  push_cast
  ring

theorem LambdaNorm.squares (h : LambdaNorm x y a b) (hc : Coefficients a b) :
    IsSquare (Q a b) ∧ IsSquare |(b : ℚ)| := by
  have h25 (w : ℤ) (h5 : IsCoprime w 5) : IsCoprime w 25 := by
    rw [show (25 : ℤ) = 5 ^ 2 by norm_num]
    exact h5.pow_right
  obtain ⟨hQ, hb⟩ := square_split hc h25 h.identity
  refine ⟨hQ, ?_⟩
  convert square_div_25 hb using 1
  rw [abs_mul, show |(25 : ℤ)| = 25 by norm_num]
  push_cast
  ring

theorem UnitNorm.nonzero (h : UnitNorm x y a b) (hne : x ≠ y) : b ≠ 0 := by
  intro hb
  have he := h.identity
  rw [hb, mul_zero, zero_mul] at he
  exact mul_ne_zero (by decide : (16 : ℤ) ≠ 0) (pow_ne_zero _ (sub_ne_zero.mpr hne)) he

theorem LambdaNorm.nonzero (h : LambdaNorm x y a b) (hne : x + y ≠ 0) : b ≠ 0 := by
  intro hb
  have he := h.identity
  rw [hb, mul_zero, zero_mul] at he
  exact mul_ne_zero (by decide : (16 : ℤ) ≠ 0) (pow_ne_zero _ hne) he

/-- The rational quartic and its map into the very same curve as in §7. -/
theorem lift_square (ha : 0 < a) (hb : b ≠ 0) (hs : IsSquare (Q a b)) :
    ∃ (s : ℤ) (U V : ℚ), Q a b = s ^ 2 ∧ E0.Nonsingular U V ∧
      U ≠ 0 ∧ V ≠ 0 ∧ U / V = (b : ℚ) / a ∧
      U = ((s : ℚ) + (a : ℚ) ^ 2 + 5 * (b : ℚ) ^ 2) / (2 * (b : ℚ) ^ 2) := by
  obtain ⟨s, hs⟩ := (isSquare_iff_exists_sq _).mp hs
  have hA : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hB : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hs' : (s : ℚ) ^ 2 = (a : ℚ) ^ 4 + 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4 := by
    unfold Q at hs
    exact_mod_cast hs.symm
  have hw : ((s : ℚ) / (a : ℚ) ^ 2) ^ 2 =
      1 + 10 * ((b : ℚ) / a) ^ 2 + 5 * ((b : ℚ) / a) ^ 4 := by
    field_simp
    linear_combination hs'
  obtain ⟨he, hU, hV, hr, _⟩ := Quintic.quartic_to_ec (div_ne_zero hB hA) (by norm_num) hw
  refine ⟨s, _, _, hs, (E0_nonsingular_iff _ _).mpr ?_, hU, hV, hr, ?_⟩
  · norm_num at he ⊢
    exact he
  · field_simp
    ring

end CyclotomicForms.Section10
