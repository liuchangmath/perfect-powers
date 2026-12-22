import CyclotomicForms.Section3.OddJets

/-!
# Section 3.2. Local estimates for the square cover

We work with any square roots in the local algebraic closure. The factor 2
in the two contact formulas cancels the derivative loss from extracting a
square root at 2. When the second coordinate is not a unit, the imported
square peeling lemma separates the signs.
-/

namespace CyclotomicForms.Section3

open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cyclic
open Real

noncomputable section

variable {ℓ : Nat.Primes} {s t r : PadicAlgCl ℓ.val} {p ε : ℕ} {x y z : ℤ} {m D : ℝ}

def twoOrder (ℓ : Nat.Primes) : ℝ := if ℓ.val = 2 then 1 else 0

def singleLoss (ℓ : Nat.Primes) (Y : ℤ) : ℝ :=
  if Y.natAbs.factorization ℓ.val = 1 then 1 / 2 else 0

theorem singleLoss_bounds (ℓ : Nat.Primes) (Y : ℤ) :
    0 ≤ singleLoss ℓ Y ∧ singleLoss ℓ Y ≤ 1 := by
  unfold singleLoss
  split <;> norm_num

theorem root_jet (h : JExact (s^2) m (m - D)) :
    JExact s (m / 2) (m / 2 - D - twoOrder ℓ) := by
  simpa only [Nat.cast_ofNat, twoOrder] using h.of_pow (two_val ℓ)

theorem root_unit_jet {Y : ℤ} (hne : Y ≠ 0) (hY : ¬ (ℓ.val : ℤ) ∣ Y)
    (hs : s^2 = (Y : PadicAlgCl ℓ.val)) : JExact s 0 (0 - twoOrder ℓ) := by
  have hj := unit_jet hne hY
  rw [← hs] at hj
  simpa only [zero_div, sub_zero] using root_jet hj

theorem root_bound {Y : ℤ} (hne : Y ≠ 0) (hs : s^2 = (Y : PadicAlgCl ℓ.val)) :
    JBound s 0 (0 - singleLoss ℓ Y - twoOrder ℓ) := by
  by_cases hY : (ℓ.val : ℤ) ∣ Y
  · have hj := int_jet ℓ hne
    rw [← hs] at hj
    have h1 := ℓ.property.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hne)
      (Int.natCast_dvd.mp hY)
    apply (root_jet hj).bound.mono (by linarith only [order_nonneg ℓ Y])
    unfold singleLoss localOrder
    split
    · rename_i hv
      rw [hv, Nat.cast_one]
      linarith
    · have hv : (2 : ℝ) ≤ Y.natAbs.factorization ℓ.val := by
        exact_mod_cast (by omega : 2 ≤ Y.natAbs.factorization ℓ.val)
      linarith only [hv]
  · exact (root_unit_jet hne hY hs).bound.mono le_rfl
      (by linarith only [(singleLoss_bounds ℓ Y).1])

/-- The factor 2 compensates for the wild loss in both numerator and denominator. -/
theorem twice_div_jet (hD : 0 ≤ D) (hu : JBound s m (m - D - twoOrder ℓ))
    (hv : JExact t 0 (0 - D - twoOrder ℓ)) :
    JBound (2 * s / t) m (m - D) := by
  have h2 : JExact (2 : PadicAlgCl ℓ.val) (twoOrder ℓ) 0 :=
    (show JBound (2 : PadicAlgCl ℓ.val) 0 0 by simpa using
      (JBound.natCast (p := ℓ.val) 2)).exact VExact.two
  have hw : 0 ≤ twoOrder ℓ := by unfold twoOrder; split <;> norm_num
  apply ((h2.bound.mul hu).div hv).mono
  · linarith only [hw]
  apply le_min
  · linarith
  · rw [neg_zero, zero_add]
    exact le_min (by linarith) (by linarith)

private theorem unit_pair (hs : JBound s 0 D) (ht : JBound t 0 D)
    (hu : VExact ℓ.val (s^2 - t^2) 0) :
    JExact (s + t) 0 D ∧ JExact (s - t) 0 D := by
  have ha := (hs.add ht).val
  have hb := (hs.sub ht).val
  rw [sq_sub_sq] at hu
  simp only [VExact, VBound, norm_mul, neg_zero, rpow_zero] at ha hb hu
  have hv := mul_le_mul_of_nonneg_left hb (norm_nonneg (s + t))
  have hw := mul_le_mul_of_nonneg_right ha (norm_nonneg (s - t))
  rw [hu, mul_one] at hv
  rw [hu, one_mul] at hw
  exact ⟨(hs.add ht).exact (by simpa [VExact] using ha.antisymm hv),
    (hs.sub ht).exact (by simpa [VExact] using hb.antisymm hw)⟩

theorem square_jet_unit_y (h : IsSolution p x y z ε 2)
    (hs : s^2 = (x : PadicAlgCl ℓ.val)^p + (y : PadicAlgCl ℓ.val)^p)
    (ht : t^2 = (x : PadicAlgCl ℓ.val)^p) (hy : ¬ (ℓ.val : ℤ) ∣ y)
    (hD : singleLoss ℓ (x^p + y^p) ≤ D)
    (ht' : JBound t 0 (0 - D - twoOrder ℓ)) :
    JBound s 0 (0 - D - twoOrder ℓ) ∧
    JExact (s + t) 0 (0 - D - twoOrder ℓ) ∧ JExact (s - t) 0 (0 - D - twoOrder ℓ) := by
  have hne : x^p + y^p ≠ 0 := by
    rw [← add_mul_F h.hodd, h.heq]
    exact mul_ne_zero h.add_ne_zero
      (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h.hp.ne_zero)) (pow_ne_zero _ h.z_ne_zero))
  have hs' : s^2 = ((x^p + y^p : ℤ) : PadicAlgCl ℓ.val) := by push_cast; exact hs
  have hu := root_bound hne hs'
  have hv : VExact ℓ.val (s^2 - t^2) 0 := by
    rw [hs, ht, add_sub_cancel_left]
    simpa only [mul_zero] using ((unit_jet h.y_ne_zero hy).pow_loss p).val
  have hw : JBound s 0 (0 - D - twoOrder ℓ) :=
    hu.mono le_rfl (by linarith only [hD])
  exact ⟨hw, unit_pair hw ht' hv⟩

theorem square_jet_at_x (h : IsSolution p x y z ε 2)
    (hs : s^2 = (x : PadicAlgCl ℓ.val)^p + (y : PadicAlgCl ℓ.val)^p)
    (ht : t^2 = (x : PadicAlgCl ℓ.val)^p) (hx : (ℓ.val : ℤ) ∣ x) :
    JBound ((s + t) / (s - t) - 1) (p * localOrder ℓ x / 2) (p * localOrder ℓ x / 2 - 1) := by
  have hj := (int_jet ℓ h.x_ne_zero).pow_loss p
  rw [← ht] at hj
  have hm := root_jet hj
  have hm0 : 0 ≤ p * localOrder ℓ x / 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (order_nonneg ℓ x)) (by norm_num)
  have hy := coprime_not_both h.hcop hx
  have hu := square_jet_unit_y h hs ht hy (singleLoss_bounds _ _).2
    (hm.bound.mono hm0 (by linarith only [hm0]))
  rw [div_sub_one hu.2.2.val.ne, show s + t - (s - t) = 2 * t by ring]
  exact twice_div_jet (by norm_num) hm.bound hu.2.2

theorem square_jet_units (h : IsSolution p x y z ε 2)
    (hs : s^2 = (x : PadicAlgCl ℓ.val)^p + (y : PadicAlgCl ℓ.val)^p)
    (ht : t^2 = (x : PadicAlgCl ℓ.val)^p) (hx : ¬ (ℓ.val : ℤ) ∣ x)
    (hy : ¬ (ℓ.val : ℤ) ∣ y) :
    JExact ((s + t) / (s - t)) 0 (0 - singleLoss ℓ (x^p + y^p)) := by
  have ht' : t^2 = ((x^p : ℤ) : PadicAlgCl ℓ.val) := by push_cast; exact ht
  have ht₀ := root_unit_jet (pow_ne_zero p h.x_ne_zero)
    (mt (Nat.prime_iff_prime_int.mp ℓ.property).dvd_of_dvd_pow hx) ht'
  have hd := (singleLoss_bounds ℓ (x^p + y^p)).1
  obtain ⟨hu, ha, hb⟩ := square_jet_unit_y h hs ht hy le_rfl
    (ht₀.bound.mono le_rfl (by linarith only [hd]))
  have hv := twice_div_jet hd hu hb
  have he : (s + t) / (s - t) = 2 * s / (s - t) - 1 := by
    rw [div_sub_one hb.val.ne]
    ring
  have hm := hv.sub (JExact.one.bound.mono le_rfl (by linarith only [hd]))
  rw [← he] at hm
  exact hm.exact (by simpa only [sub_zero] using ha.val.div hb.val)

theorem square_jet_at_y (h : IsSolution p x y z ε 2) (hp : 23 ≤ p)
    (hs : s^2 = (x : PadicAlgCl ℓ.val)^p + (y : PadicAlgCl ℓ.val)^p)
    (ht : t^2 = (x : PadicAlgCl ℓ.val)^p) (hy : (ℓ.val : ℤ) ∣ y) :
    ∃ m : ℝ, 3 ≤ |m| ∧ JExact ((s + t) / (s - t)) m (m - 1) := by
  have hx := coprime_not_both h.swap.hcop hy
  have ht' : t^2 = ((x^p : ℤ) : PadicAlgCl ℓ.val) := by push_cast; exact ht
  have ht₀ := root_unit_jet (pow_ne_zero p h.x_ne_zero)
    (mt (Nat.prime_iff_prime_int.mp ℓ.property).dvd_of_dvd_pow hx) ht'
  have hw : twoOrder ℓ ≤ 1 := by unfold twoOrder; split <;> norm_num
  have hv : VExact ℓ.val (2 : PadicAlgCl ℓ.val) (twoOrder ℓ) := VExact.two
  have hj : JExact (s^2 - t^2) (p * localOrder ℓ y) (p * localOrder ℓ y - 1) := by
    rw [hs, ht, add_sub_cancel_left]
    exact (int_jet ℓ h.y_ne_zero).pow_loss p
  have hm : 23 ≤ p * localOrder ℓ y := by
    have hn := mul_le_mul (by exact_mod_cast hp : (23 : ℝ) ≤ p)
      (order_pos h.y_ne_zero hy) (by norm_num) (Nat.cast_nonneg _)
    simpa using hn
  have he := hj.peel_sq (ht₀.mono (by linarith only [hw])) hv
    (by linarith only [hw, hm]) (by linarith only [hw, hm])
  rcases he with ⟨hb, ha⟩ | ⟨ha, hb⟩
  · exact ⟨_, le_trans (by linarith only [hw, hm]) (neg_le_abs _), ha.div_loss hb⟩
  · exact ⟨_, le_trans (by linarith only [hw, hm]) (le_abs_self _), ha.div_loss hb⟩

theorem square_gain_normalized (p : ℕ) (ℓ : Nat.Primes) (hy : |y| < x) :
    squareGain p x y ℓ.val =
      squareRate p * (p * localOrder ℓ x) - (if ℓ.val = 3 then 1 / 2 else 0) -
        singleLoss ℓ (x^p + y^p) := by
  unfold squareGain singleLoss localOrder
  rw [abs_of_nonneg ((abs_nonneg _).trans hy.le), max_eq_left hy.le, mul_assoc]

theorem square_inactive (hxy : |y| < x) (hx : ¬ (ℓ.val : ℤ) ∣ x) (hr : JExact r m (m - D))
    (hD : 0 ≤ D) (hl : D ≤ |m| / 3 + singleLoss ℓ (x^p + y^p)) :
    Shape.hex.Local ℓ (squareT p) r (squareGain p x y ℓ.val) := by
  apply Shape.Local.inactive hr hD
  rw [square_gain_normalized p ℓ hxy, order_zero hx, mul_zero, mul_zero]
  have hh := (singleLoss_bounds ℓ (x^p + y^p)).1
  by_cases h3 : ℓ.val = 3 <;>
    simp only [Shape.vd, Shape.wild, Shape.n, Nat.cast_ofNat, h3, ↓reduceIte] <;>
      apply le_min <;> norm_num <;> linarith only [hh, hl]

theorem square_score (h : IsSolution p x y z ε 2) (hp : 23 ≤ p) (hxy : |y| < x)
    (hs : s^2 = (x : PadicAlgCl ℓ.val)^p + (y : PadicAlgCl ℓ.val)^p)
    (ht : t^2 = (x : PadicAlgCl ℓ.val)^p) :
    Shape.hex.Local ℓ (squareT p) ((s + t) / (s - t)) (squareGain p x y ℓ.val) := by
  by_cases hx : (ℓ.val : ℤ) ∣ x
  · have hm : (p : ℝ) ≤ p * localOrder ℓ x :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (order_pos h.x_ne_zero hx)
    apply square_active hp hm (square_jet_at_x h hs ht hx)
    rw [square_gain_normalized p ℓ hxy]
    exact sub_le_self _ (singleLoss_bounds _ _).1
  by_cases hy : (ℓ.val : ℤ) ∣ y
  · obtain ⟨m, hm, hj⟩ := square_jet_at_y h hp hs ht hy
    apply square_inactive hxy hx hj (by norm_num)
    linarith only [hm, (singleLoss_bounds ℓ (x^p + y^p)).1]
  exact square_inactive hxy hx (square_jet_units h hs ht hx hy)
    (singleLoss_bounds _ _).1 (by simp)

/-- All square-cover local scores follow from primitivity, the equation,
and the normalized size inequality. -/
theorem square_local (h : IsSolution p x y z ε 2) (hp : 23 ≤ p) (hxy : |y| < x) :
    SquareLocal p x y := by
  apply SquareLocal.of_scores h.hcop
  intro s t hs ht ℓ σ
  rw [map_add, map_sub]
  apply square_score h hp hxy
  · rw [← map_pow, hs, map_add, map_pow, map_pow, map_intCast, map_intCast]
  · rw [← map_pow, ht, map_pow, map_intCast]

end
end CyclotomicForms.Section3
