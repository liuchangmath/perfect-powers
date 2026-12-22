import CyclotomicForms.Section3.LocalScores

/-!
# Section 3.1. Jet estimates for the signed odd cover

The square of the ratio is rational. At ordinary primes its derivative costs
at most one order when one coordinate has positive valuation, and none for
two units. Extraction of the square root costs one additional order at 2.
-/

namespace CyclotomicForms.Section3

open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cyclic

noncomputable section

variable {p q ε : ℕ} {x y z : ℤ} {ℓ : Nat.Primes} {r : PadicAlgCl ℓ.val}

def localOrder (ℓ : Nat.Primes) (x : ℤ) : ℝ := x.natAbs.factorization ℓ.val

theorem order_nonneg (ℓ : Nat.Primes) (x : ℤ) : 0 ≤ localOrder ℓ x :=
  Nat.cast_nonneg _

theorem order_zero (h : ¬ (ℓ.val : ℤ) ∣ x) : localOrder ℓ x = 0 := by
  unfold localOrder
  rw [Nat.factorization_eq_zero_of_not_dvd (mt Int.natCast_dvd.mpr h), Nat.cast_zero]

theorem order_pos (hx : x ≠ 0) (h : (ℓ.val : ℤ) ∣ x) : 1 ≤ localOrder ℓ x := by
  have hv : 1 ≤ x.natAbs.factorization ℓ.val :=
    ℓ.property.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hx) (Int.natCast_dvd.mp h)
  unfold localOrder
  exact_mod_cast hv

theorem int_jet (ℓ : Nat.Primes) (hx : x ≠ 0) :
    JExact (x : PadicAlgCl ℓ.val) (localOrder ℓ x) (localOrder ℓ x - 1) := by
  unfold localOrder
  rw [Nat.factorization_def _ ℓ.property]
  exact JExact.intCast hx

theorem unit_jet (hx : x ≠ 0) (h : ¬ (ℓ.val : ℤ) ∣ x) :
    JExact (x : PadicAlgCl ℓ.val) 0 (0 - 0) := by
  have hv := (int_jet ℓ hx).val
  rw [order_zero h] at hv
  exact ((JBound.intCast x).exact hv).mono (by norm_num)

theorem two_val (ℓ : Nat.Primes) :
    VExact ℓ.val ((↑(2 : ℕ)) : PadicAlgCl ℓ.val) (if ℓ.val = 2 then 1 else 0) := by
  rw [Nat.cast_ofNat]
  exact VExact.two

private theorem odd_inactive_unit
    (hs : IsSolution p x y z ε q) (hr : r^2 = -(x : PadicAlgCl ℓ.val)^p / (y : PadicAlgCl ℓ.val)^p)
    (hx : ¬ (ℓ.val : ℤ) ∣ x) (hy : ¬ (ℓ.val : ℤ) ∣ y) {g : ℝ}
    (hg : g ≤ -(if ℓ.val = 2 then 1 else 0) - (if ℓ.val = 3 then 1 / 2 else 0)) :
    PairGain ℓ r g := by
  have hj := (((unit_jet hs.x_ne_zero hx).pow_loss p).neg).div_loss
    ((unit_jet hs.y_ne_zero hy).pow_loss p)
  rw [← hr] at hj
  have hv := hj.of_pow (two_val ℓ)
  simp only [mul_zero, sub_zero, zero_div] at hv
  exact pair_inactive (m := 0) (D := if ℓ.val = 2 then 1 else 0) hv
    (by split <;> norm_num) (by simp) hg

theorem coprime_not_both (hc : Int.gcd x y = 1) (hx : (ℓ.val : ℤ) ∣ x) :
    ¬ (ℓ.val : ℤ) ∣ y := by
  intro hy
  have hu : ℓ.val ∣ Int.gcd x y := Nat.dvd_gcd (Int.natCast_dvd.mp hx) (Int.natCast_dvd.mp hy)
  rw [hc] at hu
  exact ℓ.property.ne_one (Nat.eq_one_of_dvd_one hu)

theorem odd_inactive (hs : IsSolution p x y z ε q) (hp : 7 ≤ p)
    (hr : r^2 = -(x : PadicAlgCl ℓ.val)^p / (y : PadicAlgCl ℓ.val)^p)
    (hz : ¬ (ℓ.val : ℤ) ∣ z) (he : ℓ.val = p → ε = 0) :
    PairGain ℓ r (oddGain p q ε z ℓ.val) := by
  have hg : oddGain p q ε z ℓ.val ≤
      -(if ℓ.val = 2 then 1 else 0) - (if ℓ.val = 3 then 1 / 2 else 0) := by
    have hv := order_zero hz
    unfold localOrder at hv
    unfold oddGain
    rw [hv]
    by_cases h : ℓ.val = p
    · simp [h, he h]
    · simp [h]
  by_cases hu : ¬ (ℓ.val : ℤ) ∣ x ∧ ¬ (ℓ.val : ℤ) ∣ y
  · exact odd_inactive_unit hs hr hu.1 hu.2 hg
  have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp
  have hm : 1 ≤ |((p : ℝ) * localOrder ℓ x - p * localOrder ℓ y) / 2| / 3 := by
    by_cases hx : (ℓ.val : ℤ) ∣ x
    · have hy := coprime_not_both hs.hcop hx
      rw [order_zero hy, mul_zero, sub_zero, abs_of_nonneg (by
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (order_nonneg ℓ x)) (by norm_num))]
      have h := mul_le_mul hp' (order_pos hs.x_ne_zero hx) (by norm_num) (Nat.cast_nonneg p)
      linarith only [h]
    · have hy : (ℓ.val : ℤ) ∣ y := by by_contra h'; exact hu ⟨hx, h'⟩
      rw [order_zero hx, mul_zero, zero_sub, neg_div, abs_neg, abs_of_nonneg (by
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (order_nonneg ℓ y)) (by norm_num))]
      have h := mul_le_mul hp' (order_pos hs.y_ne_zero hy) (by norm_num) (Nat.cast_nonneg p)
      linarith only [h]
  have hj := (((int_jet ℓ hs.x_ne_zero).pow_loss p).neg).div_loss
    ((int_jet ℓ hs.y_ne_zero).pow_loss p)
  rw [← hr] at hj
  have hv := hj.of_pow (two_val ℓ)
  rw [Nat.cast_ofNat, sub_sub] at hv
  exact pair_inactive hv (by split <;> norm_num) (add_le_add_left hm _) hg

def contactOrder (ℓ : Nat.Primes) (p q ε : ℕ) (x y z : ℤ) : ℝ :=
  localOrder ℓ (x + y) +
    (ε * (if ℓ.val = p then 1 else 0 : ℝ) + q * localOrder ℓ z)

theorem odd_contact_jet (hs : IsSolution p x y z ε q)
    (hr : r^2 = -(x : PadicAlgCl ℓ.val)^p / (y : PadicAlgCl ℓ.val)^p)
    (hy : ¬ (ℓ.val : ℤ) ∣ y) :
    JExact (r^2 - 1) (contactOrder ℓ p q ε x y z) (contactOrder ℓ p q ε x y z - 1) := by
  have hp : JExact (p : PadicAlgCl ℓ.val) (if ℓ.val = p then 1 else 0)
      ((if ℓ.val = p then 1 else 0) - 1) := by
    exact ((JBound.natCast p).exact (VExact.prime hs.hp)).mono (by split <;> norm_num)
  have hu := (int_jet ℓ hs.add_ne_zero).mul_loss
    ((hp.pow_loss ε).mul_loss ((int_jet ℓ hs.z_ne_zero).pow_loss q))
  have hv := (int_jet ℓ hs.y_ne_zero).pow_loss p
  rw [order_zero hy, mul_zero] at hv
  have hj := hu.neg.div_loss hv
  rw [sub_zero, Int.cast_add] at hj
  have he : (x : PadicAlgCl ℓ.val)^p + (y : PadicAlgCl ℓ.val)^p =
      ((x : PadicAlgCl ℓ.val) + y) * ((p : PadicAlgCl ℓ.val)^ε * (z : PadicAlgCl ℓ.val)^q) := by
    exact_mod_cast (show x^p + y^p = (x + y) * ((p : ℤ)^ε * z^q) by
      rw [← add_mul_F hs.hodd, hs.heq])
  have hne : (y : PadicAlgCl ℓ.val)^p ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hs.y_ne_zero)
  rw [← he] at hj
  rw [hr, div_sub_one hne, show -(x : PadicAlgCl ℓ.val)^p - (y : PadicAlgCl ℓ.val)^p =
    -((x : PadicAlgCl ℓ.val)^p + (y : PadicAlgCl ℓ.val)^p) by ring]
  exact hj

theorem odd_active_z (hs : IsSolution p x y z ε q) (hp : 7 ≤ p) (hq : 3 ≤ q)
    (hr : r^2 = -(x : PadicAlgCl ℓ.val)^p / (y : PadicAlgCl ℓ.val)^p)
    (hz : (ℓ.val : ℤ) ∣ z) :
    PairGain ℓ r (oddGain p q ε z ℓ.val) := by
  have hv := hs.prime_factor_modEq_one ℓ.property hz
  have hd := (Nat.modEq_iff_dvd' ℓ.property.one_lt.le).mp hv.symm
  have hu := Nat.le_of_dvd (Nat.sub_pos_of_lt ℓ.property.one_lt) hd
  have h2 : ℓ.val ≠ 2 := by omega
  have h3 : ℓ.val ≠ 3 := by omega
  have hne : ℓ.val ≠ p := by omega
  have hy := hs.swap.not_dvd_x ℓ.property hz
  have hm : contactOrder ℓ p q ε x y z = q * localOrder ℓ z := by
    simp [contactOrder, order_zero (hs.not_dvd_sum ℓ.property hz), hne]
  have hjet := odd_contact_jet hs hr hy
  rw [hm] at hjet
  have ht : (q : ℝ) ≤ q * localOrder ℓ z :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (order_pos hs.z_ne_zero hz)
  apply pair_active h2 h3 (by omega : 2 ≤ q) ht hjet
  have hb := mul_le_mul_of_nonneg_left (odd_rate_lt hq).le ((Nat.cast_nonneg q).trans ht)
  simp only [oddGain, hne, h2, h3, ↓reduceIte, add_zero, sub_zero]
  unfold localOrder at hb ⊢
  linarith only [hb]

theorem odd_active_index (hs : IsSolution p x y z ε q) (hp : 7 ≤ p)
    (hr : r^2 = -(x : PadicAlgCl ℓ.val)^p / (y : PadicAlgCl ℓ.val)^p)
    (he : ℓ.val = p) (hε : ε = 1) :
    PairGain ℓ r (oddGain p q ε z ℓ.val) := by
  have h2 : ℓ.val ≠ 2 := by omega
  have h3 : ℓ.val ≠ 3 := by omega
  have hz : ¬ (ℓ.val : ℤ) ∣ z := by rw [he]; exact hs.prime_not_dvd_z
  have hsum : (ℓ.val : ℤ) ∣ x + y := by rw [he]; exact hs.epsilon_eq_one_iff.mp hε
  have hy := not_dvd_left_of_dvd_sum ℓ.property hs.swap.hcop
    (show (ℓ.val : ℤ) ∣ y + x by rwa [add_comm])
  have hm : 2 ≤ contactOrder ℓ p q ε x y z := by
    unfold contactOrder
    rw [hε, ite_eq_left he, order_zero hz, Nat.cast_one, mul_zero]
    linarith only [order_pos hs.add_ne_zero hsum]
  apply pair_active h2 h3 (Q := 2) le_rfl (by simpa using hm) (odd_contact_jet hs hr hy)
  have hv := order_zero hz
  unfold localOrder at hv
  rw [oddGain, hv, ite_eq_left he, ite_eq_right h2, ite_eq_right h3, hε, Nat.cast_one]
  simpa [hε] using (odd_rate_at_index hm q).le

theorem odd_pair (hs : IsSolution p x y z ε q) (hp : 7 ≤ p) (hq : 3 ≤ q)
    (hr : r^2 = -(x : PadicAlgCl ℓ.val)^p / (y : PadicAlgCl ℓ.val)^p) :
    PairGain ℓ r (oddGain p q ε z ℓ.val) := by
  by_cases hz : (ℓ.val : ℤ) ∣ z
  · exact odd_active_z hs hp hq hr hz
  by_cases he : ℓ.val = p ∧ ε = 1
  · exact odd_active_index hs hp hr he.1 he.2
  exact odd_inactive hs hp hr hz (fun h => hs.hε.resolve_right (fun hε => he ⟨h, hε⟩))

/-- The odd-cover finite-place condition is automatic for every solution
in the range of §3.1. -/
theorem odd_local (hs : IsSolution p x y z ε q) (hp : 7 ≤ p) (hq : 3 ≤ q) :
    OddLocal p q ε x y z := by
  apply OddLocal.of_scores hs.hcop
  intro a b ha hb ℓ σ
  have hr : (σ a / σ b)^2 = -(x : PadicAlgCl ℓ.val)^p / (y : PadicAlgCl ℓ.val)^p := by
    rw [div_pow, ← map_pow, ← map_pow, ha, hb, map_neg, map_pow, map_pow,
      map_intCast, map_intCast]
  obtain ⟨u, v, hu, hv, hsum⟩ := odd_pair hs hp hq hr
  refine ⟨fun i => if i then u else v, ?_, hsum⟩
  intro i
  cases i
  · simpa [signedRoot, neg_div] using hv
  · simpa [signedRoot] using hu

end
end CyclotomicForms.Section3
