import CyclotomicForms.Section3.Cutoff

/-!
# Section 3. Summing the finite local gains

These sums specialize the left side of the cyclic comparison to the proposed
local gains. The two gain bounds below remain hypotheses. In particular,
the comparison itself and local admissibility are not assumed as axioms.
-/

namespace CyclotomicForms.Section3

open Real Finset

noncomputable section

private theorem log_sum (a : ℤ) {s : Finset ℕ} (ha : a.natAbs.factorization.support ⊆ s) :
    ∑ ℓ ∈ s, (a.natAbs.factorization ℓ : ℝ) * log ℓ = log (|a| : ℤ) := by
  rw [← Int.natCast_natAbs, Int.cast_natCast, log_nat_eq_sum_factorization]
  unfold Finsupp.sum
  symm
  apply Finset.sum_subset ha
  intro ℓ _ hℓ
  have hz : a.natAbs.factorization ℓ = 0 := Finsupp.notMem_support_iff.mp hℓ
  simp [hz]

private theorem delta_sum {s : Finset ℕ} {k : ℕ} (h : k ∈ s) (c : ℝ) :
    ∑ ℓ ∈ s, (if ℓ = k then c else 0) * log ℓ = c * log k := by
  simp [ite_mul, h]

def oddSupport (p : ℕ) (z : ℤ) : Finset ℕ :=
  insert p (insert 2 (insert 3 z.natAbs.factorization.support))

def oddGain (p q ε : ℕ) (z : ℤ) (ℓ : ℕ) : ℝ :=
  oddRate q * q * (z.natAbs.factorization ℓ : ℝ) +
    (if ℓ = p then oddRate q * ε else 0) - (if ℓ = 2 then 1 else 0) -
    (if ℓ = 3 then 1 / 2 else 0)

theorem odd_gain_sum (p q ε : ℕ) (z : ℤ) :
    ∑ ℓ ∈ oddSupport p z, oddGain p q ε z ℓ * log ℓ =
      oddRate q * ((q : ℝ) * log (|z| : ℤ) + ε * log p) - log 2 - log 3 / 2 := by
  have hp : p ∈ oddSupport p z := by simp [oddSupport]
  have h2 : 2 ∈ oddSupport p z := by simp [oddSupport]
  have h3 : 3 ∈ oddSupport p z := by simp [oddSupport]
  have hz : z.natAbs.factorization.support ⊆ oddSupport p z := by
    intro a ha
    simp only [oddSupport, mem_insert]
    exact Or.inr (Or.inr (Or.inr ha))
  simp only [oddGain, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib,
    delta_sum hp, delta_sum h2, delta_sum h3]
  rw [show (∑ ℓ ∈ oddSupport p z, oddRate q * q * (z.natAbs.factorization ℓ : ℝ) * log ℓ) =
    oddRate q * q * log (|z| : ℤ) by
      rw [← log_sum z hz, Finset.mul_sum]
      simp only [mul_assoc]]
  push_cast
  ring

/-- The targeted specialization of the cyclic comparison to the §3.1 gains. -/
def OddGainBound (p q ε : ℕ) (X z : ℤ) : Prop :=
  ∑ ℓ ∈ oddSupport p z, oddGain p q ε z ℓ * log ℓ ≤
    max 9 (p * log X / 3 + log 2) + log (√3) + max 0 (log 6 + B 4)

theorem OddGainBound.comparison {p q ε : ℕ} {X z : ℤ} (h : OddGainBound p q ε X z) :
    OddComparison p q ε X z := by
  unfold OddGainBound at h
  rw [odd_gain_sum] at h
  exact h

/-- A prime occurring to order one in X^p + y^p must divide X + y.
This includes ℓ = p, since ε = 1 forces p to divide X + y. -/
theorem square_single_order {p ε ℓ : ℕ} {x y z : ℤ} (hs : IsSolution p x y z ε 2)
    (h : (x ^ p + y ^ p).natAbs.factorization ℓ = 1) :
    1 ≤ (x + y).natAbs.factorization ℓ := by
  have hu : (x + y).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hs.add_ne_zero
  have hz : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hs.z_ne_zero
  rw [← add_mul_F hs.hodd, hs.heq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_pow, Int.natAbs_natCast, Nat.factorization_mul hu
      (mul_ne_zero (pow_ne_zero ε hs.hp.ne_zero) (pow_ne_zero 2 hz)),
    Nat.factorization_mul (pow_ne_zero ε hs.hp.ne_zero) (pow_ne_zero 2 hz),
    hs.hp.factorization_pow, Nat.factorization_pow, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul] at h
  by_cases hℓ : p = ℓ
  · subst ℓ
    rw [Finsupp.single_eq_same] at h
    rcases hs.hε with he | he
    · omega
    exact hs.hp.factorization_pos_of_dvd hu (Int.natCast_dvd.mp (hs.epsilon_eq_one_iff.mp he))
  rw [Finsupp.single_eq_of_ne (Ne.symm hℓ)] at h
  omega

def squareSupport (p : ℕ) (x y : ℤ) : Finset ℕ :=
  insert 3 ((max |x| |y|).natAbs.factorization.support ∪
    (x + y).natAbs.factorization.support ∪ (x ^ p + y ^ p).natAbs.factorization.support)

def squareGain (p : ℕ) (x y : ℤ) (ℓ : ℕ) : ℝ :=
  squareRate p * p * ((max |x| |y|).natAbs.factorization ℓ : ℝ) -
    (if ℓ = 3 then 1 / 2 else 0) -
    (if (x ^ p + y ^ p).natAbs.factorization ℓ = 1 then 1 / 2 else 0)

private theorem single_order_loss {p ε : ℕ} {x y z : ℤ} (hs : IsSolution p x y z ε 2)
    (s : Finset ℕ) (hS : (x + y).natAbs.factorization.support ⊆ s) :
    ∑ ℓ ∈ s, (if (x ^ p + y ^ p).natAbs.factorization ℓ = 1 then (1 / 2 : ℝ) else 0) *
      log ℓ ≤ log (|x + y| : ℤ) / 2 := by
  rw [← log_sum _ hS, Finset.sum_div]
  apply Finset.sum_le_sum
  intro ℓ _
  have hl : 0 ≤ log ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with he | he
    · simp [he]
    exact log_nonneg (by exact_mod_cast he)
  split
  · rename_i he
    have hv : (1 : ℝ) ≤ (x + y).natAbs.factorization ℓ := by
      exact_mod_cast square_single_order hs he
    linarith only [mul_le_mul_of_nonneg_right hv hl]
  · rw [zero_mul]
    positivity

theorem square_gain_sum {p ε : ℕ} {x y z : ℤ} (hs : IsSolution p x y z ε 2) :
    squareRate p * p * log (max |x| |y| : ℤ) - log 3 / 2 - log (|x + y| : ℤ) / 2 ≤
      ∑ ℓ ∈ squareSupport p x y, squareGain p x y ℓ * log ℓ := by
  have h3 : 3 ∈ squareSupport p x y := by simp [squareSupport]
  have hx : (max |x| |y|).natAbs.factorization.support ⊆ squareSupport p x y := by
    intro a ha
    simp only [squareSupport, mem_insert, mem_union]
    exact Or.inr (Or.inl (Or.inl ha))
  have hxy : (x + y).natAbs.factorization.support ⊆ squareSupport p x y := by
    intro a ha
    simp only [squareSupport, mem_insert, mem_union]
    exact Or.inr (Or.inl (Or.inr ha))
  have hm := log_sum _ hx
  rw [abs_of_nonneg ((abs_nonneg _).trans (le_max_left |x| |y|))] at hm
  simp only [squareGain, sub_mul, sum_sub_distrib, delta_sum h3]
  rw [show (∑ ℓ ∈ squareSupport p x y,
      squareRate p * p * ((max |x| |y|).natAbs.factorization ℓ : ℝ) * log ℓ) =
    squareRate p * p * log (max |x| |y| : ℤ) by
      rw [← hm, Finset.mul_sum]
      simp only [mul_assoc]]
  have hsum := single_order_loss hs _ hxy
  push_cast at hsum ⊢
  linarith only [hsum]

/-- The targeted specialization of the cyclic comparison to the §3.2 gains. -/
def SquareGainBound (p : ℕ) (x y : ℤ) : Prop :=
  ∑ ℓ ∈ squareSupport p x y, squareGain p x y ℓ * log ℓ ≤
    max ((p : ℝ) / 3 * log (max |x| |y| : ℤ) + 4 / 3 * log 2) (9 + 2 / 3 * log 2) +
      log (√3) + max 0 (log 3 + B (squareT p))

theorem SquareGainBound.comparison {p ε : ℕ} {x y z : ℤ} (hs : IsSolution p x y z ε 2)
    (h : SquareGainBound p x y) : SquareComparison p x y :=
  (square_gain_sum hs).trans h

theorem odd_cutoff_of_gains {p q ε : ℕ} {x y z : ℤ} (hs : IsSolution p x y z ε q)
    (hn : |x| ≠ |y|) (hp : 11 ≤ p) (hq : 3 ≤ q)
    (h : OddGainBound p q ε (max |x| |y|) z) :
    p < oddLimit q ∧ max |x| |y| < oddCap p q :=
  odd_solution_cutoff hs hn hp hq (h.comparison.bound hs hn)

theorem square_cutoff_of_gains {p ε : ℕ} {x y z : ℤ} (hs : IsSolution p x y z ε 2)
    (hn : |x| ≠ |y|) (hp : 29 ≤ p) (h : SquareGainBound p x y) :
    p < 157 ∧ max |x| |y| < squareCap p :=
  square_solution_cutoff hs hn hp ((h.comparison hs).bound hs)


theorem odd_gain_outside {p q ε ℓ : ℕ} {z : ℤ} (h : ℓ ∉ oddSupport p z) :
    oddGain p q ε z ℓ = 0 := by
  simp only [oddSupport, mem_insert, not_or] at h
  have hz := Finsupp.notMem_support_iff.mp h.2.2.2
  simp [oddGain, h.1, h.2.1, h.2.2.1, hz]

theorem square_gain_outside {p ℓ : ℕ} {x y : ℤ} (h : ℓ ∉ squareSupport p x y) :
    squareGain p x y ℓ = 0 := by
  simp only [squareSupport, mem_insert, mem_union, not_or] at h
  have hx := Finsupp.notMem_support_iff.mp h.2.1.1
  have hy := Finsupp.notMem_support_iff.mp h.2.2
  simp [squareGain, h.1, hx, hy]

theorem odd_support_prime {p ℓ : ℕ} {z : ℤ} (hp : p.Prime) (h : ℓ ∈ oddSupport p z) :
    ℓ.Prime := by
  simp only [oddSupport, mem_insert] at h
  rcases h with rfl | rfl | rfl | h
  · exact hp
  · norm_num
  · norm_num
  simp at h
  exact h.1

theorem square_support_prime {p ℓ : ℕ} {x y : ℤ} (h : ℓ ∈ squareSupport p x y) :
    ℓ.Prime := by
  simp only [squareSupport, mem_insert, mem_union] at h
  rcases h with rfl | ((h | h) | h)
  · norm_num
  all_goals simp at h; exact h.1

end
end CyclotomicForms.Section3
