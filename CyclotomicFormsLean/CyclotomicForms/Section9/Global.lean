import CyclotomicForms.Section9.FlagRates

/-!
# Section 9. Summation over primes and the four conjugate triples

The input data specify the two families of orders, the norm identities,
and a gain at each prime. All values arise at a fixed extension of the
rational prime, with the conjugates indexed by Fin 4. The cyclic comparison
is passed separately as an upper bound on the finite sum.
-/

namespace CyclotomicForms.Section9

open Real Finset
open CyclotomicForms.Section3

noncomputable section

/-- A zero order contributes no active score. -/
def activeScore (q : ℕ) (ρ m : ℝ) : ℝ :=
  if m = 0 then 0 else flagScore (row q).T ρ 0 (m / 2) (m / 2 - 1)

/-- The two families correspond to the B and C terms respectively. -/
def averageScore (q : ℕ) (M N : Fin 4 → ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  (∑ i : Fin 4, (activeScore q shortRho (M i ℓ) + activeScore q longRho (N i ℓ))) / 4

structure GainData (q : ℕ) (z : ℤ) (S : Finset ℕ) (M N : Fin 4 → ℕ → ℝ)
    (G : ℕ → ℝ) : Prop where
  prime : ∀ ℓ ∈ S, Nat.Prime ℓ
  outside : ∀ {ℓ}, ℓ ∉ S → G ℓ = 0
  three : 3 ∈ S
  five : 5 ∈ S
  support : z.natAbs.factorization.support ⊆ S
  orderB : ∀ ℓ ∈ S, ∀ i, M i ℓ = 0 ∨ (q : ℝ) ≤ M i ℓ
  orderC : ∀ ℓ ∈ S, ∀ i, N i ℓ = 0 ∨ (q : ℝ) ≤ N i ℓ
  normB : ∀ ℓ ∈ S, ∑ i : Fin 4, M i ℓ = q * (z.natAbs.factorization ℓ : ℝ)
  normC : ∀ ℓ ∈ S, ∑ i : Fin 4, N i ℓ = q * (z.natAbs.factorization ℓ : ℝ)
  gain : ∀ ℓ ∈ S, averageScore q M N ℓ - (if ℓ = 3 then 1 / 2 else 0) -
    (if ℓ = 5 then 3 / 4 else 0) ≤ G ℓ

variable {q : ℕ} {X z : ℤ} {S : Finset ℕ} {M N : Fin 4 → ℕ → ℝ} {G : ℕ → ℝ}

private theorem short_score_lower (hq : 5 ≤ q) {m : ℝ} (hm : m = 0 ∨ (q : ℝ) ≤ m) :
    (row q).b₀ * m ≤ activeScore q shortRho m := by
  by_cases h : m = 0
  · simp [activeScore, h]
  rw [activeScore, ite_eq_right h]
  exact (row_score_bounds hq (hm.resolve_left h)).1.le

private theorem long_score_lower (hq : 5 ≤ q) {m : ℝ} (hm : m = 0 ∨ (q : ℝ) ≤ m) :
    (row q).b₁ * m ≤ activeScore q longRho m := by
  by_cases h : m = 0
  · simp [activeScore, h]
  rw [activeScore, ite_eq_right h]
  exact (row_score_bounds hq (hm.resolve_left h)).2.le

theorem average_lower (hq : 5 ≤ q) (hd : GainData q z S M N G) {ℓ : ℕ} (hℓ : ℓ ∈ S) :
    (row q).rate * q / 4 * z.natAbs.factorization ℓ ≤ averageScore q M N ℓ := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin 4) _ =>
    add_le_add (short_score_lower hq (hd.orderB ℓ hℓ i))
      (long_score_lower hq (hd.orderC ℓ hℓ i)))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hd.normB ℓ hℓ, hd.normC ℓ hℓ] at h
  unfold HeightRow.rate averageScore
  linarith only [h]

private theorem delta_log {k : ℕ} (h : k ∈ S) (c : ℝ) :
    ∑ ℓ ∈ S, (if ℓ = k then c else 0) * log ℓ = c * log k := by
  simp [ite_mul, h]

private theorem support_log (h : z.natAbs.factorization.support ⊆ S) :
    ∑ ℓ ∈ S, (z.natAbs.factorization ℓ : ℝ) * log ℓ = log (|z| : ℤ) := by
  rw [← Int.natCast_natAbs, Int.cast_natCast, log_nat_eq_sum_factorization]
  unfold Finsupp.sum
  symm
  apply Finset.sum_subset h
  intro ℓ _ hℓ
  have hz := Finsupp.notMem_support_iff.mp hℓ
  simp [hz]

theorem gain_sum_lower (hq : 5 ≤ q) (hd : GainData q z S M N G) :
    (row q).rate * (q * log (|z| : ℤ) / 4) - log 3 / 2 - 3 / 4 * log 5 ≤
      ∑ ℓ ∈ S, G ℓ * log ℓ := by
  have h : ∑ ℓ ∈ S, ((row q).rate * q / 4 * z.natAbs.factorization ℓ -
      (if ℓ = 3 then 1 / 2 else 0) - (if ℓ = 5 then 3 / 4 else 0)) * log ℓ ≤
      ∑ ℓ ∈ S, G ℓ * log ℓ := by
    apply Finset.sum_le_sum
    intro ℓ hℓ
    have hl := log_nonneg (by exact_mod_cast (hd.prime ℓ hℓ).one_lt.le : (1 : ℝ) ≤ ℓ)
    apply mul_le_mul_of_nonneg_right _ hl
    exact (sub_le_sub_right (sub_le_sub_right (average_lower hq hd hℓ) _) _).trans (hd.gain ℓ hℓ)
  simp only [sub_mul, sum_sub_distrib, delta_log hd.three, delta_log hd.five] at h
  rw [show (∑ ℓ ∈ S, (row q).rate * q / 4 * z.natAbs.factorization ℓ * log ℓ) =
      (row q).rate * q / 4 * log (|z| : ℤ) by
    rw [← support_log hd.support, Finset.mul_sum]
    simp only [mul_assoc]] at h
  push_cast at h ⊢
  linarith only [h]

theorem comparison_of_sum (hq : 5 ≤ q) (hd : GainData q z S M N G)
    (hc : ∑ ℓ ∈ S, G ℓ * log ℓ ≤
      max 9 (log 2 + (log (31 / 10) + log X) / 3) + log (√3) +
      max 0 (log 12 + B (row q).T)) : Comparison q X z :=
  (gain_sum_lower hq hd).trans hc

theorem log_height_of_sum {ε : ℕ} {x y : ℤ} (hs : IsSolution 5 x y z ε q)
    (hn : |x| ≠ |y|) (hq : 5 ≤ q) (hd : GainData q z S M N G)
    (hc : ∑ ℓ ∈ S, G ℓ * log ℓ ≤
      max 9 (log 2 + (log (31 / 10) + log (max |x| |y| : ℤ)) / 3) + log (√3) +
      max 0 (log 12 + B (row q).T)) : log (max |x| |y| : ℤ) < logCap q :=
  log_height hs hn hq (comparison_of_sum hq hd hc)

end
end CyclotomicForms.Section9
