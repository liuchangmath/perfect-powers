import CyclotomicForms.Section10.PureDefs

/-! Sum the local scores over the prime divisors and bound the frame term
for the square cover. The estimate uses the untwisted equation. -/
namespace CyclotomicForms.Section10
open Real OAI.NumberTheory.Beal.Cyclic Section2 Section3 Finset

noncomputable section
variable {z x y : ℤ}

private theorem outside {ℓ : ℕ} (h : ℓ ∉ oddSupport 5 z) : pureGain z ℓ = 0 := by
  simp only [oddSupport, mem_insert, not_or] at h
  have hz := Finsupp.notMem_support_iff.mp h.2.2.2
  simp [pureGain, h.1, h.2.1, hz]

private theorem measured_gain (z : ℤ) :
    primeSum (primes (pureGain z)) =
    0.5679 * (5 * log (|z| : ℤ)) / 4 - log 2 - 3/4 * log 5 := by
  have hp : ∀ ℓ ∈ oddSupport 5 z, Nat.Prime ℓ :=
    fun _ h => odd_support_prime (by decide) h
  rw [prime_sum hp (fun h => outside h)]
  have hlog : ∑ ℓ ∈ oddSupport 5 z, (z.natAbs.factorization ℓ : ℝ) * log ℓ =
      log (|z| : ℤ) := by
    rw [← Int.natCast_natAbs, Int.cast_natCast,log_nat_eq_sum_factorization]
    unfold Finsupp.sum
    symm
    apply Finset.sum_subset
    · intro i hi
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hi))
    intro ℓ _ hℓ
    simp [Finsupp.notMem_support_iff.mp hℓ]
  have hd (k : ℕ) (hk : k ∈ oddSupport 5 z) (c : ℝ) :
      ∑ ℓ ∈ oddSupport 5 z, (if ℓ = k then c else 0) * log ℓ = c * log k := by
    simp [ite_mul, hk]
  simp only [pureGain, sub_mul, sum_sub_distrib, hd 2 (by simp [oddSupport]),
    hd 5 (by simp [oddSupport])]
  have he : ∀ l : ℕ, 0.5679 * (5 * (z.natAbs.factorization l : ℝ)) / 4 * log l =
      (0.5679 * 5 / 4) * ((z.natAbs.factorization l : ℝ) * log l) := by intro l; ring
  simp only [he, ← Finset.mul_sum,hlog]
  push_cast
  ring

private theorem frame_bound {r : ℕ} (hr : 0 < r) (hu : r ≤ 16) :
    max 0 (log ((Shape.square.n:ℝ) * r / 2) + budget (5/2)) ≤ 2.01855 := by
  have hn : (Shape.square.n : ℝ) = 2 := by norm_num [Shape.n]
  rw [hn,show 2 * (r:ℝ) / 2 = r by ring]
  apply max_le (by norm_num)
  have hlog := log_le_log (by positivity : 0 < (r:ℝ)) (by exact_mod_cast hu : (r:ℝ) ≤ 16)
  rw [show (16:ℝ) = 2^4 by norm_num,log_pow] at hlog
  unfold budget
  rw [show (5:ℝ)/2-1=3/2 by norm_num,log_div (by norm_num) (by norm_num),
    log_div (by norm_num) (by norm_num)]
  norm_num at hlog ⊢
  linarith only [hlog,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_five_lt_d9]

theorem height_of_pure_envelope (hs : IsSolution 5 x y z 0 5) (hy : |y| < x)
    (he : Envelope .square (5/2) (max 9 (5*log (|z| : ℤ)/8 + log 2 + 0.0074))
      (primes (pureGain z)) 16) : log x < 78.43 := by
  obtain ⟨r,hr,hu,h⟩ := he.bound (by norm_num) (finite_primes (S := oddSupport 5 z)
    (fun h => outside h))
  have hd : Shape.square.delta = log 2 := by norm_num [Shape.delta, Shape.e]
  rw [measured_gain, hd] at h
  have hl := log_power_lower hs (hy.trans_le (le_abs_self _)).ne'
  rw [abs_of_pos ((abs_nonneg _).trans_lt hy),max_eq_left hy.le] at hl
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,zero_mul,add_zero] at hl
  rcases le_total (5 * log (|z| : ℤ) / 8 + log 2 + 0.0074) 9 with h9|h9
  · rw [max_eq_left h9] at h
    linarith only [hl,h,log_two_lt_d9,log_five_lt_d9,frame_bound hr hu]
  · rw [max_eq_right h9] at h
    linarith only [hl,h,log_two_lt_d9,log_five_lt_d9,frame_bound hr hu]

end
end CyclotomicForms.Section10
