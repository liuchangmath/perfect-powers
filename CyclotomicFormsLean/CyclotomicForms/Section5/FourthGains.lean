import CyclotomicForms.Section2.Applications

/-! Sum the fourth-power estimates over rational primes. The loss at 5
is rounded up to one for use with the constants of Proposition 5.1. -/
namespace CyclotomicForms.Section5

open Section2 Section3 Real Finset OAI.NumberTheory.Beal.Cyclic

noncomputable section

def fourthLoss (p : ℕ) : ℝ :=
  (if p = 2 then 2 else 0) + (if p = 3 then 1/2 else 0) + (if p = 5 then 1 else 0)

def fourthGain (z : ℤ) (p : ℕ) : ℝ :=
  gain rhoHex 4 4 2 * (z.natAbs.factorization p : ℝ) - fourthLoss p

theorem fourth_outside {z : ℤ} {p : ℕ} (h : p ∉ oddSupport 5 z) :
    fourthGain z p = 0 := by
  simp only [oddSupport, mem_insert, not_or] at h
  simp [fourthGain, fourthLoss, h.1, h.2.1, h.2.2.1, Finsupp.notMem_support_iff.mp h.2.2.2]

private theorem delta {s : Finset ℕ} {k : ℕ} (h : k ∈ s) (c : ℝ) :
    ∑ p ∈ s, (if p = k then c else 0) * log p = c * log k := by
  simp [ite_mul, h]

theorem fourth_sum (z : ℤ) :
    primeSum (primes (fourthGain z)) = gain rhoHex 4 4 2 * log |(z : ℝ)| - lossFive := by
  rw [prime_sum (S := oddSupport 5 z)
    (fun _ h => odd_support_prime (by decide : Nat.Prime 5) h) fourth_outside]
  have hs : z.natAbs.factorization.support ⊆ oddSupport 5 z := by
    intro p hp
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hp))
  have hz : ∑ p ∈ oddSupport 5 z, (z.natAbs.factorization p : ℝ) * log p = log |(z : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, log_nat_eq_sum_factorization]
    unfold Finsupp.sum
    symm
    apply Finset.sum_subset hs
    intro p _ hp
    simp [Finsupp.notMem_support_iff.mp hp]
  have h2 : 2 ∈ oddSupport 5 z := by simp [oddSupport]
  have h3 : 3 ∈ oddSupport 5 z := by simp [oddSupport]
  have h5 : 5 ∈ oddSupport 5 z := by simp [oddSupport]
  simp only [fourthGain, fourthLoss, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib,
    delta h2, delta h3, delta h5, mul_assoc, ← Finset.mul_sum, hz]
  unfold lossFive
  push_cast
  ring

theorem fourth_rotation_bound {X z : ℤ}
    (he : Envelope .hex 4 (log (X:ℝ) / 6 + 9) (primes (fourthGain z)) 32) :
    Rotations .hex (gain rhoHex 4 4 2) (log |(z : ℝ)|) lossFive (log (X:ℝ) / 6 + 9) 4 32 :=
  ⟨primes (fourthGain z),finite_primes fourth_outside,(fourth_sum z).ge,he⟩

end
end CyclotomicForms.Section5
