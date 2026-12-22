import CyclotomicForms.Defs

/-!
# Diagonal pairs and exponent reduction (Sections 1 and 12)

The exponent reduction uses an arbitrary divisor. In particular it imposes no
coprimality condition on the two primes and allows the reduced exponent to be p.
-/

namespace CyclotomicForms

variable {p n ε : ℕ} {x y z : ℤ}

private lemma alternating_odd_sum (k : ℕ) :
    (∑ j ∈ Finset.range (2 * k + 1), (-1 : ℤ) ^ j) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ (-1 : ℤ) (2 * k + 1)]
    ring

lemma F_diagonal (ho : Odd p) (a : ℤ) : F p a a = a ^ (p - 1) := by
  have hs : (∑ j ∈ Finset.range p, (-1 : ℤ) ^ j) = 1 := by
    obtain ⟨k, rfl⟩ := ho
    exact alternating_odd_sum k
  calc
    F p a a = ∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * a ^ (p - 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have h := Finset.mem_range.mp hj
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : j ≤ p - 1)]
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

lemma F_diagonal_unit (ho : Odd p) (h : (x = 1 ∧ y = 1) ∨ (x = -1 ∧ y = -1)) :
    F p x y = 1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [F_diagonal ho, one_pow]
  · rw [F_diagonal ho, (ho.tsub_odd odd_one).neg_pow, one_pow]

theorem IsSolution.trivial_of_abs_eq (h : IsSolution p x y z ε n) (he : |x| = |y|) :
    IsTrivialSolution x y z ε n := by
  have hxy : x = y := (abs_eq_abs.mp he).resolve_right (by
    intro e
    apply h.add_ne_zero
    omega)
  subst y
  have ha := h.hcop
  rw [Int.gcd_self, Int.natAbs_eq_iff] at ha
  have hd : (x = 1 ∧ x = 1) ∨ (x = -1 ∧ x = -1) := by simpa using ha
  have heq := (F_diagonal_unit h.hodd hd).symm.trans h.heq
  rcases h.hε with he | he
  · exact ⟨he, hd, by simpa [he] using heq.symm⟩
  · rw [he, pow_one] at heq
    have hdiv : (p : ℤ) ∣ (1 : ℤ) := ⟨_, heq⟩
    exact (h.hp.not_dvd_one (by exact_mod_cast hdiv)).elim

theorem IsTrivialSolution.abs_eq (h : IsTrivialSolution x y z ε n) : |x| = |y| := by
  rcases h.2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem IsTrivialSolution.isSolution (h : IsTrivialSolution x y z ε n)
    (hp : p.Prime) (ho : Odd p) (hn : 1 < n) : IsSolution p x y z ε n := by
  rcases h with ⟨rfl, hd, hz⟩
  refine ⟨hp, ho, ?_, ?_, Or.inl rfl, hn, ?_⟩
  · rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · rw [F_diagonal_unit ho hd, pow_zero, hz, one_mul]

theorem IsSolution.reduceExponent (h : IsSolution p x y z ε n)
    {d : ℕ} (hd : 1 < d) (hdn : d ∣ n) : IsSolution p x y (z ^ (n / d)) ε d := by
  refine ⟨h.hp, h.hodd, h.hcop, h.hdom, h.hε, hd, ?_⟩
  rw [← pow_mul, Nat.div_mul_cancel hdn, h.heq]

private theorem odd_factor (hn : 1 < n) (ho : ¬ 2 ∣ n) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ n := by
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  exact ⟨q, hq, Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left
    (by intro e; exact ho (e ▸ hd))), hd⟩

/-- The only exponent left after testing fourth powers and all odd primes is two. -/
theorem exponent_cases (hn : 1 < n) :
    n = 2 ∨ 4 ∣ n ∨ ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ n := by
  by_cases h2 : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h2
    by_cases h : k = 1
    · exact .inl (by omega)
    by_cases h4 : 2 ∣ k
    · exact .inr (.inl (by omega))
    obtain ⟨q, hq, hodd, hd⟩ := odd_factor (by omega : 1 < k) h4
    exact .inr (.inr ⟨q, hq, hodd, dvd_mul_of_dvd_right hd 2⟩)
  · exact .inr (.inr (odd_factor hn h2))

end CyclotomicForms
