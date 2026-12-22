import CyclotomicForms.Section7.Eisenstein
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Euclidean division and extraction of powers in the Eisenstein integers

We divide by β by rounding the two coordinates of α * conj β, each with
denominator norm β. Balanced integer remainders have absolute value at most
half the denominator, so their joint norm is at most 3/4 of its square.
This gives Euclidean division for the actual ring used in the parametrization.
-/

namespace CyclotomicForms.EisensteinInt

theorem norm_pos_of_ne_zero {β : EisensteinInt} (hβ : β ≠ 0) : 0 < norm β := by
  by_contra! h
  apply hβ
  unfold norm at h
  ext
  · rw [zero_re]
    nlinarith [sq_nonneg (β.re - 2 * β.im)]
  · rw [zero_im]
    nlinarith [sq_nonneg (β.im - 2 * β.re)]

theorem norm_conj (β : EisensteinInt) : norm (conj β) = norm β := by
  simp [norm, conj]
  ring

/-- Integer division with balanced remainders in the basis 1, ω. -/
def roundedQuotient (α β : EisensteinInt) : EisensteinInt :=
  let d := (norm β).natAbs
  let t := α * conj β
  mk (t.re.bdiv d) (t.im.bdiv d)

private theorem balanced_bound (x : ℤ) {d : ℕ} (hd : 0 < d) :
    4 * (x.bmod d) ^ 2 ≤ (d : ℤ) ^ 2 := by
  have hl := Int.le_bmod (x := x) hd
  have hu := Int.bmod_lt (x := x) hd
  have hl' : 0 ≤ (d : ℤ) + 2 * x.bmod d := by omega
  have hu' : 0 ≤ (d : ℤ) - 2 * x.bmod d := by omega
  nlinarith only [mul_nonneg hl' hu']

private theorem balanced_norm_lt (t : EisensteinInt) {d : ℕ} (hd : 0 < d) :
    norm (mk (t.re.bmod d) (t.im.bmod d)) < (d : ℤ) ^ 2 := by
  rw [norm_mk]
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  nlinarith only [balanced_bound t.re hd, balanced_bound t.im hd, sq_pos_of_pos hd',
    sq_nonneg (t.re.bmod d + t.im.bmod d)]

/-- Multiplication by the conjugate makes the two integer remainders explicit. -/
theorem scaled_remainder (α β : EisensteinInt) :
    (α - β * roundedQuotient α β) * conj β =
      mk ((α * conj β).re.bmod (norm β).natAbs) ((α * conj β).im.bmod (norm β).natAbs) := by
  rw [sub_mul, mul_right_comm β, mul_conj]
  ext <;> simp only [sub_re, sub_im, mul_re, mul_im, roundedQuotient, zero_mul, sub_zero,
    add_zero, Int.bmod_eq_self_sub_mul_bdiv, Int.natCast_natAbs, abs_of_nonneg (norm_nonneg β)]

/-- Strict norm descent for the chosen quotient. -/
theorem norm_remainder_lt (α : EisensteinInt) {β : EisensteinInt} (hβ : β ≠ 0) :
    norm (α - β * roundedQuotient α β) < norm β := by
  have hd := norm_pos_of_ne_zero hβ
  have hd' : 0 < (norm β).natAbs := by omega
  apply lt_of_mul_lt_mul_right _ hd.le
  rw [← norm_conj β, ← norm_mul, scaled_remainder, norm_conj]
  simpa only [Int.natCast_natAbs, abs_of_nonneg hd.le, pow_two]
    using balanced_norm_lt (α * conj β) hd'

instance instNontrivial : Nontrivial EisensteinInt :=
  ⟨⟨0, 1, by decide⟩⟩

instance instEuclideanDomain : EuclideanDomain EisensteinInt where
  quotient := roundedQuotient
  quotient_zero _ := rfl
  remainder α β := α - β * roundedQuotient α β
  quotient_mul_add_remainder_eq _ _ := add_sub_cancel _ _
  r := _
  r_wellFounded := (measure (Int.natAbs ∘ norm)).wf
  remainder_lt α β hβ := by
    change (norm (α - β * roundedQuotient α β)).natAbs < (norm β).natAbs
    have hl := norm_remainder_lt α hβ
    have := norm_nonneg (α - β * roundedQuotient α β)
    omega
  mul_left_not_lt α β hβ := by
    change ¬ (norm (α * β)).natAbs < (norm α).natAbs
    rw [norm_mul, Int.natAbs_mul]
    have := norm_pos_of_ne_zero hβ
    exact not_lt_of_ge (Nat.le_mul_of_pos_right _ (by omega))

private theorem int_pow_of_pos (m : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    mk (m ^ n) 0 = mk m 0 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one, pow_one]
  | succ n _ ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext <;> simp

/-- Coprime conjugates split the norm equation in the Euclidean ring. -/
theorem exists_unit_mul_pow_of_norm_pow {α : EisensteinInt} {m : ℤ} {n : ℕ}
    (hc : IsCoprime α (conj α)) (hnorm : norm α = m ^ n) (hn : 1 < n) :
    ∃ η β : EisensteinInt, IsUnit6 η ∧ α = η * β ^ n := by
  have he : α * conj α = mk m 0 ^ n := by rw [mul_conj, hnorm, int_pow_of_pos m hn.le]
  obtain ⟨β, η, hη⟩ := exists_associated_pow_of_mul_eq_pow' hc he
  exact ⟨η, β, isUnit6_of_isUnit η.isUnit, hη.symm.trans (mul_comm _ _)⟩

end CyclotomicForms.EisensteinInt
