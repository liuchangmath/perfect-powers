import CyclotomicForms.Section1.Reductions
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-! # The two products of conjugate factors in Lemma 1.2

Cancel the factor indexed by zero in the polynomial ring before evaluating.
The resulting factorization therefore holds even on the excluded line x + y = 0.
-/

namespace CyclotomicForms
open Finset Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] {p : ℕ} {ζ : R}

/-- The homogeneous geometric sum with all nontrivial powers of the chosen root. -/
theorem geom_sum_product {n : ℕ} (hζ : IsPrimitiveRoot ζ (n + 1)) (a b : R) :
    (∏ k ∈ range n, (a - ζ ^ (k + 1) * b)) =
      ∑ k ∈ range (n + 1), a ^ k * b ^ (n + 1 - 1 - k) := by
  have hh := X_pow_sub_C_eq_prod hζ (Nat.succ_pos _) (rfl : b ^ (n + 1) = _)
  rw [map_pow, ← geom_sum₂_mul, prod_range_succ', pow_zero, one_mul] at hh
  have hc := mul_right_cancel₀ (X_sub_C_ne_zero b) hh
  simpa only [eval_prod, eval_sub, eval_C, eval_X, eval_finsetSum, eval_mul, eval_pow]
    using congrArg (eval a) hc.symm

/-- Product of the p−1 numerator factors. -/
theorem cyclotomic_product (hp : p.Prime) (ho : Odd p) (hζ : IsPrimitiveRoot ζ p)
    (x y : ℤ) :
    (∏ i : Fin (p - 1), ((x : R) + y * ζ ^ (i.val + 1))) = (F p x y : R) := by
  cases p with
  | zero => exact (Nat.not_odd_zero ho).elim
  | succ n =>
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ (x : R) + y * ζ ^ (i + 1)), F_eq_geom_sum]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, mul_neg,
      sub_neg_eq_add, neg_mul, Nat.add_sub_cancel, mul_comm] using geom_sum_product hζ (x : R) (-y)

/-- Product of the p−1 denominator factors. -/
theorem cyclotomic_product_one (hp : p.Prime) (ho : Odd p) (hζ : IsPrimitiveRoot ζ p) :
    (∏ i : Fin (p - 1), (1 - ζ ^ (i.val + 1))) = (p : R) := by
  cases p with
  | zero => exact (Nat.not_odd_zero ho).elim
  | succ n =>
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ 1 - ζ ^ (i + 1))]
    simpa only [Nat.cast_succ, Nat.add_sub_cancel] using hζ.prod_one_sub_pow_eq_order

end CyclotomicForms
