import CyclotomicForms.Section3.Packed

/-! Repetition of a packed row by a finite geometric sum. -/

namespace CyclotomicForms.Section3.Cube11

/-- The width bound on the row prevents any carry into the next block. -/
theorem repeat_mul_eq {l k row i : ℕ} (hl : 0 < l) (hr : row < 2^l) (hi : i < l*k) :
    (row * ((2^(l*k)-1) / (2^l-1))).testBit i = row.testBit (i % l) := by
  have ht := Nat.one_lt_two_pow hl.ne'
  rw [pow_mul, ← geom_sum_mul_of_one_le ht.le,
    Nat.mul_div_cancel _ (Nat.sub_pos_of_lt ht)]
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    rw [geom_sum_succ, mul_add, mul_one, mul_left_comm row (2 ^ l),
      Nat.testBit_two_pow_mul_add _ hr]
    split
    · next hit => rw [Nat.mod_eq_of_lt hit]
    · next hit =>
        rw [Nat.mul_succ] at hi
        rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hit)]
        exact ih (by omega)

theorem repeat_mul {l k row i : ℕ} (hl : 0 < l) (hr : row < 2^l) (hi : i < l*k)
    (h : row.testBit (i % l) = true) :
    (row * ((2^(l*k)-1) / (2^l-1))).testBit i = true :=
  (repeat_mul_eq hl hr hi).trans h

end CyclotomicForms.Section3.Cube11
