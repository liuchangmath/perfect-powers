import CyclotomicForms.Section1.Size
import CyclotomicForms.Section3.SquareLarge

/-!
# Section 3.2. Soundness of the finite square checks

The normalization has x > |y| > 0. Both signs of y are represented by
natural-number quotients, so the kernel computes powers and divisions
directly. The twist is covered by testing each quotient and, whenever
divisible by p, its quotient by p.
-/

namespace CyclotomicForms.Section3

open SquareCheck

variable {p a b ε n L U : ℕ} {x y z : ℤ}

private theorem plus_quotient (ha : 0 < a)
    (h : (a : ℤ)^p + (b : ℤ)^p = (a + b : ℤ) * n) :
    (a^p + b^p) / (a+b) = n := by
  have he : a^p + b^p = (a+b)*n := by exact_mod_cast h
  rw [he, Nat.mul_div_cancel_left _ (by omega)]

private theorem minus_quotient (hb : b < a)
    (h : (a : ℤ)^p - (b : ℤ)^p = (a - b : ℤ) * n) :
    (a^p - b^p) / (a-b) = n := by
  have he : a^p = b^p + (a-b) * n := by
    apply Nat.cast_injective (R := ℤ)
    push_cast [Nat.cast_sub hb.le]
    linarith only [h]
  rw [he, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega)]

theorem square_not_run (hs : IsSolution p x y z ε 2) (hy : |y| < x)
    (hl : (L : ℤ) ≤ x) (hu : x < (U : ℤ)) (hc : run p L U = true) : False := by
  let a := x.natAbs
  let b := y.natAbs
  have hb0 := abs_pos.mpr hs.y_ne_zero
  have ha : (a : ℤ) = x := by unfold a; omega
  have hb : (b : ℤ) = |y| := Int.natCast_natAbs y
  have h0 : 0 < b := by omega
  have hba : b < a := by omega
  obtain ⟨hpos, hneg⟩ := run_spec hc (by omega : L ≤ a) (by omega : a < U) h0 hba
  have hv : F p x y = ((p^ε * z.natAbs^2 : ℕ) : ℤ) := by
    rw [hs.heq]
    push_cast
    rw [sq_abs]
  have he := (add_mul_F hs.hodd x y).symm
  rw [hv] at he
  have ht := test_false hs.hp.pos hs.hε z.natAbs
  rcases lt_or_gt_of_ne hs.y_ne_zero with h | h
  · have hb' : y = -(b : ℤ) := by omega
    have hh : (a : ℤ)^p - (b : ℤ)^p = (a - b : ℤ) * ((p^ε * z.natAbs^2 : ℕ) : ℤ) := by
      rw [ha]
      rw [hb', hs.hodd.neg_pow] at he
      simpa only [sub_eq_add_neg] using he
    rw [minus_quotient hba hh, ht] at hneg
    contradiction
  · have hb' : (b : ℤ) = y := by omega
    have hh : (a : ℤ)^p + (b : ℤ)^p = (a + b : ℤ) * ((p^ε * z.natAbs^2 : ℕ) : ℤ) := by
      rwa [ha, hb']
    rw [plus_quotient (h0.trans hba) hh, ht] at hpos
    contradiction

private theorem large_index_list : ∀ p : Fin 157, 41 ≤ p.val → p.val.Prime → p.val ∈ indices := by
  decide +kernel

theorem square_not_large (hs : IsSolution p x y z ε 2)
    (hp : 41 ≤ p) (hp' : p < 157) (hy : |y| < x) (hx : x ≤ 54) : False := by
  have hb := abs_pos.mpr hs.y_ne_zero
  exact square_not_run hs hy (by omega) (by omega)
    (checked_large (large_index_list ⟨p, hp'⟩ hp hs.hp))

theorem square_not_37 (hs : IsSolution 37 x y z ε 2) (hy : |y| < x) (hx : x ≤ 181) : False := by
  have hb := abs_pos.mpr hs.y_ne_zero
  exact square_not_run hs hy (by omega) (by omega) checked_37

end CyclotomicForms.Section3
