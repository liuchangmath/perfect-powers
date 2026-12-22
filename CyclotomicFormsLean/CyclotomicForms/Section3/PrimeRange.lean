import CyclotomicForms.Section3.PowerRange
import CyclotomicForms.Section3.Gap11
import CyclotomicForms.Section3.Gap13

/-! §3.1. All prime exponents at least 5, including both diagonal exponents. -/
namespace CyclotomicForms.Section3
variable {p q n ε : ℕ} {x y z : ℤ}

theorem exponent_lt_18 (hs : IsSolution p x y z ε q) (hp : p = 11 ∨ p = 13)
    (hq : 5 ≤ q) (hn : |x| ≠ |y|) : q < 18 := by
  by_contra! h18
  have hx := (odd_bounds hs (by omega) (by omega) hn).2
  simp only [oddCap, show q ≠ 3 by omega, show q ≠ 4 by omega, ↓reduceIte] at hx
  have hF : (2 * (p:ℤ) + 1)^q ≤ F p x y := by
    have hpos : 0 < F p x y := by have := hs.index_lt_F (by omega) hn; omega
    apply (pow_le_pow_left₀ (by positivity) (hs.abs_z_lower_bound (by omega) hn) q).trans
    rw [← abs_of_pos hpos, hs.heq, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg (Int.natCast_nonneg p)]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by omega))
  have hc : (p : ℤ) * (higherCap p)^(p-1) < (2*(p : ℤ)+1)^18 := by
    rcases hp with rfl | rfl <;> decide +kernel
  have ht : (2 * (p : ℤ) + 1)^18 ≤ (2 * (p : ℤ) + 1)^q :=
    pow_le_pow_right₀ (by omega) h18
  have hb := (hs.size_bounds hn).2
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (le_max_of_le_left (abs_nonneg x)) hx.le (p-1)) (Int.natCast_nonneg p)
  exact (not_lt_of_ge ((ht.trans hF).trans (hb.le.trans hm))) hc

theorem small_index (h : p.Prime) (h₁ : 11 ≤ p) (h₂ : p < 17) : p = 11 ∨ p = 13 := by
  interval_cases p <;> first | exact absurd h (by decide) | decide

theorem trivial_prime_ge5 (hs : IsSolution p x y z ε q) (hp : 11 ≤ p)
    (hq : q.Prime) (hl : 5 ≤ q) : IsTrivialSolution x y z ε q := by
  by_cases h17 : 17 ≤ p
  · exact trivial_ge17 hs h17 (by omega)
  apply hs.trivial_of_abs_eq
  by_contra hn
  have hi := small_index hs.hp hp (by omega)
  have hu := exponent_lt_18 hs hi hl hn
  have hlist : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 := by
    interval_cases q <;> first | exact absurd hq (by decide) | decide
  obtain ⟨X,Y,h,_,he,_,hy,hX,_⟩ := hs.normalization hn
  have hx := (odd_bounds hs hp (by omega) hn).2
  rw [← he] at hx
  rcases hi with rfl | rfl <;> rcases hlist with rfl|rfl|rfl|rfl|rfl
  · exact gap_11_5 h hX hx hy
  · exact gap_11_7 h hX hx hy
  · exact gap_11_11 h hX hx hy
  · exact gap_11_13 h hX hx hy
  · exact gap_11_17 h hX hx hy
  · exact gap_13_5 h hX hx hy
  · exact gap_13_7 h hX hx hy
  · exact gap_13_11 h hX hx hy
  · exact gap_13_13 h hX hx hy
  · exact gap_13_17 h hX hx hy

theorem trivial_with_large_prime_factor (hs : IsSolution p x y z ε n)
    (hp : 11 ≤ p) (hq : q.Prime) (hl : 5 ≤ q) (hd : q ∣ n) : IsTrivialSolution x y z ε n :=
  hs.trivial_of_abs_eq (trivial_prime_ge5 (hs.reduceExponent hq.one_lt hd) hp hq hl).abs_eq

theorem equal_exponent (hs : IsSolution p x y z ε p) (hp : 11 ≤ p) :
    IsTrivialSolution x y z ε p := trivial_prime_ge5 hs hp hs.hp (by omega)

end CyclotomicForms.Section3
