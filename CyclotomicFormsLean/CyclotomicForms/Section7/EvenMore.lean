import CyclotomicForms.Section7.Five
import CyclotomicForms.Section7.EvenTable
import CyclotomicForms.Section9.FifthComplete

/-!
# The sixth and tenth powers of the fifth form

The square lift has ordinate 4z^(n/2)/(x+y)^2. Since the base and
x+y are coprime, cancellation can only remove the entire factor 4
or leave it intact. The comparison of §9 also applies to the two
composite exponents, so the finite obstruction through 55 suffices.
-/
namespace CyclotomicForms

open Fourth

variable {x y z : ℤ} {ε n : ℕ}

private theorem even_coprime (h : IsSolution 5 x y z 0 2) : IsCoprime z (x+y) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra hn
  obtain ⟨l,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨hz,hs⟩ := Nat.dvd_gcd_iff.mp hd
  exact h.not_dvd_sum hp (Int.natCast_dvd.mpr hz) (Int.natCast_dvd.mpr hs)

private theorem even_numerator {w : ℚ} (h : IsSolution 5 x y z 0 2)
    (hw : w = 4 * z / ((x:ℚ)+y)^2) :
    w.num.natAbs = z.natAbs ∨ w.num.natAbs = 4 * z.natAbs := by
  have hc := even_coprime h
  have hne := h.add_ne_zero
  by_cases he : (2:ℤ) ∣ x+y
  · obtain ⟨t,ht⟩ := he
    rw [ht] at hc hne
    have ht0 : t ≠ 0 := fun e => hne (by simp [e])
    have hcop : IsCoprime z (t^2) := hc.of_mul_right_right.pow_right
    have heq : w = (z:ℚ) / (↑(t^2:ℤ):ℚ) := by
      rw [hw, ← Int.cast_add, ht]
      push_cast
      rw [mul_pow, show (2:ℚ)^2 = 4 by norm_num, mul_div_mul_left _ _ (by norm_num : (4:ℚ) ≠ 0)]
    left
    rw [heq, Rat.num_div_eq_of_coprime (sq_pos_of_ne_zero ht0)
      (Int.isCoprime_iff_gcd_eq_one.mp hcop)]
  · have hp := Nat.prime_iff_prime_int.mp Nat.prime_two
    have h2 : IsCoprime (2:ℤ) (x+y) := hp.coprime_iff_not_dvd.mpr he
    have h4 : IsCoprime (4:ℤ) (x+y) := by
      rw [show (4:ℤ) = 2^2 by decide]
      exact h2.pow_left
    have hcop : IsCoprime (4*z) ((x+y)^2) := (h4.mul_left hc).pow_right
    have heq : w = (↑(4*z:ℤ):ℚ) / (↑((x+y)^2:ℤ):ℚ) := by
      rw [hw]
      push_cast
      rfl
    right
    rw [heq, Rat.num_div_eq_of_coprime (sq_pos_of_ne_zero hne)
      (Int.isCoprime_iff_gcd_eq_one.mp hcop), Int.natAbs_mul]
    rfl

private theorem trivial_five_even_more (hs : IsSolution 5 x y z ε n)
    (hn : n = 6 ∨ n = 10) : IsTrivialSolution x y z ε n := by
  have he : 2 ∣ n := by omega
  apply hs.trivial_of_abs_eq
  by_contra hne
  rcases hs.hε with rfl | rfl
  · have hs' := hs.reduceExponent (by decide : 1 < 2) he
    obtain ⟨Q,_,hw,h0,h1,hH⟩ := lift hs' hne
    obtain ⟨m,hm⟩ := generated_E0 Q
    have hl := hm.index_ge_two h0 h1
    have hsmall : Real.log (max |(x:ℝ)| |(y:ℝ)|) < 400 := by
      have h := Section9.quintic_height hs hne (by omega)
      have hu : Section9.logCap n < 400 := by
        rcases hn with rfl | rfl <;> norm_num [Section9.logCap]
      have hh := h.trans hu
      push_cast at hh
      exact hh
    obtain ⟨H,hcmp⟩ := height_exists
    have hu : m ≤ 55 := index_le_55 hsmall (by linarith [hcmp.growth Q m hm hl])
    have hnum : (ordinate (coords (m • E0_P))).num.natAbs =
        (ordinate (coords Q)).num.natAbs := by
      rcases abs_eq_abs.mp hm.ordinate_abs.symm with h | h <;> simp [h]
    have htable := even_table m hl hu z.natAbs
    dsimp only at htable
    rw [hnum] at htable
    have hp := even_numerator hs' hw
    rw [Int.natAbs_pow] at hp
    rcases hn with rfl | rfl
    · exact hp.elim htable.1 htable.2.1
    · exact hp.elim htable.2.2.1 htable.2.2.2
  · exact no_twisted_even_five he hs

theorem trivial_five_six (hs : IsSolution 5 x y z ε 6) :
    IsTrivialSolution x y z ε 6 :=
  trivial_five_even_more hs (.inl rfl)

theorem trivial_five_ten (hs : IsSolution 5 x y z ε 10) :
    IsTrivialSolution x y z ε 10 :=
  trivial_five_even_more hs (.inr rfl)

end CyclotomicForms
