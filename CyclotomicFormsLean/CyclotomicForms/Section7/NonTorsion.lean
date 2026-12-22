import CyclotomicForms.Defs

/-!
# The point (5,5) has infinite order on E₀

The x-coordinate of 4P is 121/16. Doubling a point whose x-coordinate has
even denominator in lowest terms multiplies the 2-part of that denominator by four.
This gives an infinite sequence of distinct multiples, without invoking a height theorem.
-/
namespace CyclotomicForms
namespace Quintic

open WeierstrassCurve.Affine

/-- A rational number with denominator of exact 2-adic order n.
Neither quotient reduction nor a sign convention is needed. -/
def DenAt (n : ℕ) (x : ℚ) : Prop :=
  ∃ a b : ℤ, Odd a ∧ Odd b ∧ x * ((2 : ℚ) ^ n * b) = a

lemma DenAt.incompatible {n m : ℕ} {x : ℚ} (hn : DenAt n x) (hm : DenAt m x)
    (hlt : n < m) : False := by
  obtain ⟨a, b, ha, hb, hx⟩ := hn
  obtain ⟨c, d, hc, hd, hy⟩ := hm
  have he : (c : ℚ) * b = a * (2 ^ (m - n) * d) := by
    rw [← hy, ← hx]
    rw [show (2 : ℚ) ^ m = 2 ^ n * 2 ^ (m - n) by rw [← pow_add, Nat.add_sub_of_le hlt.le]]
    ring
  have hi : c * b = a * (2 ^ (m - n) * d) := by exact_mod_cast he
  have hodd := hc.mul hb
  rw [hi] at hodd
  have hev : Even (a * (2 ^ (m - n) * d)) :=
    ((even_two.pow_of_ne_zero (by omega : m - n ≠ 0)).mul_right d).mul_left a
  exact (Int.not_even_iff_odd.mpr hodd) hev

/-- This coordinate is only used at points away from the identity. -/
def xCoord : E0.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

lemma double_formula {x y : ℚ} (h : E0.Nonsingular x y) (hy : y ≠ 0) :
    xCoord ((2 : ℕ) • Point.some x y h) * (4 * x * (x ^ 2 - 5 * x + 5)) =
      (x ^ 2 - 5) ^ 2 := by
  have he := (E0_nonsingular_iff _ _).mp h
  have h2 : y ≠ E0.negY x y := by
    simp [negY, E0]
    intro heq
    apply hy
    linarith
  have h2' : y ≠ -y := by simpa [negY, E0] using h2
  rw [two_nsmul, Point.add_self_of_Y_ne h2]
  rw [show 4 * x * (x ^ 2 - 5 * x + 5) = 4 * y ^ 2 by rw [he]; ring]
  simp [xCoord, addX, slope, E0, h2']
  field_simp
  linear_combination (5 - 2 * x) * 16 * he

lemma odd_ne_zero_int {a : ℤ} (ha : Odd a) : a ≠ 0 := by
  intro he
  rw [he] at ha
  exact Int.not_odd_zero ha

lemma DenAt.double {n : ℕ} {Q : E0.Point}
    (hd : DenAt n (xCoord Q)) (hn : n ≠ 0) :
    DenAt (n + 2) (xCoord ((2 : ℕ) • Q)) := by
  obtain ⟨a, b, ha, hb, hx⟩ := hd
  have ha0 := odd_ne_zero_int ha
  cases Q with
  | zero =>
    simp [xCoord] at hx
    exact (ha0 (by exact_mod_cast hx.symm)).elim
  | some x y h =>
    let d : ℤ := 2 ^ n * b
    have hd' : Even d := (even_two.pow_of_ne_zero hn).mul_right _
    have ht : Odd (a ^ 2 - 5 * a * d + 5 * d ^ 2) :=
      (ha.pow.sub_even (hd'.mul_left _)).add_even ((hd'.pow_of_ne_zero (by decide)).mul_left _)
    have hp : Odd (a ^ 2 - 5 * d ^ 2) :=
      ha.pow.sub_even ((hd'.pow_of_ne_zero (by decide)).mul_left _)
    have hxa : (a : ℚ) = x * d := by
      simpa [d, xCoord] using hx.symm
    have hy : y ≠ 0 := by
      intro hy0
      have he := (E0_nonsingular_iff _ _).mp h
      rw [hy0] at he
      apply odd_ne_zero_int (ha.mul ht)
      have hh : (a : ℚ) * (a ^ 2 - 5 * a * d + 5 * d ^ 2) = 0 := by
        rw [hxa]
        linear_combination - (d : ℚ) ^ 3 * he
      exact_mod_cast hh
    refine ⟨(a ^ 2 - 5 * d ^ 2) ^ 2, b * a * (a ^ 2 - 5 * a * d + 5 * d ^ 2),
      hp.pow, (hb.mul ha).mul ht, ?_⟩
    push_cast
    have hdq : (2 : ℚ) ^ n * b = d := by simp [d]
    rw [pow_add]
    rw [show (2 : ℚ) ^ n * 2 ^ 2 * (b * (a : ℚ) * (a ^ 2 - 5 * a * d + 5 * d ^ 2)) =
      4 * d * a * (a ^ 2 - 5 * a * d + 5 * d ^ 2) by rw [← hdq]; ring, hxa]
    linear_combination (d : ℚ) ^ 4 * double_formula h hy

lemma four_P : xCoord ((4 : ℕ) • E0_P) = 121 / 16 := by
  have h1 : (5 : ℚ) ≠ E0.negY 5 5 := by norm_num [negY, E0]
  have hnm : E0.Nonsingular 4 (-2) := by rw [E0_nonsingular_iff]; norm_num
  have ht : (2 : ℕ) • E0_P = Point.some 4 (-2) hnm := by
    rw [two_nsmul, E0_P, Point.add_self_of_Y_ne h1, Point.some.injEq]
    norm_num [slope, addX, addY, negAddY, negY, E0]
  have hs := double_formula hnm (by norm_num)
  rw [show (4 : ℕ) = 2 * 2 by rfl, mul_smul, ht]
  norm_num at hs
  linarith

lemma multiples_den (j : ℕ) :
    DenAt (4 + j * 2) (xCoord ((2 ^ j * 4 : ℕ) • E0_P)) := by
  induction j with
  | zero =>
    rw [pow_zero, one_mul, four_P]
    refine ⟨121, 1, ⟨60, by decide⟩, odd_one, ?_⟩
    norm_num
  | succ j ih =>
    rw [pow_succ', mul_assoc, mul_smul, Nat.succ_mul, ← Nat.add_assoc]
    exact ih.double (by omega)

lemma multiples_injective :
    Function.Injective (fun j : ℕ ↦ (2 ^ j * 4 : ℕ) • E0_P) := by
  intro i j h
  have hi := multiples_den i
  have hj := multiples_den j
  dsimp only at h
  rw [h] at hi
  rcases lt_trichotomy i j with hlt|he|hgt
  · exact (hi.incompatible hj (by omega)).elim
  · exact he
  · exact (hj.incompatible hi (by omega)).elim

end Quintic

/-- The rational point P = (5,5) on E₀ has infinite order. -/
theorem E0_P_nontorsion : ∀ k : ℕ, k ≠ 0 → k • E0_P ≠ 0 := by
  intro k hk h
  have hmod (n : ℕ) : n • E0_P = (n % k) • E0_P := by
    calc
      _ = (n % k + k * (n / k)) • E0_P := by rw [Nat.mod_add_div]
      _ = _ := by rw [add_smul, mul_comm k, mul_smul, h, nsmul_zero, add_zero]
  let f : ℕ → Fin k := fun j ↦ ⟨(2 ^ j * 4) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero hk)⟩
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  apply hne
  apply Quintic.multiples_injective
  dsimp only
  rw [hmod (2 ^ i * 4), hmod (2 ^ j * 4)]
  exact congrArg (fun a : Fin k ↦ a.val • E0_P) heq

end CyclotomicForms
