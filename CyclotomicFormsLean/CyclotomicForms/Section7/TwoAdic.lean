import CyclotomicForms.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The 2-adic depth of points on E₁

For a reduced coordinate x = a/b the quadratic a² − 25ab + 125b² is odd.
If the numerator and denominator are both odd, a² − 125b² is 4 modulo 8.
The denominator in the duplication formula can therefore be handled uniformly.
-/

namespace CyclotomicForms.Quintic

def depth (x : ℚ) : ℕ := (padicValRat 2 x).natAbs

private lemma val_odd {a : ℤ} (ha : Odd a) : padicValInt 2 a = 0 := by
  apply padicValInt.eq_zero_of_not_dvd
  exact fun h ↦ (Int.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr h)

private lemma odd_sq_mod_8 {a : ℤ} (ha : Odd a) : a ^ 2 % 8 = 1 := by
  rw [← ((Int.mod_modEq a 8).pow 2).eq]
  rw [Int.odd_iff] at ha
  rcases (show a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 by omega)
    with h|h|h|h <;> rw [h] <;> decide

private lemma unit_diff {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    a ^ 2 - 125 * b ^ 2 ≠ 0 ∧ padicValInt 2 (a ^ 2 - 125 * b ^ 2) = 2 := by
  have ha8 := odd_sq_mod_8 ha
  have hb8 := odd_sq_mod_8 hb
  have h4 : (2 : ℤ) ^ 2 ∣ a ^ 2 - 125 * b ^ 2 := by norm_num; omega
  have h8 : ¬ (2 : ℤ) ^ 3 ∣ a ^ 2 - 125 * b ^ 2 := by norm_num; omega
  have hg := (padicValInt_dvd_iff (p := 2) 2 (a ^ 2 - 125 * b ^ 2)).mp h4
  have hn : ¬ (a ^ 2 - 125 * b ^ 2 = 0 ∨ 3 ≤ padicValInt 2 (a ^ 2 - 125 * b ^ 2)) :=
    fun h ↦ h8 ((padicValInt_dvd_iff (p := 2) 3 _).mpr h)
  omega

private lemma coeffs {a b : ℤ} (hc : Int.gcd a b = 1) :
    Odd (a ^ 2 - 25 * a * b + 125 * b ^ 2) ∧
    (a ^ 2 - 125 * b ^ 2) ≠ 0 ∧
    (padicValInt 2 (a ^ 2 - 125 * b ^ 2) = 0 ∨
     (padicValInt 2 (a ^ 2 - 125 * b ^ 2) = 2 ∧
       padicValInt 2 a = 0 ∧ padicValInt 2 b = 0)) := by
  have h25 : Odd (25 : ℤ) := ⟨12, by decide⟩
  have h125 : Odd (125 : ℤ) := ⟨62, by decide⟩
  rcases Int.even_or_odd a with ha|ha <;> rcases Int.even_or_odd b with hb|hb
  · have h2 := Int.dvd_coe_gcd (even_iff_two_dvd.mp ha) (even_iff_two_dvd.mp hb)
    rw [hc] at h2
    norm_num at h2
  · have he : Even (a ^ 2) := ha.pow_of_ne_zero (by decide)
    have ho : Odd (125 * b ^ 2) := h125.mul hb.pow
    have hn := he.sub_odd ho
    refine ⟨(he.sub ((ha.mul_left 25).mul_right b)).add_odd ho, ?_, Or.inl (val_odd hn)⟩
    intro h
    rw [h] at hn
    exact Int.not_odd_zero hn
  · have he : Even (125 * b ^ 2) := (hb.pow_of_ne_zero (by decide)).mul_left 125
    have hn : Odd (a ^ 2 - 125 * b ^ 2) := ha.pow.sub_even he
    refine ⟨(ha.pow.sub_even (hb.mul_left _)).add_even he, ?_, Or.inl (val_odd hn)⟩
    intro h
    rw [h] at hn
    exact Int.not_odd_zero hn
  · obtain ⟨hn, hv⟩ := unit_diff ha hb
    exact ⟨(ha.pow.sub_odd ((h25.mul ha).mul hb)).add_odd (h125.mul hb.pow),
      hn, Or.inr ⟨hv, val_odd ha, val_odd hb⟩⟩

private lemma val_four : padicValRat 2 4 = 2 := by
  rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, padicValRat.pow]
  norm_num [show padicValRat 2 2 = 1 from padicValRat.self (by decide : 1 < 2)]

theorem depth_flip {x : ℚ} (hx : x ≠ 0) : depth (125 / x) = depth x := by
  have ho : Odd (125 : ℤ) := ⟨62, by decide⟩
  have h125 : padicValRat 2 125 = 0 := by
    simpa using (padicValRat.of_int (p := 2) (z := 125)).trans
      (by rw [val_odd ho]; rfl : (padicValInt 2 125 : ℤ) = 0)
  unfold depth
  rw [padicValRat.div (by norm_num : (125 : ℚ) ≠ 0) hx, h125, zero_sub, Int.natAbs_neg]

private lemma homogeneous {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : Int.gcd a b = 1) :
    depth ((a : ℚ) / b) <
      depth (((a : ℚ) ^ 2 - 125 * b ^ 2) ^ 2 /
        (4 * a * b * (a ^ 2 - 25 * a * b + 125 * b ^ 2))) := by
  obtain ⟨hq, hn, hv⟩ := coeffs hc
  have hq' : a ^ 2 - 25 * a * b + 125 * b ^ 2 ≠ 0 := by
    intro h
    rw [h] at hq
    exact Int.not_odd_zero hq
  have hA : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hB : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hN : (((a ^ 2 - 125 * b ^ 2 : ℤ) : ℚ)) ≠ 0 := by exact_mod_cast hn
  have hQ : (((a ^ 2 - 25 * a * b + 125 * b ^ 2 : ℤ) : ℚ)) ≠ 0 := by exact_mod_cast hq'
  have h4 : (4 : ℚ) ≠ 0 := by norm_num
  have h4a := mul_ne_zero h4 hA
  have h4ab := mul_ne_zero h4a hB
  unfold depth
  rw [← show ((a ^ 2 - 125 * b ^ 2 : ℤ) : ℚ) = (a : ℚ) ^ 2 - 125 * b ^ 2 by push_cast; rfl,
      ← show ((a ^ 2 - 25 * a * b + 125 * b ^ 2 : ℤ) : ℚ) =
        (a : ℚ) ^ 2 - 25 * a * b + 125 * b ^ 2 by push_cast; rfl]
  rw [padicValRat.div hA hB, padicValRat.div (pow_ne_zero 2 hN) (mul_ne_zero h4ab hQ),
    padicValRat.pow, padicValRat.mul h4ab hQ, padicValRat.mul h4a hB,
    padicValRat.mul h4 hA, val_four]
  simp only [padicValRat.of_int, val_odd hq, Nat.cast_ofNat]
  omega

theorem depth_double {x : ℚ} (hx : x ≠ 0) (hd : x ^ 2 - 25 * x + 125 ≠ 0) :
    depth x < depth ((x ^ 2 - 125) ^ 2 / (4 * x * (x ^ 2 - 25 * x + 125))) := by
  have hb : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hc : Int.gcd x.num x.den = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
    exact x.reduced
  have hh := homogeneous (Rat.num_ne_zero.mpr hx) hb hc
  push_cast at hh
  rw [x.num_div_den] at hh
  convert hh using 2
  have hd' : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hnum : (x.num : ℚ) = x * x.den := (div_eq_iff hd').mp x.num_div_den
  rw [hnum]
  have h1 : 4 * (x * x.den) * x.den *
      ((x * x.den) ^ 2 - 25 * (x * x.den) * x.den + 125 * x.den ^ 2) =
      4 * x * (x ^ 2 - 25 * x + 125) * x.den ^ 4 := by ring
  rw [h1, div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hx) hd)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hd) (pow_ne_zero _ hd'))]
  ring

end CyclotomicForms.Quintic
