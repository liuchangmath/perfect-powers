import CyclotomicForms.Section3.OddBounds
import CyclotomicForms.Section3.Gap17
import CyclotomicForms.Section3.Gap19
import CyclotomicForms.Section3.Gap23
import CyclotomicForms.Section3.Gap29
import CyclotomicForms.Section3.Gap31
import CyclotomicForms.Section3.Gap37
import CyclotomicForms.Section3.Gap41
import CyclotomicForms.Section3.Gap43
import CyclotomicForms.Section3.Gap47
import CyclotomicForms.Section3.Gap53
import CyclotomicForms.Section3.Gap59
import CyclotomicForms.Section3.Gap61
import CyclotomicForms.Section3.Gap67
import CyclotomicForms.Section3.Gap71
import CyclotomicForms.Section3.Gap73
import CyclotomicForms.Section3.Gap79
import CyclotomicForms.Section3.Gap83
import CyclotomicForms.Section3.Gap89

/-!
# Exhaustion of the rational covers for p ≥ 17 and n ≥ 3

The table of exact power gaps is proved separately for each p. Bounds for
the indices come from the solution itself, including the case p = n.
-/
namespace CyclotomicForms.Section3
variable {p q ε : ℕ} {x y z : ℤ}

private theorem shortlist (hp : p.Prime) (hl : 17 ≤ p) (hu : p < 97) :
    p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 := by
  interval_cases p <;> first | exact absurd hp (by decide) | decide

private theorem bound14 (hp : p.Prime) (hl : 17 ≤ p) (hu : p < 59) :
    (p : ℤ) * (higherCap p)^(p-1) < (2*(p : ℤ)+1)^14 := by
  interval_cases p <;> first | exact absurd hp (by decide) | decide +kernel

theorem exponent_lt_14 (hs : IsSolution p x y z ε q) (hp : 17 ≤ p) (hq : 3 ≤ q)
    (hn : |x| ≠ |y|) : q < 14 := by
  by_contra! h14
  obtain ⟨hu,hx⟩ := odd_bounds hs (by omega) hq hn
  have he3 : q ≠ 3 := by omega
  have he4 : q ≠ 4 := by omega
  simp only [oddLimit, oddCap, he3, he4, ↓reduceIte] at hu hx
  have hF : (2 * (p:ℤ) + 1)^q ≤ F p x y := by
    have hpos : 0 < F p x y := by have := hs.index_lt_F (by omega) hn; omega
    apply (pow_le_pow_left₀ (by positivity) (hs.abs_z_lower_bound (by omega) hn) q).trans
    rw [← abs_of_pos hpos, hs.heq, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg (Int.natCast_nonneg p)]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by omega))
  have hc := bound14 hs.hp hp hu
  have ht : (2 * (p : ℤ) + 1)^14 ≤ (2 * (p : ℤ) + 1)^q :=
    pow_le_pow_right₀ (by omega) h14
  have hb := (hs.size_bounds hn).2
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (le_max_of_le_left (abs_nonneg x)) hx.le (p-1)) (Int.natCast_nonneg p)
  exact (not_lt_of_ge ((ht.trans hF).trans (hb.le.trans hm))) hc

private theorem check17 (hs : IsSolution 17 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 17 q) (hq : 3 ≤ q) (hu : q ≤ 13) : False := by
  interval_cases q
  · exact gap_17_3 hs hx hb hy
  · exact gap_17_4 hs hx hb hy
  · exact gap_17_5 hs hx hb hy
  · exact gap_17_6 hs hx hb hy
  · exact gap_17_7 hs hx hb hy
  · exact gap_17_8 hs hx hb hy
  · exact gap_17_9 hs hx hb hy
  · exact gap_17_10 hs hx hb hy
  · exact gap_17_11 hs hx hb hy
  · exact gap_17_12 hs hx hb hy
  · exact gap_17_13 hs hx hb hy

private theorem check19 (hs : IsSolution 19 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 19 q) (hq : 3 ≤ q) (hu : q ≤ 13) : False := by
  interval_cases q
  · exact gap_19_3 hs hx hb hy
  · exact gap_19_4 hs hx hb hy
  · exact gap_19_5 hs hx hb hy
  · exact gap_19_6 hs hx hb hy
  · exact gap_19_7 hs hx hb hy
  · exact gap_19_8 hs hx hb hy
  · exact gap_19_9 hs hx hb hy
  · exact gap_19_10 hs hx hb hy
  · exact gap_19_11 hs hx hb hy
  · exact gap_19_12 hs hx hb hy
  · exact gap_19_13 hs hx hb hy

private theorem check23 (hs : IsSolution 23 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 23 q) (hq : 3 ≤ q) (hu : q ≤ 13) : False := by
  interval_cases q
  · exact gap_23_3 hs hx hb hy
  · exact gap_23_4 hs hx hb hy
  · exact gap_23_5 hs hx hb hy
  · exact gap_23_6 hs hx hb hy
  · exact gap_23_7 hs hx hb hy
  · exact gap_23_8 hs hx hb hy
  · exact gap_23_9 hs hx hb hy
  · exact gap_23_10 hs hx hb hy
  · exact gap_23_11 hs hx hb hy
  · exact gap_23_12 hs hx hb hy
  · exact gap_23_13 hs hx hb hy

private theorem check29 (hs : IsSolution 29 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 29 q) (hq : 3 ≤ q) (hu : q ≤ 13) : False := by
  interval_cases q
  · exact gap_29_3 hs hx hb hy
  · exact gap_29_4 hs hx hb hy
  · exact gap_29_5 hs hx hb hy
  · exact gap_29_6 hs hx hb hy
  · exact gap_29_7 hs hx hb hy
  · exact gap_29_8 hs hx hb hy
  · exact gap_29_9 hs hx hb hy
  · exact gap_29_10 hs hx hb hy
  · exact gap_29_11 hs hx hb hy
  · exact gap_29_12 hs hx hb hy
  · exact gap_29_13 hs hx hb hy

private theorem check31 (hs : IsSolution 31 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 31 q) (hq : 3 ≤ q) (hu : q ≤ 13) : False := by
  interval_cases q
  · exact gap_31_3 hs hx hb hy
  · exact gap_31_4 hs hx hb hy
  · exact gap_31_5 hs hx hb hy
  · exact gap_31_6 hs hx hb hy
  · exact gap_31_7 hs hx hb hy
  · exact gap_31_8 hs hx hb hy
  · exact gap_31_9 hs hx hb hy
  · exact gap_31_10 hs hx hb hy
  · exact gap_31_11 hs hx hb hy
  · exact gap_31_12 hs hx hb hy
  · exact gap_31_13 hs hx hb hy

private theorem check37 (hs : IsSolution 37 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 37 q) (hq : 3 ≤ q) (hu : q ≤ 13) : False := by
  interval_cases q
  · exact gap_37_3 hs hx hb hy
  · exact gap_37_4 hs hx hb hy
  · exact gap_37_5 hs hx hb hy
  · exact gap_37_6 hs hx hb hy
  · exact gap_37_7 hs hx hb hy
  · exact gap_37_8 hs hx hb hy
  · exact gap_37_9 hs hx hb hy
  · exact gap_37_10 hs hx hb hy
  · exact gap_37_11 hs hx hb hy
  · exact gap_37_12 hs hx hb hy
  · exact gap_37_13 hs hx hb hy

private theorem check41 (hs : IsSolution 41 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 41 q) (hq : 3 ≤ q) (hu : q ≤ 13) : False := by
  interval_cases q
  · exact gap_41_3 hs hx hb hy
  · exact gap_41_4 hs hx hb hy
  · exact gap_41_5 hs hx hb hy
  · exact gap_41_6 hs hx hb hy
  · exact gap_41_7 hs hx hb hy
  · exact gap_41_8 hs hx hb hy
  · exact gap_41_9 hs hx hb hy
  · exact gap_41_10 hs hx hb hy
  · exact gap_41_11 hs hx hb hy
  · exact gap_41_12 hs hx hb hy
  · exact gap_41_13 hs hx hb hy

private theorem check43 (hs : IsSolution 43 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 43 q) (hq : 3 ≤ q) (hu : q ≤ 13) : False := by
  interval_cases q
  · exact gap_43_3 hs hx hb hy
  · exact gap_43_4 hs hx hb hy
  · exact gap_43_5 hs hx hb hy
  · exact gap_43_6 hs hx hb hy
  · exact gap_43_7 hs hx hb hy
  · exact gap_43_8 hs hx hb hy
  · exact gap_43_9 hs hx hb hy
  · exact gap_43_10 hs hx hb hy
  · exact gap_43_11 hs hx hb hy
  · exact gap_43_12 hs hx hb hy
  · exact gap_43_13 hs hx hb hy

private theorem check47 (hs : IsSolution 47 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 47 q) (hq : 3 ≤ q) (hu : q ≤ 13) : False := by
  interval_cases q
  · exact gap_47_3 hs hx hb hy
  · exact gap_47_4 hs hx hb hy
  · exact gap_47_5 hs hx hb hy
  · exact gap_47_6 hs hx hb hy
  · exact gap_47_7 hs hx hb hy
  · exact gap_47_8 hs hx hb hy
  · exact gap_47_9 hs hx hb hy
  · exact gap_47_10 hs hx hb hy
  · exact gap_47_11 hs hx hb hy
  · exact gap_47_12 hs hx hb hy
  · exact gap_47_13 hs hx hb hy

private theorem check53 (hs : IsSolution 53 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 53 q) (hq : 3 ≤ q) (hu : q ≤ 13) : False := by
  interval_cases q
  · exact gap_53_3 hs hx hb hy
  · exact gap_53_4 hs hx hb hy
  · exact gap_53_5 hs hx hb hy
  · exact gap_53_6 hs hx hb hy
  · exact gap_53_7 hs hx hb hy
  · exact gap_53_8 hs hx hb hy
  · exact gap_53_9 hs hx hb hy
  · exact gap_53_10 hs hx hb hy
  · exact gap_53_11 hs hx hb hy
  · exact gap_53_12 hs hx hb hy
  · exact gap_53_13 hs hx hb hy

private theorem check59 (hs : IsSolution 59 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 59 q) (hq : 3 ≤ q) (hu : q ≤ 4) : False := by
  interval_cases q
  · exact gap_59_3 hs hx hb hy
  · exact gap_59_4 hs hx hb hy

private theorem check61 (hs : IsSolution 61 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 61 q) (hq : 3 ≤ q) (hu : q ≤ 4) : False := by
  interval_cases q
  · exact gap_61_3 hs hx hb hy
  · exact gap_61_4 hs hx hb hy

private theorem check67 (hs : IsSolution 67 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 67 q) (hq : 3 ≤ q) (hu : q ≤ 3) : False := by
  interval_cases q
  · exact gap_67_3 hs hx hb hy

private theorem check71 (hs : IsSolution 71 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 71 q) (hq : 3 ≤ q) (hu : q ≤ 3) : False := by
  interval_cases q
  · exact gap_71_3 hs hx hb hy

private theorem check73 (hs : IsSolution 73 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 73 q) (hq : 3 ≤ q) (hu : q ≤ 3) : False := by
  interval_cases q
  · exact gap_73_3 hs hx hb hy

private theorem check79 (hs : IsSolution 79 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 79 q) (hq : 3 ≤ q) (hu : q ≤ 3) : False := by
  interval_cases q
  · exact gap_79_3 hs hx hb hy

private theorem check83 (hs : IsSolution 83 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 83 q) (hq : 3 ≤ q) (hu : q ≤ 3) : False := by
  interval_cases q
  · exact gap_83_3 hs hx hb hy

private theorem check89 (hs : IsSolution 89 x y z ε q) (hy : |y| < x)
    (hx : 2 ≤ x) (hb : x < oddCap 89 q) (hq : 3 ≤ q) (hu : q ≤ 3) : False := by
  interval_cases q
  · exact gap_89_3 hs hx hb hy


theorem trivial_ge17 (hs : IsSolution p x y z ε q) (hp : 17 ≤ p) (hq : 3 ≤ q) :
    IsTrivialSolution x y z ε q := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨hu,hx⟩ := odd_bounds hs (by omega) hq hn
  have hlim := exponent_lt_14 hs hp hq hn
  obtain ⟨X,Y,h,_,he,_,hy,hX,_⟩ := hs.normalization hn
  rw [← he] at hx
  unfold oddLimit at hu
  have hp97 : p < 97 := by split_ifs at hu <;> omega
  rcases shortlist hs.hp hp hp97 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check17 h hy hX hx hq (by split_ifs at hu <;> omega)
  · exact check19 h hy hX hx hq (by split_ifs at hu <;> omega)
  · exact check23 h hy hX hx hq (by split_ifs at hu <;> omega)
  · exact check29 h hy hX hx hq (by split_ifs at hu <;> omega)
  · exact check31 h hy hX hx hq (by split_ifs at hu <;> omega)
  · exact check37 h hy hX hx hq (by split_ifs at hu <;> omega)
  · exact check41 h hy hX hx hq (by split_ifs at hu <;> omega)
  · exact check43 h hy hX hx hq (by split_ifs at hu <;> omega)
  · exact check47 h hy hX hx hq (by split_ifs at hu <;> omega)
  · exact check53 h hy hX hx hq (by split_ifs at hu <;> omega)
  · exact check59 h hy hX hx hq (by split_ifs at hu <;> omega)
  · exact check61 h hy hX hx hq (by split_ifs at hu <;> omega)
  · exact check67 h hy hX hx hq (by split_ifs at hu <;> omega)
  · exact check71 h hy hX hx hq (by split_ifs at hu <;> omega)
  · exact check73 h hy hX hx hq (by split_ifs at hu <;> omega)
  · exact check79 h hy hX hx hq (by split_ifs at hu <;> omega)
  · exact check83 h hy hX hx hq (by split_ifs at hu <;> omega)
  · exact check89 h hy hX hx hq (by split_ifs at hu <;> omega)

end CyclotomicForms.Section3
