import CyclotomicForms.Section7.FourthReduction
import CyclotomicForms.Section7.NonTorsion

/-!
# Primitive reconstruction of the untwisted quintic square solutions
-/
namespace CyclotomicForms
open WeierstrassCurve.Affine Fourth

namespace Quintic

/-- Two primitive integer vectors giving the same projective point differ by a unit. -/
lemma primitive_unique {x y a b : ℤ} (h : Int.gcd x y = 1) (ha : Int.gcd a b = 1)
    (he : x*b = y*a) : (x = a ∧ y = b) ∨ (x = -a ∧ y = -b) := by
  let c := x * Int.gcdA a b + y * Int.gcdB a b
  have hb := Int.gcd_eq_gcd_ab a b
  rw [ha, Nat.cast_one] at hb
  have hx : x = c * a := by
    unfold c
    linear_combination x * hb + Int.gcdB a b * he
  have hy : y = c * b := by
    unfold c
    linear_combination y * hb - Int.gcdA a b * he
  have hd : c ∣ 1 := Int.gcd_eq_one_iff.mp h c ⟨_, hx⟩ ⟨_, hy⟩
  have habs := Int.isUnit_iff_abs_eq.mp (isUnit_of_dvd_one hd)
  rcases abs_eq_abs.mp (habs.trans (abs_one : |(1 : ℤ)| = 1).symm) with h1 | h1
  · exact Or.inl (by rw [h1] at hx hy; simpa using And.intro hx hy)
  · exact Or.inr (by rw [h1] at hx hy; simpa using And.intro hx hy)

lemma reconstruct {x y a b : ℤ} {r : ℚ} (h : Int.gcd x y = 1) (ha : Int.gcd a b = 1)
    (hr : (a : ℚ) - b = (a + b) * r)
    (hs : |((x:ℚ) - y) / (x + y)| = |r|) (hne : x+y ≠ 0) (z : ℤ) :
    SameOrbit x y z a b z := by
  have hd : (x : ℚ) + y ≠ 0 := by exact_mod_cast hne
  refine ⟨?_, .inl rfl⟩
  rcases abs_eq_abs.mp hs with hs | hs
  · rw [div_eq_iff hd] at hs
    have he : (x:ℚ) * b = y * a := by
      linear_combination (a + b : ℚ) / 2 * hs - (x + y : ℚ) / 2 * hr
    have h' := primitive_unique h ha (by exact_mod_cast he)
    exact h'.elim Or.inl (fun h'' ↦ .inr (.inr (.inl h'')))
  · rw [div_eq_iff hd] at hs
    have he : (x:ℚ) * a = y * b := by
      linear_combination (a + b : ℚ) / 2 * hs + (x + y : ℚ) / 2 * hr
    rw [Int.gcd_comm] at ha
    have h' := primitive_unique h ha (by exact_mod_cast he)
    exact h'.elim (fun h'' ↦ .inr (.inl h'')) (fun h'' ↦ .inr (.inr (.inr h'')))

end Quintic

theorem SameOrbit.sum_sq {x y z a b c : ℤ} (h : SameOrbit x y z a b c) :
    ((x : ℚ) + y)^2 = ((a : ℚ) + b)^2 := by
  rcases h.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    push_cast <;> ring

/-- Necessity of Theorem 1.1(3), using only the generation statement for E₀. -/
theorem IsSolution.exceptional_of_generated {x y z : ℤ} (h : IsSolution 5 x y z 0 2)
    (hne : |x| ≠ |y|) (gen : Generated) : IsExceptionalSquare x y z := by
  obtain ⟨Q, hq, hw, h0, h1, _⟩ := Fourth.lift h hne
  obtain ⟨m, hm⟩ := gen Q
  have hl := hm.index_ge_two h0 h1
  have hr := hm.ratio_abs
  have hω := hm.ordinate_abs
  have hR : ratio (m • E0_P) ≠ 0 := by
    intro e
    rw [e, abs_zero, abs_eq_zero] at hr
    exact h0 hr
  rw [hq] at hr
  rw [hw] at hω
  cases hpt : m • E0_P with
  | zero =>
    rw [hpt] at hR
    exact (hR (by norm_num [ratio, coords])).elim
  | some U V hns =>
    rw [hpt] at hr hω hR
    change U / V ≠ 0 at hR
    have hv : V ≠ 0 := by intro e; exact hR (by simp [e])
    let r := U / V
    let g : ℤ := Int.gcd (r.den + r.num) (r.den - r.num)
    let a := (r.den + r.num : ℤ) / g
    let b := (r.den - r.num : ℤ) / g
    have ht := Quintic.primitive_pair (r := r) (x := a) (y := b) rfl rfl
    have hso := Quintic.reconstruct h.hcop ht.1 ht.2.2 hr h.add_ne_zero z
    refine ⟨m, U, V, hns, a, b, z, hl, hpt, ⟨hv, rfl, rfl, ?_⟩, hso⟩
    change |(z : ℚ)| = ((a : ℚ) + b)^2 / 4 * |ordinate (coords (Point.some U V hns))|
    rw [← hso.sum_sq, ← hω, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℚ) ≤ 4),
      abs_of_nonneg (sq_nonneg ((x : ℚ) + y))]
    have hs : (x : ℚ) + y ≠ 0 := by exact_mod_cast h.add_ne_zero
    field_simp

theorem IsExceptionalSquare.to_solution {x y z : ℤ} (h : IsExceptionalSquare x y z) :
    IsSolution 5 x y z 0 2 :=
  h.isSolution_of_nontorsion E0_P_nontorsion

end CyclotomicForms
