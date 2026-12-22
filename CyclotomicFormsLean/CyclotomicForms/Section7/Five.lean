import CyclotomicForms.Section7.Decomposition
import CyclotomicForms.Section7.RankZero
import CyclotomicForms.Section7.Infinitude

/-!
# Theorem 1.1(3) and the even powers at index five
-/
namespace CyclotomicForms
open Fourth
variable {x y z : ℤ} {ε n : ℕ}

/-- The square family is disjoint from the diagonal. -/
theorem IsExceptionalSquare.nontrivial (h : IsExceptionalSquare x y z) : |x| ≠ |y| := by
  intro he
  obtain ⟨m, u, v, hns, a, b, c, _, _, hp, hr⟩ := h
  obtain ⟨hv, hx, hy, _⟩ := hp
  obtain ⟨_, hs, hd⟩ := Quintic.primitive_pair (r := u / v) hx hy
  have hab : |a| = |b| := by
    rcases hr.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simpa [eq_comm] using he
  have hab' := (abs_eq_abs.mp hab).resolve_right (by intro e; omega)
  have hsum : (a : ℚ) + b ≠ 0 := by exact_mod_cast hs
  have hl : (a : ℚ) - b = 0 := by rw [hab', sub_self]
  rw [hl] at hd
  have hu := (mul_eq_zero.mp hd.symm).resolve_left hsum
  have hz := (div_eq_zero_iff.mp hu).resolve_right hv
  have hec := (E0_nonsingular_iff u v).mp hns
  rw [hz] at hec
  exact hv (by nlinarith)

/-- Every allowed index gives an integral nontrivial solution, with the
coordinates and the absolute value of the ordinate specified in Theorem 1.1. -/
def QuinticFamilyTotal : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ U V : ℚ, ∃ hns : E0.Nonsingular U V,
    m • E0_P = WeierstrassCurve.Affine.Point.some U V hns ∧
    ∃ x y z : ℤ, QuinticSquareOfPoint U V x y z ∧ IsSolution 5 x y z 0 2 ∧ |x| ≠ |y|

theorem quinticFamily_total : QuinticFamilyTotal := by
  intro m hm
  obtain ⟨U, V, hns, he, hv⟩ := Quintic.multiple_affine (by omega : 0 < m)
  let r := U / V
  let g : ℤ := Int.gcd (r.den + r.num) (r.den - r.num)
  let x : ℤ := (r.den + r.num) / g
  let y : ℤ := (r.den - r.num) / g
  obtain ⟨_, _, hd⟩ := Quintic.primitive_pair (x := x) (y := y) (r := r) rfl rfl
  obtain ⟨z, hz⟩ := Quintic.integral_ordinate hns hv hd
  have hq : QuinticSquareOfPoint U V x y z := ⟨hv, rfl, rfl, hz⟩
  have hc : IsExceptionalSquare x y z :=
    ⟨m, U, V, hns, x, y, z, hm, he, hq, Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
  exact ⟨U, V, hns, he, x, y, z, hq, hc.to_solution, hc.nontrivial⟩

theorem no_twisted_even_five (he : 2 ∣ n) (h : IsSolution 5 x y z 1 n) : False :=
  noTwistedSquare_five (h.reduceExponent (by decide : 1 < 2) he)

/-- The full square classification, including both twists. -/
theorem five_square_iff :
    IsSolution 5 x y z ε 2 ↔ IsTrivialSolution x y z ε 2 ∨
      (ε = 0 ∧ IsExceptionalSquare x y z) := by
  constructor
  · intro h
    by_cases hd : |x| = |y|
    · exact Or.inl (h.trivial_of_abs_eq hd)
    rcases h.hε with rfl|rfl
    · exact Or.inr ⟨rfl,h.exceptional_of_generated hd generated_E0⟩
    · exact (noTwistedSquare_five h).elim
  · rintro (ht|⟨rfl,he⟩)
    · exact ht.isSolution (by decide) (by decide) (by decide)
    · exact he.to_solution

theorem exceptional_iff :
    IsExceptionalSquare x y z ↔ IsSolution 5 x y z 0 2 ∧ |x| ≠ |y| := by
  exact ⟨fun h ↦ ⟨h.to_solution,h.nontrivial⟩,fun ⟨h,hd⟩ ↦ h.exceptional_of_generated hd generated_E0⟩

/-- No appeal to Proposition 5.1. The bound is on the solution being tested. -/
theorem four_dvd_bounded_five (hn : 4 ∣ n) (h : IsSolution 5 x y z ε n)
    (small : Real.log (max |(x : ℝ)| |(y : ℝ)|) < 400) : IsTrivialSolution x y z ε n := by
  apply h.trivial_of_abs_eq
  by_contra hne
  rcases h.hε with rfl|rfl
  · obtain ⟨H,hH⟩ := height_exists
    exact exclude_bounded generated_E0 hH.growth (h.reduceExponent (by decide : 1 < 4) hn) hne small
  · exact no_twisted_even_five (dvd_trans (by decide : 2 ∣ 4) hn) h

theorem noFourth_of_smallField (small : SmallFieldBound) : NoFourth := by
  intro x y z h hd
  exact hd (four_dvd_bounded_five (dvd_refl 4) h (small h hd)).abs_eq

end CyclotomicForms
