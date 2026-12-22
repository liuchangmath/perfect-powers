import CyclotomicForms.Squares.SevenSquareKummer
import CyclotomicForms.Squares.UnifiedDescent

/-!
# From the two Kummer classes to the induction hypothesis

The hypotheses below concern representatives up to squares. The assertions
about the class group, units, and the exceptional pair of places at 17 are
not assumed as axioms. They will be needed to supply the explicit cover.
-/
namespace CyclotomicForms.SquareDescent
open SevenSquareHalf SevenSquareKummer WeierstrassCurve.Affine

variable {K ι : Type*} [Field K] [DecidableEq K] {a b : K}

/-- Both components agree modulo squares with those of a two-torsion point. -/
def TorsionClass (S : (E a b).Point) : Prop :=
  ∃ T : (E a b).Point, (2:ℕ) • T = 0 ∧ IsSquare (d0 S * d0 T) ∧ IsSquare (d1 S * d1 T)

theorem four_of_class (h2 : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    {S : (E a b).Point} (h : TorsionClass S) :
    ∃ Y : (E a b).Point, (2:ℕ) • S = (4:ℕ) • Y := by
  obtain ⟨T,hT,h0,h1⟩ := h
  have hd0 : deriv a b 0 ≠ 0 := by simpa [deriv] using mul_ne_zero ha hb
  have hd1 : deriv a b (-a) ≠ 0 := by
    rw [show deriv a b (-a) = a*(a-b) by unfold deriv; ring]
    exact mul_ne_zero ha (sub_ne_zero.mpr hab)
  have h₀ : IsSquare (d0 (S + T)) := by
    have hn : d0 S * d0 T ≠ 0 := mul_ne_zero (delta_ne_zero hd0 S) (delta_ne_zero hd0 T)
    have hh := (d0_add S T).div h0
    rwa [mul_div_cancel_left₀ _ hn] at hh
  have h₁ : IsSquare (d1 (S + T)) := by
    have hn : d1 S * d1 T ≠ 0 := mul_ne_zero (delta_ne_zero hd1 S) (delta_ne_zero hd1 T)
    have hh := (d1_add S T).div h1
    rwa [mul_div_cancel_left₀ _ hn] at hh
  obtain ⟨Y,hY⟩ := (two_components_iff_double h2 ha hb hab _).mp ⟨h₀,h₁⟩
  refine ⟨Y,?_⟩
  rw [show (4:ℕ) • Y = (2:ℕ) • ((2:ℕ) • Y) from mul_smul (2:ℕ) 2 Y,
    hY,smul_add,hT,add_zero]

/-- In the split case an exceptional class is handled by a direct local
condition on the double at one of the places. -/
theorem split_of_classes (h2 : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    {R P : (E a b).Point} (hr : (2:ℕ) • R = P)
    (depth : ι → (E a b).Point → ℕ) (safe : ι → (E a b).Point → Prop)
    (cover : ∀ S, TorsionClass S ∨ TorsionClass (S-R) ∨
      ∃ i, depth i ((2:ℕ) • S) = 1 ∧ safe i ((2:ℕ) • S)) :
    ∀ S, (∃ Y : (E a b).Point, (2:ℕ) • S = (4:ℕ) • Y) ∨
      (∃ Y : (E a b).Point, (2:ℕ) • S = P + (4:ℕ) • Y) ∨
      ∃ i, depth i ((2:ℕ) • S) = 1 ∧ safe i ((2:ℕ) • S) := by
  intro S
  rcases cover S with h|h|h
  · exact .inl (four_of_class h2 ha hb hab h)
  · obtain ⟨Y,hY⟩ := four_of_class h2 ha hb hab h
    refine .inr (.inl ⟨Y,?_⟩)
    rw [← hY,smul_sub,hr,add_comm,sub_add_cancel]
  exact .inr (.inr h)

end CyclotomicForms.SquareDescent
