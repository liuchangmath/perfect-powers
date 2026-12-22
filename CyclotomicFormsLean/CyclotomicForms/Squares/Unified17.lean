module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Two residue fields for the seventeenth form

Sections 5 and 6 of UNIFIED.md. The residue of t is v and the residue of
t₃ is v³ + v. Thus A and B reduce to 1/v and 1/(v³+v). No specific
construction of a finite field or choice of an embedding is required.

The values of e and κ obtained from the global square classes remain
explicit inputs to the two mixed cases.
-/

public section
namespace CyclotomicForms.Unified17

variable {K : Type*} [Field K] {i x e κ v A B : K}

/-- The four possible local characters after translation by two-torsion. -/
def Translates (i e κ : K) : Prop :=
  i = e ∨ i = e + κ ∨ i = e + 1 ∨ i = e + κ + 1

/-- A leading coefficient avoiding the two rationality obstructions. -/
def Safe (r d : K) : Prop := r ≠ 0 ∧ r ≠ 1 ∧ r ≠ d

/-- The local conditions (L) at the point 2P. -/
def Pivot (A B : K) : Prop :=
  A ≠ 0 ∧ B ≠ 0 ∧ A+B ≠ 0 ∧ A+B ≠ 1 ∧ Safe ((A+B)^2/(A*B)) (A*B)

/-- Leading coefficient of the double, in terms of the local character. -/
def lead (i : K) : K := 1 / (i * (i + 1))

variable [CharP K 2]

/-- Convert the character formula into the reduced duplication formula. -/
theorem lead_of_x (hi : i = 1/(1+x)) (h₀ : i ≠ 0) (h₁ : i ≠ 1) :
    x ≠ 0 ∧ x ≠ 1 ∧ (1+x)^2/x = lead i := by
  have ht := CharTwo.two_eq_zero (R := K)
  unfold lead
  grind

theorem pivot_one (hv : v^4 + v + 1 = 0)
    (hA : A = 1/v) (hB : B = 1/(v^3+v)) :
    A+B = v^2+1 ∧ A*B = v^2+v ∧ (A+B)^2/(A*B) = v^3+v^2+v ∧ Pivot A B := by
  have ht := CharTwo.two_eq_zero (R := K)
  have ha : A = v^3 + 1 := by grind
  have hb : B = v^3 + v^2 := by grind
  clear hA hB
  subst A B
  unfold Pivot Safe
  grind

theorem pivot_two (hv : v^4 + v^3 + v^2 + v + 1 = 0)
    (hA : A = 1/v) (hB : B = 1/(v^3+v)) :
    A+B = v^3+v^2 ∧ A*B = v^3+v^2+v ∧ (A+B)^2/(A*B) = v+1 ∧ Pivot A B := by
  have ht := CharTwo.two_eq_zero (R := K)
  have ha : A = v^3 + v^2 + v + 1 := by grind
  have hb : B = v + 1 := by grind
  clear hA hB
  subst A B
  unfold Pivot Safe
  grind

private theorem mixed_of_pair {d r s : K}
    (hi : Translates i e κ)
    (hr : lead e = r) (hs : lead (e + κ) = s)
    (h₁ : Safe r d) (h₂ : Safe s d) :
    i ≠ 0 ∧ i ≠ 1 ∧ Safe (lead i) d ∧ (lead i = r ∨ lead i = s) := by
  have ht := CharTwo.two_eq_zero (R := K)
  have add (u : K) : lead (u+1) = lead u := by
    unfold lead
    grind
  have h : lead i = r ∨ lead i = s := by
    rcases hi with rfl | rfl | rfl | rfl
    · exact Or.inl hr
    · exact Or.inr hs
    · exact Or.inl ((add _).trans hr)
    · exact Or.inr ((add _).trans hs)
  have hl : Safe (lead i) d := h.elim (fun he => he.symm ▸ h₁) (fun he => he.symm ▸ h₂)
  have hn := hl.1
  unfold lead at hn
  exact ⟨by grind, by grind, hl, h⟩

theorem mixed_one (hv : v^4 + v + 1 = 0)
    (hA : A = 1/v) (hB : B = 1/(v^3+v))
    (he : e = v^3+v^2+v+1) (hκ : κ = v^3+v^2) (hi : Translates i e κ) :
    i ≠ 0 ∧ i ≠ 1 ∧ Safe (lead i) (A*B) ∧
      (lead i = v^3+v+1 ∨ lead i = v^2+v+1) := by
  have ht := CharTwo.two_eq_zero (R := K)
  rw [(pivot_one hv hA hB).2.1]
  clear hA hB
  subst e κ
  have h0 : v ≠ 0 := by grind
  have h1 : v ≠ 1 := by grind
  apply mixed_of_pair hi
  · unfold lead; grind
  · unfold lead; grind
  · unfold Safe; grind
  · unfold Safe; grind

theorem mixed_two (hv : v^4 + v^3 + v^2 + v + 1 = 0)
    (hA : A = 1/v) (hB : B = 1/(v^3+v))
    (he : e = v+1) (hκ : κ = v^3+1) (hi : Translates i e κ) :
    i ≠ 0 ∧ i ≠ 1 ∧ Safe (lead i) (A*B) ∧
      (lead i = v^2+1 ∨ lead i = v^3+v^2+1) := by
  have ht := CharTwo.two_eq_zero (R := K)
  rw [(pivot_two hv hA hB).2.1]
  clear hA hB
  subst e κ
  have h0 : v ≠ 0 := by grind
  have h1 : v ≠ 1 := by grind
  apply mixed_of_pair hi
  · unfold lead; grind
  · unfold lead; grind
  · unfold Safe; grind
  · unfold Safe; grind

/-- The translated characters themselves also avoid the residue of AB,
although only the restriction on their leading coefficients is needed. -/
theorem translated_avoid_product
    (h : (v^4 + v + 1 = 0 ∧ e = v^3+v^2+v+1 ∧ κ = v^3+v^2) ∨
      (v^4 + v^3 + v^2 + v + 1 = 0 ∧ e = v+1 ∧ κ = v^3+1))
    (hA : A = 1/v) (hB : B = 1/(v^3+v))
    (hi : Translates i e κ) : i ≠ A*B := by
  have ht := CharTwo.two_eq_zero (R := K)
  rcases h with ⟨hv, he, hk⟩ | ⟨hv, he, hk⟩
  · rw [(pivot_one hv hA hB).2.1]
    clear hA hB
    subst e κ
    rcases hi with rfl | rfl | rfl | rfl <;> grind
  · rw [(pivot_two hv hA hB).2.1]
    clear hA hB
    subst e κ
    rcases hi with rfl | rfl | rfl | rfl <;> grind

/-- The two rows in Section 5 are alternatives tied to the chosen prime.
The input x is the reduced abscissa after a two-torsion translation. -/
theorem mixed_duplicate
    (h : (v^4 + v + 1 = 0 ∧ e = v^3+v^2+v+1 ∧ κ = v^3+v^2) ∨
      (v^4 + v^3 + v^2 + v + 1 = 0 ∧ e = v+1 ∧ κ = v^3+1))
    (hA : A = 1/v) (hB : B = 1/(v^3+v))
    (hi : Translates i e κ) (hx : i = 1/(1+x)) :
    x ≠ 0 ∧ x ≠ 1 ∧ x*(x+1)*(x+1) ≠ 0 ∧
      Safe ((x^2-1)^2 / (x*(x+1)*(x+1))) (A*B) := by
  have H : i ≠ 0 ∧ i ≠ 1 ∧ Safe (lead i) (A*B) := by
    rcases h with ⟨hv, he, hk⟩ | ⟨hv, he, hk⟩
    · obtain ⟨h0, h1, hs, _⟩ := mixed_one hv hA hB he hk hi
      exact ⟨h0, h1, hs⟩
    · obtain ⟨h0, h1, hs, _⟩ := mixed_two hv hA hB he hk hi
      exact ⟨h0, h1, hs⟩
  obtain ⟨h0, h1, hr⟩ := lead_of_x hx H.1 H.2.1
  have ht := CharTwo.two_eq_zero (R := K)
  have hd : x*(x+1)*(x+1) ≠ 0 := by grind
  have hf : (x^2-1)^2 / (x*(x+1)*(x+1)) = (1+x)^2/x := by grind
  exact ⟨h0, h1, hd, by rw [hf, hr]; exact H.2.2⟩

omit [CharP K 2] in
/-- The leading coefficient after translation by ±P is not rational.
Here y is the residue of the ordinate multiplied by the normalizing power
of 2. This implication also applies to the primes where 2 is inert. -/
theorem shift_nontrivial {W y r : K}
    (hW : W^2 = A*B) (hd : A*B ≠ 0) (hy : y^2 = r^3)
    (hr : r ≠ 0) (hne : r ≠ A*B) :
    W*y/r^2 ≠ 0 ∧ W*y/r^2 ≠ 1 := by
  grind

end CyclotomicForms.Unified17
