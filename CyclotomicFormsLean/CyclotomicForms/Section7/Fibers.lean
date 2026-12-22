import CyclotomicForms.Section7.PositiveMultiples
import CyclotomicForms.Section7.Parametrization

/-!
# Finiteness of the index fibers of the parameter r = U/V

Equal ratios determine the quartic ordinate up to sign. Each choice then
determines the elliptic point by (9), and its positive index by non-torsion.
-/

namespace CyclotomicForms.Fourth
open WeierstrassCurve.Affine

private lemma index_eq {i j : ℕ} (he : i • E0_P = j • E0_P) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · apply (E0_P_nontorsion (j-i) (by omega) ?_).elim
    have hc := congrArg (fun k : ℕ ↦ k • E0_P) (Nat.sub_add_cancel h.le)
    rw [add_nsmul, he] at hc
    exact add_right_cancel (hc.trans (zero_add _).symm)
  · exact h
  · apply (E0_P_nontorsion (i-j) (by omega) ?_).elim
    have hc := congrArg (fun k : ℕ ↦ k • E0_P) (Nat.sub_add_cancel h.le)
    rw [add_nsmul, he] at hc
    exact add_right_cancel (hc.trans (zero_add _).symm)

private lemma recovery {x y : ℚ} (h : E0.Nonsingular x y) (hy : y ≠ 0) :
    ((ordinate (x,y) + 1) / (2 * (x / y)^2) + 10 / 4, x / (x / y)) = (x,y) := by
  have hr := Quintic.ec_to_quartic (A := 10) (B := 5) (U := x) hy (by
    norm_num
    exact (E0_nonsingular_iff _ _).mp h)
  dsimp only at hr
  exact Prod.ext (by norm_num [ordinate] at hr ⊢; exact hr.2.2.1) hr.2.2.2

private lemma index_unique {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hr : ratio (i • E0_P) = ratio (j • E0_P))
    (hw : ordinate (coords (i • E0_P)) = ordinate (coords (j • E0_P))) :
    i = j := by
  obtain ⟨x, y, h, he, hy⟩ := Quintic.multiple_affine hi
  obtain ⟨a, b, ha, he', hb⟩ := Quintic.multiple_affine hj
  rw [he, he'] at hr hw
  change x/y = a/b at hr
  change ordinate (x,y) = ordinate (a,b) at hw
  have hx : x = a := by
    have h1 := congrArg Prod.fst (recovery h hy)
    dsimp only at h1
    rw [hw, hr] at h1
    exact h1.symm.trans (congrArg Prod.fst (recovery ha hb))
  have hxy := recovery h hy
  rw [hw, hr, hx, recovery ha hb] at hxy
  have hby : b = y := congrArg Prod.snd hxy
  apply index_eq
  rw [he, he']
  subst a b
  rfl

def fiber (r : ℚ) := {m : ℕ | 0 < m ∧ ratio (m • E0_P) = r}

theorem fiber_finite (r : ℚ) : (fiber r).Finite := by
  let S := fun w : ℚ ↦ {i ∈ fiber r | ordinate (coords (i • E0_P)) = w}
  have hS (w : ℚ) : (S w).Subsingleton := by
    intro i hi j hj
    exact index_unique hi.1.1 hj.1.1 (hi.1.2.trans hj.1.2.symm) (hi.2.trans hj.2.symm)
  rcases (fiber r).eq_empty_or_nonempty with h | ⟨i, hi⟩
  · rw [h]; exact Set.finite_empty
  let w := ordinate (coords (i • E0_P))
  apply ((hS w).finite.union (hS (-w)).finite).subset
  intro j hj
  have he : ordinate (coords (j • E0_P)) ^ 2 = ordinate (coords (i • E0_P)) ^ 2 := by
    rw [quartic, quartic, hj.2, hi.2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact Or.inl ⟨hj, h⟩
  · exact Or.inr ⟨hj, h⟩

end CyclotomicForms.Fourth
