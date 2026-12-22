import CyclotomicForms.Section7.Duplication
import CyclotomicForms.Section7.HeightCutoff
import CyclotomicForms.Section7.WeakDescent

/-!
# Generation of E₀(ℚ)

A point of least quadratic height outside the span of P and T could not be
divisible by two modulo T. If adding P makes it divisible, subtracting P does
too. The parallelogram identity then places the point in the finite search.
-/
namespace CyclotomicForms.Fourth
open WeierstrassCurve.Affine

private def InSpan (Q : E0.Point) : Prop := ∃ m : ℕ, Related Q (m • E0_P)

private lemma InSpan.neg {Q} (h : InSpan Q) : InSpan (-Q) := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m,hm.neg_left⟩

private lemma InSpan.addT {Q} (h : InSpan Q) : InSpan (Q + E0_T) := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m,hm.add_T_left⟩

private lemma InSpan.two {Q} (h : InSpan Q) : InSpan ((2:ℕ) • Q) := by
  obtain ⟨m,hm⟩ := h
  exact ⟨2*m,by rw [mul_smul]; exact hm.smul 2⟩

private lemma minus_step (m : ℕ) : InSpan (-(m • E0_P) + E0_P) := by
  cases m with
  | zero => exact ⟨1, Or.inl (by simp)⟩
  | succ n =>
    refine ⟨n, Or.inr (Or.inl ?_)⟩
    rw [succ_nsmul, neg_add, add_assoc, neg_add_cancel, add_zero]

private lemma InSpan.next {Q} (h : InSpan Q) : InSpan (Q + E0_P) := by
  obtain ⟨m,h⟩ := h
  have hn : InSpan (m • E0_P + E0_P) := ⟨m+1, Or.inl (succ_nsmul _ _).symm⟩
  rcases h with rfl|rfl|rfl|rfl
  · exact hn
  · exact minus_step m
  · rw [add_right_comm]; exact hn.addT
  · rw [add_right_comm]; exact (minus_step m).addT

private lemma InSpan.prev {Q} (h : InSpan Q) : InSpan (Q - E0_P) := by
  simpa [neg_add,sub_eq_add_neg,add_comm] using h.neg.next.neg

private def HasHalf (Q : E0.Point) : Prop :=
  ∃ R : E0.Point, Q = (2:ℕ) • R ∨ Q = (2:ℕ) • R + E0_T

private lemma halves {Q : E0.Point} (h : ∃ R : E0.Point, Related Q ((2:ℕ) • R)) :
    HasHalf Q := by
  obtain ⟨R,hr⟩ := h
  have he : (2:ℕ) • (-R) = -((2:ℕ) • R) := by rw [two_nsmul,two_nsmul,neg_add]
  rcases hr with h|h|h|h
  · exact ⟨R,Or.inl h⟩
  · exact ⟨-R,Or.inl (by rw [he]; exact h)⟩
  · exact ⟨R,Or.inr h⟩
  · exact ⟨-R,Or.inr (by rw [he]; exact h)⟩

private lemma HasHalf.minus {Q} (h : HasHalf (Q + E0_P)) : HasHalf (Q - E0_P) := by
  obtain ⟨R,hr⟩ := h
  refine ⟨R - E0_P, ?_⟩
  have he : Q - E0_P = (Q + E0_P) - (2:ℕ) • E0_P := by rw [two_nsmul]; abel
  rw [he,nsmul_sub]
  rcases hr with h|h
  · exact Or.inl (by rw [h])
  · right; rw [h]; abel

private lemma minimal_outside {H : E0.Point → ℝ} (h : HeightComparison H)
    {Q : E0.Point} (hQ : ¬ InSpan Q) :
    ∃ P : E0.Point, ¬ InSpan P ∧ ∀ R, ¬ InSpan R → H P ≤ H R := by
  let S := {R : E0.Point | ¬ InSpan R ∧ H R ≤ H Q}
  have hf : S.Finite := by
    apply (finite_naiveHeight_le E0 (H Q + Real.log 1600/3)).subset
    intro R hr
    change Point.naiveHeight R ≤ _
    rw [← naive_eq]
    unfold naive
    linarith [h.lower R,hr.2]
  obtain ⟨P,hp,hmin⟩ := Set.exists_min_image S H hf ⟨Q,hQ,le_rfl⟩
  refine ⟨P,hp.1,fun R hr ↦ ?_⟩
  rcases le_total (H R) (H Q) with hh|hh
  · exact hmin R ⟨hr,hh⟩
  · exact hp.2.trans hh

private lemma descent_generation {H : E0.Point → ℝ} (h : HeightComparison H)
    (weak : ∀ Q, (∃ R : E0.Point, Related Q ((2:ℕ) • R)) ∨
      (∃ R : E0.Point, Related (Q + E0_P) ((2:ℕ) • R)))
    (small : ∀ Q, 3 * H Q ≤ H E0_P → InSpan Q) : Generated := by
  intro X
  change InSpan X
  by_contra hx
  obtain ⟨Q,hQ,hmin⟩ := minimal_outside h hx
  have lower (A : E0.Point) (ha : ¬ InSpan A) (hh : HasHalf A) : 4 * H Q ≤ H A := by
    obtain ⟨R,hr⟩ := hh
    have hn : ¬ InSpan R := by
      intro he
      apply ha
      rcases hr with rfl|rfl
      · exact he.two
      · exact he.two.addT
    have he : H A = H ((2:ℕ) • R) := by
      rcases hr with rfl|rfl
      · rfl
      · exact h.add_T _
    rw [he,h.quadratic]
    norm_num
    linarith [hmin R hn]
  apply hQ
  apply small
  rcases weak Q with h0|h1
  · linarith [lower Q hQ (halves h0),h.generator.1]
  · have ha : ¬ InSpan (Q + E0_P) := fun h' ↦ hQ (by simpa using h'.prev)
    have hb : ¬ InSpan (Q - E0_P) := fun h' ↦ hQ (by simpa using h'.next)
    have hh := halves h1
    linarith [lower _ ha hh, lower _ hb hh.minus, h.parallelogram Q E0_P]

theorem generated_E0 : Generated := by
  obtain ⟨H,h⟩ := height_exists
  exact descent_generation h weak_descent (fun _ hs ↦ h.in_span_of_small hs)

end CyclotomicForms.Fourth
