import CyclotomicForms.Squares.GlobalCombine
import CyclotomicForms.Squares.FieldPID

namespace CyclotomicForms.SquareDescent
open NumberField SquareField

theorem ready7 (ε : ℕ) : Ready 7 ε := by
  let : IsPrincipalIdealRing (𝓞 (K 7)) := pid 7 (by decide)
  exact inert7 ε

theorem ready11 (ε : ℕ) : Ready 11 ε := by
  let : IsPrincipalIdealRing (𝓞 (K 11)) := pid 11 (by decide)
  exact inert11 ε

theorem ready13 (ε : ℕ) : Ready 13 ε := by
  let : IsPrincipalIdealRing (𝓞 (K 13)) := pid 13 (by decide)
  exact inert13 ε

theorem ready17 (ε : ℕ) : Ready 17 ε := by
  let : IsPrincipalIdealRing (𝓞 (K 17)) := pid 17 (by decide)
  exact combined17 ε

theorem ready19 (ε : ℕ) : Ready 19 ε := by
  let : IsPrincipalIdealRing (𝓞 (K 19)) := pid 19 (by decide)
  exact inert19 ε

end CyclotomicForms.SquareDescent

/-! Theorem 1.1 with the original quantifiers of Section12.Main. -/
namespace CyclotomicForms
open SquareDescent

theorem ready_nine (p ε : ℕ) (hm : ((p,2),ε) ∈ nineTriples) : Ready p ε := by
  have h : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
    rw [nineTriples_exact] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
    tauto
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ready7 ε
  · exact ready11 ε
  · exact ready13 ε
  · exact ready17 ε
  · exact ready19 ε

/-- The complete classification, including totality of the quintic family
and infinitely many positive primitive pairs. -/
theorem classification : ClassificationTheorem :=
  classification_of_arithmetic ready_nine

theorem nine_exclusions : NineTripleExclusions :=
  classification_iff_nine_triples.mp classification

theorem remaining_square_points : RemainingSquarePoints :=
  classification_iff_squares.mp classification

theorem classification_iff {p n ε : ℕ} {x y z : ℤ} (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 1 < n) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n :=
  classification.1 p x y z ε n hp ho he hn

theorem trivial_from_seven {p n ε : ℕ} {x y z : ℤ}
    (hp : 7 ≤ p) (h : IsSolution p x y z ε n) : IsTrivialSolution x y z ε n := by
  rcases (classification_iff h.hp h.hodd h.hε h.hn).mp h with ⟨e,_⟩|⟨_,ht⟩|⟨e,_⟩
  · omega
  · exact ht
  · omega

end CyclotomicForms
