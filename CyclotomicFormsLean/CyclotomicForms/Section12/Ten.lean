import CyclotomicForms.Section6.FiveDone
import CyclotomicForms.Section12.Twelve

/-! Ten residual triples after settling the fifth-form cubic. Nine are
squares, and the last is the untwisted seventh-form cubic. -/
namespace CyclotomicForms

variable {p n ε : ℕ} {x y z : ℤ}

def tenTriples : Finset ((ℕ × ℕ) × ℕ) :=
  (twelveTriples.erase ((5,3),0)).erase ((5,3),1)

theorem tenTriples_card : tenTriples.card = 10 := by decide

theorem tenTriples_exact : tenTriples =
    {((7,2),0), ((11,2),0), ((11,2),1), ((13,2),0), ((13,2),1),
     ((17,2),0), ((17,2),1), ((19,2),0), ((19,2),1), ((7,3),0)} := by decide

/-- The remaining exclusions are indexed by triples including the twist. -/
def TenTripleExclusions : Prop :=
  ∀ {p n ε : ℕ} {x y z : ℤ}, ((p,n),ε) ∈ tenTriples →
    IsSolution p x y z ε n → IsTrivialSolution x y z ε n

structure TenCases : Prop where
  squares : RemainingSquarePoints
  cube7 : SharpSevenCube

theorem classification_iff_ten_triples : ClassificationTheorem ↔ TenTripleExclusions := by
  rw [classification_iff_twelve]
  constructor
  · intro h p n ε x y z hm hs
    exact h (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)) hs
  · intro h p n ε x y z hm hs
    rw [show twelveTriples = insert ((5,3),0) (insert ((5,3),1) tenTriples) by decide] at hm
    simp only [Finset.mem_insert,Prod.mk.injEq] at hm
    rcases hm with ⟨⟨rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl⟩ | hm
    · exact Section6.trivial_five_cube hs
    · exact Section6.trivial_five_cube hs
    · exact h hm hs

theorem classification_off_ten_triples (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 1 < n) (hm : ((p,n),ε) ∉ tenTriples) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  by_cases h : (p,n) = (5,3)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨fun hs ↦ .inr (.inl ⟨by decide,Section6.trivial_five_cube hs⟩),
      fun hc ↦ hc.isSolution hp ho he hn⟩
  apply classification_off_twelve_triples hp ho he hn
  intro ht
  apply hm
  exact Finset.mem_erase.mpr ⟨fun heq ↦ h (congrArg Prod.fst heq),
    Finset.mem_erase.mpr ⟨fun heq ↦ h (congrArg Prod.fst heq),ht⟩⟩

theorem classification_iff_ten_cases : ClassificationTheorem ↔ TenCases := by
  rw [classification_iff_twelve_cases]
  refine ⟨fun h ↦ ⟨h.squares,h.cube7⟩,fun h ↦ ⟨h.squares,?_,h.cube7⟩⟩
  intro X Y z ε k v hs hy
  exact ((hy.trans_le (le_abs_self _)).ne' (Section6.trivial_five_cube hs).abs_eq).elim

/-- Full classification for the fifth form, including the exceptional squares. -/
theorem classification_five (he : ε = 0 ∨ ε = 1) (hn : 1 < n) :
    IsSolution 5 x y z ε n ↔ Classified 5 x y z ε n := by
  apply classification_off_ten_triples (by decide) (by decide) he hn
  simp [tenTriples_exact]

/-- Classification of all twisted forms at every exponent at least three. -/
theorem classification_twist_from_three (hp : p.Prime) (ho : Odd p) (hn : 3 ≤ n) :
    IsSolution p x y z 1 n ↔ Classified p x y z 1 n := by
  apply classification_off_ten_triples hp ho (.inr rfl) (by omega)
  simp [tenTriples_exact]
  omega

end CyclotomicForms
