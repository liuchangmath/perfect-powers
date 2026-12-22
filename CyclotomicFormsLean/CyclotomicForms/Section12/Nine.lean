import CyclotomicForms.Section12.Ten
import CyclotomicForms.Section6.SevenDone

/-! All exponents above two. The remaining obligations are exactly nine square cases. -/
namespace CyclotomicForms
open Section6
variable {p n ε : ℕ} {x y z : ℤ}

theorem cubic_points : CubicPoints :=
  ⟨FiveDone.real_fifth,FiveDone.fermat_reality,seven_reality,fixed_forty_nine⟩

theorem cube_exclusions : CubeExclusions := cubic_points.excludes

theorem classification_from_three (hp : p.Prime) (ho : Odd p)
    (he : ε=0 ∨ ε=1) (hn : 3 ≤ n) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n :=
  classification_from_three_of_points cubic_points hp ho he hn

theorem trivial_from_three (hp : 5 ≤ p) (hn : 3 ≤ n) (hs : IsSolution p x y z ε n) :
    IsTrivialSolution x y z ε n := by
  rcases (classification_from_three hs.hp hs.hodd hs.hε hn).mp hs with
    ⟨h,_⟩ | ⟨_,h⟩ | ⟨_,h,_⟩
  · omega
  · exact h
  · omega

def nineTriples : Finset ((ℕ × ℕ) × ℕ) := tenTriples.erase ((7,3),0)

theorem nineTriples_card : nineTriples.card = 9 := by decide

theorem nineTriples_exact : nineTriples =
    {((7,2),0), ((11,2),0), ((11,2),1), ((13,2),0), ((13,2),1),
     ((17,2),0), ((17,2),1), ((19,2),0), ((19,2),1)} := by decide

def NineTripleExclusions : Prop :=
  ∀ {p n ε : ℕ} {x y z : ℤ}, ((p,n),ε) ∈ nineTriples →
    IsSolution p x y z ε n → IsTrivialSolution x y z ε n

theorem classification_iff_nine_triples : ClassificationTheorem ↔ NineTripleExclusions := by
  rw [classification_iff_ten_triples]
  constructor
  · intro h p n ε x y z hm hs
    exact h (Finset.mem_of_mem_erase hm) hs
  · intro h p n ε x y z hm hs
    by_cases heq : ((p,n),ε)=((7,3),0)
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl,rfl⟩,rfl⟩
      exact trivial_seven_cube hs
    · exact h (Finset.mem_erase.mpr ⟨heq,hm⟩) hs

theorem classification_off_nine_triples (hp : p.Prime) (ho : Odd p)
    (he : ε=0 ∨ ε=1) (hn : 1 < n) (hm : ((p,n),ε) ∉ nineTriples) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  by_cases h : 3 ≤ n
  · exact classification_from_three hp ho he h
  exact classification_off_ten_triples hp ho he hn (fun ht ↦
    hm (Finset.mem_erase.mpr ⟨fun eq ↦ h (by simp only [Prod.mk.injEq] at eq; omega),ht⟩))

theorem classification_iff_squares : ClassificationTheorem ↔ RemainingSquarePoints := by
  rw [classification_iff_points_and_cubes,square_points_iff_reduced]
  exact ⟨And.left,fun h ↦ ⟨h,cube_exclusions⟩⟩

end CyclotomicForms
