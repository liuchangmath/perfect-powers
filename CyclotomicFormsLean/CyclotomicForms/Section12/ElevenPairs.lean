import CyclotomicForms.Section12.Progress

/-! A version of the equivalence phrased directly in the original variables. -/
namespace CyclotomicForms

def testPairs : Finset (ℕ × ℕ) :=
  {(7,2), (11,2), (13,2), (17,2), (19,2), (23,2),
   (5,3), (7,3), (5,5), (5,7), (5,11)}

theorem testPairs_card : testPairs.card = 11 := by decide

/-- No size or normalization hypotheses occur in this interface. -/
def ElevenExclusions : Prop :=
  ∀ {p n ε : ℕ} {x y z : ℤ}, (p,n) ∈ testPairs →
    IsSolution p x y z ε n → IsTrivialSolution x y z ε n

theorem classification_iff_eleven : ClassificationTheorem ↔ ElevenExclusions := by
  constructor
  · intro hc p n ε x y z hm hs
    rcases (hc.1 p x y z ε n hs.hp hs.hodd hs.hε hs.hn).mp hs with
      ⟨h3,_⟩ | ⟨_,ht⟩ | ⟨h5,h2,_⟩
    · simp [testPairs,h3] at hm
    · exact ht
    · simp [testPairs,h5,h2] at hm
  · intro he
    apply classification_iff_open_cases.mpr
    have impossible {p n ε : ℕ} {x y z : ℤ} (hm : (p,n) ∈ testPairs)
        (hs : IsSolution p x y z ε n) (hy : |y| < x) : False :=
      (hy.trans_le (le_abs_self _)).ne (he hm hs).abs_eq.symm
    constructor
    · intro p ε x y z hp hs hy _
      exact impossible (by rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) hs hy
    · intro p ε x y z hp hs hy _ _
      exact impossible (by rcases hp with rfl|rfl <;> decide) hs hy
    · intro q ε x y z hq hs hy _ _ _
      exact impossible (by rcases hq with rfl|rfl|rfl <;> decide) hs hy


/-- The entire complement of Covered, before lowering any exponent. -/
def outsideCovered : Finset (ℕ × ℕ) :=
  {(5,6), (5,9), (5,10), (7,4)} ∪ testPairs

theorem outsideCovered_card : outsideCovered.card = 15 := by decide

set_option maxHeartbeats 1600000 in
theorem mem_outsideCovered_iff {p n : ℕ} (hp : p.Prime) (ho : Odd p) (hn : 1 < n) :
    (p,n) ∈ outsideCovered ↔ ¬ Covered p n := by
  constructor
  · intro h
    simp only [outsideCovered, testPairs, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] at h
    unfold Covered
    omega
  · intro h
    have hl : p < 29 := by unfold Covered at h; omega
    have he : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
      have := Nat.odd_iff.mp ho
      interval_cases p <;> first | exact absurd hp (by decide) | omega
    simp only [outsideCovered, testPairs, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    unfold Covered at h
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp at h
    all_goals simp
    all_goals omega

/-- Each nontrivial solution outside Covered yields a nontrivial solution
at one of the eleven prime exponents with the same p, x, y and twist. -/
theorem reduce_outsideCovered {p n ε : ℕ} {x y z : ℤ} (hs : IsSolution p x y z ε n)
    (hc : ¬ Covered p n) (hn : ¬ IsTrivialSolution x y z ε n) :
    ∃ q : ℕ, (p,q) ∈ testPairs ∧ q.Prime ∧ q ∣ n ∧
      IsSolution p x y (z ^ (n / q)) ε q ∧ ¬ IsTrivialSolution x y (z ^ (n / q)) ε q := by
  have hm := (mem_outsideCovered_iff hs.hp hs.hodd hs.hn).mpr hc
  obtain ⟨q,hq,hp,hd⟩ : ∃ q : ℕ, (p,q) ∈ testPairs ∧ q.Prime ∧ q ∣ n := by
    simp only [outsideCovered, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | h
    · exact ⟨3,by decide⟩
    · exact ⟨3,by decide⟩
    · exact ⟨5,by decide⟩
    · exact ⟨2,by decide⟩
    · refine ⟨n,h,?_,dvd_refl _⟩
      simp only [testPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      have : n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
  exact ⟨q,hq,hp,hd,hs.reduceExponent hp.one_lt hd,
    fun ht => hn (hs.trivial_of_abs_eq ht.abs_eq)⟩

end CyclotomicForms
