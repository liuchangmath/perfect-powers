import CyclotomicForms.Section11.SevenBlocks
import CyclotomicForms.Section11.SevenIndexProof

/-! Both signed-vector checks applied to the two actual boxes. -/
namespace CyclotomicForms.Section11.SevenNorm

private theorem eliminate {c : Sieve} {a b : ℤ} {n : ℕ}
    (h : c.Clear 0 n) (hn : choices c.weights = n)
    (hd : ∀ z ∈ c.weights, c.M ∣ z.2 * z.1)
    (hw : weightSum c.weights ≡ 1 [MOD c.M])
    (ha : 0 < a) (hb : b ≠ 0) (ha' : a ≤ (c.A:ℤ)) (hb' : |b| ≤ (c.B:ℤ))
    (hp : ∀ p ∈ c.weights.map Prod.fst ++ c.aux, Pass a b p) : False := by
  have hp' : ∀ z ∈ c.weights, Pass a b z.1 := fun z hz =>
    hp _ (List.mem_append_left _ (List.mem_map.mpr ⟨z,hz,rfl⟩))
  obtain ⟨i,hi,ht⟩ := indexSum_exists hp' hd hw
  rw [hn] at hi
  rw [← abs_of_pos ha] at ha'
  exact h i (Nat.zero_le _) hi a b ha' hb' hb (fun p h => hp _ (List.mem_append_right _ h)) ht

theorem no_axis {a b : ℤ} (ha : 0 < a) (hb : b ≠ 0)
    (ha' : a ≤ 470000000) (hb' : |b| ≤ 27000000)
    (hp : ∀ p ∈ [7,139,211,281,349,631,2029,71,419,491,701], Pass a b p) : False :=
  eliminate axisClear (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ha hb ha' hb' hp

theorem no_pm {a b : ℤ} (ha : 0 < a) (hb : b ≠ 0)
    (ha' : a ≤ 1200000000) (hb' : |b| ≤ 540000000)
    (hp : ∀ p ∈ [71,211,281,421,491], Pass a b (p^2)) : False := by
  refine eliminate pmClear (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ha hb ha' hb' ?_
  intro p h
  change p ∈ [71^2,211^2,281^2,421^2,491^2] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact hp 71 (by decide)
  · exact hp 211 (by decide)
  · exact hp 281 (by decide)
  · exact hp 421 (by decide)
  · exact hp 491 (by decide)

end CyclotomicForms.Section11.SevenNorm
