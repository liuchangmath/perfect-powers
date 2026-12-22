import CyclotomicForms.Section12.EightPairs
import CyclotomicForms.Section10.FifthDone

/-! The entire classification is equivalent to five square cases and two
cube cases. No choice of height, class number or finite certificate is assumed. -/
namespace CyclotomicForms
variable {p n ε : ℕ} {x y z : ℤ}

def sevenPairs : Finset (ℕ × ℕ) :=
  {(7,2), (11,2), (13,2), (17,2), (19,2), (5,3), (7,3)}

theorem sevenPairs_card : sevenPairs.card = 7 := by decide

def SevenExclusions : Prop :=
  ∀ {p n ε : ℕ} {x y z : ℤ}, (p,n) ∈ sevenPairs →
    IsSolution p x y z ε n → IsTrivialSolution x y z ε n

theorem classification_iff_seven : ClassificationTheorem ↔ SevenExclusions := by
  rw [classification_iff_eight]
  have hset : otherEight = insert (5,5) sevenPairs := by decide
  constructor
  · intro h p n ε x y z hm hs
    exact h (by rw [hset]; exact Finset.mem_insert_of_mem hm) hs
  · intro h p n ε x y z hm hs
    rw [hset,Finset.mem_insert,Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩|hm
    · exact Section10.trivial_five_five hs
    · exact h hm hs

def fourteenTriples : Finset ((ℕ × ℕ) × ℕ) := sevenPairs ×ˢ ({0,1} : Finset ℕ)

theorem fourteenTriples_card : fourteenTriples.card = 14 := by decide

def FourteenExclusions : Prop :=
  ∀ {p n ε : ℕ} {x y z : ℤ}, ((p,n),ε) ∈ fourteenTriples →
    IsSolution p x y z ε n → IsTrivialSolution x y z ε n

theorem classification_iff_fourteen : ClassificationTheorem ↔ FourteenExclusions := by
  rw [classification_iff_seven]
  exact ⟨fun h _ _ _ _ _ _ hm hs => h (Finset.mem_product.mp hm).1 hs,
    fun h _ _ _ _ _ _ hm hs => h (Finset.mem_product.mpr ⟨hm,by simpa using hs.hε⟩) hs⟩

def nineRaw : Finset (ℕ × ℕ) := {(5,9), (7,4)} ∪ sevenPairs

theorem nineRaw_card : nineRaw.card = 9 := by decide

theorem classification_off_nine (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 1 < n) (hm : (p,n) ∉ nineRaw) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  by_cases h : (p,n) ∈ tenRaw
  · rw [show tenRaw = insert (5,5) nineRaw by decide,Finset.mem_insert,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | hc
    · exact ⟨fun hs ↦ .inr (.inl ⟨by decide, Section10.trivial_five_five hs⟩),
        fun hc ↦ hc.isSolution hp ho he hn⟩
    · exact (hm hc).elim
  exact classification_off_tenRaw hp ho he hn h

/-- Includes p = 3 with its full parameterization. -/
theorem classification_equal (hp : p.Prime) (ho : Odd p) (he : ε = 0 ∨ ε = 1) :
    IsSolution p x y z ε p ↔ Classified p x y z ε p := by
  apply classification_off_nine hp ho he hp.one_lt
  simp [nineRaw,sevenPairs]
  omega

theorem classification_from_five_except (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 5 ≤ n) (hne : (p,n) ≠ (5,9)) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  apply classification_off_nine hp ho he (by omega)
  simp [nineRaw,sevenPairs] at hne ⊢
  omega

theorem classification_prime_exponent_ge_five (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : n.Prime) (hl : 5 ≤ n) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  apply classification_from_five_except hp ho he hl
  rintro h
  have h9 : n = 9 := congrArg Prod.snd h
  exact (by decide : ¬Nat.Prime 9) (h9 ▸ hn)

theorem classification_multiple_of_five (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 1 < n) (hd : 5 ∣ n) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  apply classification_off_nine hp ho he hn
  simp [nineRaw,sevenPairs]
  omega

end CyclotomicForms
