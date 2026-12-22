import CyclotomicForms.Section3.SquareEnvelope
import CyclotomicForms.Section5.Bounds
import CyclotomicForms.Section9.Global

/-! Applications of the actual spectral theorem to each numerical interface. -/
namespace CyclotomicForms
open Real OAI.NumberTheory.Beal.Cyclic Section2
noncomputable section
namespace Section3

theorem odd_comparison_local {p q ε : ℕ} {X y z : ℤ} (hs : IsSolution p X y z ε q)
    (hy : |y| < X) (hl : OddLocal p q ε X y z) : OddGainBound p q ε X z := by
  have h := hex_sum (odd_envelope hs hy hl) (by norm_num)
    (fun _ h ↦ odd_support_prime hs.hp h) (fun h ↦ odd_gain_outside h)
  rw [show (3 : ℝ) * (↑(4 : ℕ) : ℝ) / 2 = 6 by norm_num] at h
  exact h

theorem square_comparison_local {p ε : ℕ} {x y z : ℤ} (hs : IsSolution p x y z ε 2)
    (hy : |y| < x) (hl : SquareLocal p x y) : SquareGainBound p x y := by
  have ht : 1 < squareT p := by unfold squareT; split <;> norm_num
  have h := hex_sum (square_envelope hs hy hl) ht
    (fun _ h ↦ square_support_prime h) (fun h ↦ square_gain_outside h)
  rw [show (3 : ℝ) * (↑(2 : ℕ) : ℝ) / 2 = 3 by norm_num] at h
  exact h

end Section3

namespace Section9

/-- The remaining inputs for the four conjugate triples in §9. -/
def QuinticCover (q : ℕ) (X z : ℤ) : Prop :=
  ∃ S M N G, GainData q z S M N G ∧
    Envelope .hex (row q).T (max 9 (log 2 + (log (31 / 10) + log X) / 3)) (primes G) 8

theorem QuinticCover.comparison {q : ℕ} {X z : ℤ} (h : QuinticCover q X z) (hq : 5 ≤ q) :
    Comparison q X z := by
  obtain ⟨S,M,N,G,hd,he⟩ := h
  apply comparison_of_sum hq hd
  have hb := hex_sum he (row_certified q).t_gt hd.prime hd.outside
  rw [show (3 : ℝ) * (↑(8 : ℕ) : ℝ) / 2 = 12 by norm_num] at hb
  exact hb

end Section9

namespace Section5

def Rotations (s : Shape) (rate L loss arch T : ℝ) (N : ℕ) : Prop :=
  ∃ g : Nat.Primes → ℝ, g.HasFiniteSupport ∧ rate * L - loss ≤ primeSum g ∧
    Envelope s T arch g N

theorem Rotations.compared {s : Shape} {rate L loss arch T : ℝ} {N : ℕ}
    (h : Rotations s rate L loss arch T N) (hT : 1 < T) :
    Compared rate L loss arch s.delta T s.n N := by
  obtain ⟨g,hg,hs,he⟩ := h
  obtain ⟨r,hr,hrN,hu⟩ := he.bound hT hg
  refine ⟨r,hr,hrN,hs.trans (hu.trans_eq ?_)⟩
  unfold frame budget
  congr 2
  ring

structure SmallCovers : Prop where
  fourth : ∀ {x y z : ℤ}, IsSolution 5 x y z 0 4 → |x| ≠ |y| →
    Rotations .hex (gain rhoHex 4 4 2) (log |(z : ℝ)|) lossFive
      (log (max |(x : ℝ)| |(y : ℝ)|) / 6 + 9) 4 32
  fifth : ∀ {x y z : ℤ} {ε : ℕ}, IsSolution 7 x y z ε 5 → |x| ≠ |y| →
    Rotations .square (gain rhoSquare (5 / 2) 5 1) (5 * log |(z : ℝ)| / 6) lossSeven
      (max 9 (log (max |(x : ℝ)| |(y : ℝ)|) / 2 + log 4)) (5 / 2) 24
  large : ∀ {x y z : ℤ} {ε q : ℕ}, q.Prime → 7 ≤ q → IsSolution 7 x y z ε q → |x| ≠ |y| →
    Rotations .hex (gain rhoHex (13 / 4) q 1) (q * log |(z : ℝ)| / 6) (lossSeven + log 3 / 2)
      (max 9 (log (max |(x : ℝ)| |(y : ℝ)|) / 3 + (log 2 + log 4 / 3))) (13 / 4) 24

theorem SmallCovers.five (c : SmallCovers) : ComparisonFive := by
  intro x y z hs hn
  have hd : Shape.hex.delta = log (√3) := by norm_num [Shape.delta, Shape.e]
  rw [← hd]
  exact (c.fourth hs hn).compared (by norm_num)

theorem SmallCovers.seven (c : SmallCovers) : ComparisonSeven := by
  constructor
  · intro x y z ε hs hn
    have hd : Shape.square.delta = log 2 := by norm_num [Shape.delta, Shape.e]
    rw [← hd]
    exact (c.fifth hs hn).compared (by norm_num)
  · intro x y z ε q hq hl hs hn
    have hd : Shape.hex.delta = log (√3) := by norm_num [Shape.delta, Shape.e]
    rw [← hd]
    exact (c.large hq hl hs hn).compared (by norm_num)

end Section5
end
end CyclotomicForms
