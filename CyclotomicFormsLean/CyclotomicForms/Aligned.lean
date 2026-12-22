import CyclotomicForms.Section1.SquareConverse
import CyclotomicForms.Section12.Classification
import CyclotomicForms.Section3.Complete23
import CyclotomicForms.Section3.Complete
import CyclotomicForms.Section3.Eleven
import CyclotomicForms.Section5.FourthComplete
import CyclotomicForms.Section6.FiveDone
import CyclotomicForms.Section6.SevenDone
import CyclotomicForms.Section8.Seven
import CyclotomicForms.Section9.ElevenDone
import CyclotomicForms.Section9.Through13
import CyclotomicForms.Section10.FifthDone
import CyclotomicForms.Section11.SevenDone

/-! The branch proofs and assembly used by the aligned edition.
The five Ready instances are imported from Section12.Classification.
The classification in that module is not an input. -/
namespace CyclotomicForms.Aligned
open SquareDescent

variable {p n ε : ℕ} {x y z : ℤ}

/-- Section 4. Both twists are treated by the same descent at each index. -/
theorem small_square (hm : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19)
    (hs : IsSolution p x y z ε 2) : IsTrivialSolution x y z ε 2 := by
  refine trivial_of_ready ?_ hs
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact ready7 ε
  · exact ready11 ε
  · exact ready13 ε
  · exact ready17 ε
  · exact ready19 ε

/-- The complete affine point table, including the two ordinates in each row. -/
theorem proposition4_1 (hm : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19) (t Z : ℚ) :
    (Z^2 = Phi p t ↔ (t = -1 ∨ t = 0) ∧ (Z = 1 ∨ Z = -1)) ∧
    (Z^2 = (p:ℚ) * Phi p t ↔ t = 1 ∧ (Z = (p:ℚ) ∨ Z = -(p:ℚ))) := by
  have hp : p.Prime := by rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide
  have ho : Odd p := by rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide
  have h := (rational_iff_twisted hp).mp
    ((square_iff_rational hp ho (by omega)).mp (fun hs => small_square hm hs))
  have hneg : Phi p (-1) = 1 := by
    rw [Phi, geom_sum_eq (by norm_num : (-1:ℚ) ≠ 1), ho.neg_one_pow]
    norm_num
  have hzero : Phi p 0 = 1 := by
    rw [Phi, geom_sum_eq (by norm_num : (0:ℚ) ≠ 1), zero_pow hp.ne_zero]
    norm_num
  have hone : Phi p 1 = p := by simp [Phi]
  constructor
  · constructor
    · intro hz
      have ht : t = -1 ∨ t = 0 := by
        simpa using h 0 (.inl rfl) t Z (by simpa using hz)
      refine ⟨ht, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
      rcases ht with rfl|rfl <;> simp [hz,hneg,hzero]
    · rintro ⟨ht,hz⟩
      rcases ht with rfl|rfl <;> rcases hz with rfl|rfl <;> norm_num [hneg,hzero]
  · constructor
    · intro hz
      have ht : t = 1 := by simpa using h 1 (.inr rfl) t Z (by simpa using hz)
      exact ⟨ht,sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hz,ht,hone,pow_two])⟩
    · rintro ⟨rfl,rfl|rfl⟩ <;> simp [hone,pow_two]

/-- Section 5. These are direct height bounds before the sieves. -/
theorem proposition5_1 : Fourth.SmallFieldBound ∧
    (∀ {x y z : ℤ} {ε q : ℕ}, 5 ≤ q → IsSolution 7 x y z ε q → |x| ≠ |y| →
      Real.log (max |x| |y| : ℤ) < 12.64 ∧ max |x| |y| < 330000 ∧ q ≤ 23) := by
  refine ⟨Section5.fourth_height, ?_⟩
  intro x y z ε q hq hs hn
  obtain ⟨he,hx⟩ := Section8.seven_rational_box hq hs hn
  exact ⟨Section8.seven_rational_height hq hs hn,hx,he⟩

/-- Section 6. Use the two cubic descents directly. -/
theorem cubic (hp : p = 5 ∨ p = 7) (hs : IsSolution p x y z ε 3) :
    IsTrivialSolution x y z ε 3 := by
  rcases hp with rfl|rfl
  · exact Section6.trivial_five_cube hs
  · exact Section6.trivial_seven_cube hs

theorem proposition6_1 {p ε : ℕ} {x y z : ℤ}
    (hp : p = 5 ∨ p = 7) (he : ε = 0 ∨ ε = 1)
    (hg : Int.gcd x y = 1) (hd : x*y*(x+y) ≠ 0)
    (h : ((x:ℚ)^p + (y:ℚ)^p) / (x+y) = (p:ℚ)^ε * (z:ℚ)^3) :
    ε = 0 ∧ ((x = 1 ∧ y = 1) ∨ (x = -1 ∧ y = -1)) ∧ z = 1 := by
  have ho : Odd p := by rcases hp with rfl|rfl <;> decide
  have hxy := right_ne_zero_of_mul hd
  have h' := (div_eq_iff (by exact_mod_cast hxy : (x:ℚ)+y ≠ 0)).mp h
  have hz : x^p+y^p=(p:ℤ)^ε*z^3*(x+y) := by exact_mod_cast h'
  have hf : F p x y = (p:ℤ)^ε*z^3 := by
    apply mul_left_cancel₀ hxy
    rw [add_mul_F ho,hz,mul_comm]
  have hs : IsSolution p x y z ε 3 :=
    ⟨by rcases hp with rfl|rfl <;> decide,ho,hg,hd,he,by decide,hf⟩
  obtain ⟨h0,h1,h2⟩ := cubic hp hs
  exact ⟨h0,h1,(by decide : Odd 3).pow_inj.mp (by rw [h2,one_pow])⟩

/-- Sections 9, 10, 11. Split only at the prime exponents occurring there. -/
theorem quintic_odd (hq : n.Prime) (hn : 5 ≤ n) (hs : IsSolution 5 x y z ε n) :
    IsTrivialSolution x y z ε n := by
  by_cases hl : 23 ≤ n
  · exact Section9.trivial_prime_ge23 hs hq hl
  have hh : n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13 ∨ n = 17 ∨ n = 19 := by
    interval_cases n <;> first | omega | exact absurd hq (by decide)
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Section10.trivial_five_five hs
  · exact Section11.trivial_five_seven hs
  · exact Section9.trivial_five_eleven hs
  · apply hs.trivial_of_abs_eq
    by_contra hd
    obtain ⟨_,hz,hu⟩ := Section9.quintic_box hs hd (by decide)
    exact Section9.clear13.exclude hs hd hz (by norm_num [Section9.zCap] at hu ⊢; exact hu)
  · apply hs.trivial_of_abs_eq
    by_contra hd
    obtain ⟨_,hz,hu⟩ := Section9.quintic_box hs hd (by decide)
    obtain ⟨X,Y,hs',_,_,_,hy,_⟩ := hs.normalization hd
    exact Section9.troublesome17 hs' hy
      (Section9.short_list17 hs hd hz (by simpa [Section9.zCap] using hu))
  · apply hs.trivial_of_abs_eq
    by_contra hd
    obtain ⟨_,hz,hu⟩ := Section9.quintic_box hs hd (by decide)
    obtain ⟨X,Y,hs',_,_,_,hy,_⟩ := hs.normalization hd
    exact Section9.troublesome19 hs' hy
      (Section9.short_list19 hs hd hz (by simpa [Section9.zCap] using hu))

/-- Section 3. The separate real-field descent is needed at 23. -/
theorem large_square (hp : 23 ≤ p) (hs : IsSolution p x y z ε 2) :
    IsTrivialSolution x y z ε 2 := by
  by_cases h : 29 ≤ p
  · exact Section3.trivial_square_ge29 hs h
  have hp' := hs.hp
  have : p = 23 := by
    interval_cases p <;> first | rfl | exact absurd hp' (by decide)
  subst p
  exact Section3.trivial_square23 hs

/-- The field name ivorra is historical. Its value is a direct descent. -/
theorem branches : PrimeCases where
  ivorra := fun hp hs => small_square (by omega) hs
  nineteen := fun hs => small_square (by omega) hs
  largeSquares := fun hp hs => large_square hp hs
  cubic := fun hp hs => cubic hp hs
  oddFive := fun hq hn hs => quintic_odd hq hn hs
  oddSeven := fun hq hn hs => Section8.seven_odd_prime hs hq hn
  largeOdd := by
    intro p q x y z ε hp hq ho hs
    have := hq.two_le
    have := Nat.odd_iff.mp ho
    exact Section3.trivial_ge11_three hs hp (by omega)

/-- Section 12. The only possible non-diagonal support above index three. -/
theorem support (hp : 5 ≤ p) (hs : IsSolution p x y z ε n) (hd : |x| ≠ |y|) :
    p = 5 ∧ n = 2 ∧ ε = 0 :=
  branches.support noTwistedSquare_five Section5.no_fourth hp hs hd

/-- Theorem 1.1 in the original variables, with both additional family assertions. -/
theorem classification : ClassificationTheorem := by
  refine ⟨?_,quinticFamily_total,positivePairs_infinite⟩
  intro p x y z ε n hp ho he hn
  refine ⟨?_,fun hc => hc.isSolution hp ho he hn⟩
  intro hs
  by_cases h3 : p = 3
  · subst p
    exact .inl ⟨rfl,(three_iff he hn).mp hs⟩
  have h5 : 5 ≤ p := by
    have := hp.two_le
    have := Nat.odd_iff.mp ho
    omega
  by_cases hd : |x| = |y|
  · exact .inr (.inl ⟨h5,hs.trivial_of_abs_eq hd⟩)
  obtain ⟨rfl,rfl,rfl⟩ := support h5 hs hd
  exact .inr (.inr ⟨rfl,rfl,rfl,exceptional_iff.mpr ⟨hs,hd⟩⟩)

end CyclotomicForms.Aligned
