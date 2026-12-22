import CyclotomicForms.Section12.Boundary
import CyclotomicForms.Section3.Local23
import CyclotomicForms.Section9.Through13
import CyclotomicForms.Section9.ResidualBases
import CyclotomicForms.Section8.SevenMore9
import CyclotomicForms.Section8.SevenMore6

/-! An exact reduction of Theorem 1.1 to eleven pairs of indices.
The inputs below concern normalized solutions only. No theorem asserting
any of the remaining exclusions is postulated in the library. -/
namespace CyclotomicForms

open Section3 Section9
variable {x y z : ℤ} {p n ε : ℕ}

theorem five_from_twelve (h : IsSolution 5 x y z ε n) (hl : 12 ≤ n) :
    IsTrivialSolution x y z ε n := by
  by_cases h13 : 13 ≤ n
  · exact Section9.trivial_ge13 h h13
  exact Section5.trivial_four_dvd h (by omega)

theorem seven_from_five (h : IsSolution 7 x y z ε n) (hl : 5 ≤ n) :
    IsTrivialSolution x y z ε n := by
  by_cases ht : 10 ≤ n
  · exact Section8.seven_proved h (by omega)
  interval_cases n
  · exact Section8.trivial_seven_5 h
  · exact Section8.trivial_seven_6 h
  · exact Section8.trivial_seven_7 h
  · exact Section8.trivial_seven_8 h
  · exact Section8.trivial_seven_9 h

/-- Parameter ranges with unconditional classification. -/
def Covered (p n : ℕ) : Prop :=
  p = 3 ∨ (p = 5 ∧ (n = 2 ∨ 4 ∣ n ∨ 12 ≤ n)) ∨
  (p = 7 ∧ 5 ≤ n) ∨
  (11 ≤ p ∧ 3 ≤ n) ∨ 29 ≤ p

theorem classification_covered (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 1 < n) (hc : Covered p n) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  refine ⟨fun h => ?_,fun h => h.isSolution hp ho he hn⟩
  rcases hc with h3|⟨rfl,h2|h4|h12⟩|⟨rfl,h7⟩|h11|h29
  · exact classified_proved_ranges h (.inl h3)
  · exact classified_proved_ranges h (.inr (.inl ⟨rfl,h2⟩))
  · exact .inr (.inl ⟨by decide,Section5.trivial_four_dvd h h4⟩)
  · exact .inr (.inl ⟨by decide,five_from_twelve h h12⟩)
  · exact .inr (.inl ⟨by decide,seven_from_five h h7⟩)
  · exact classified_proved_ranges h (.inr (.inr (.inr (.inl h11))))
  · exact classified_proved_ranges h (.inr (.inr (.inl h29)))

theorem classification_from_twelve (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 12 ≤ n) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n := by
  apply classification_covered hp ho he (by omega)
  unfold Covered
  by_cases hl : 11 ≤ p
  · exact .inr (.inr (.inr (.inl ⟨hl,by omega⟩)))
  have hv := Nat.odd_iff.mp ho
  have h : p = 3 ∨ p = 5 ∨ p = 7 := by
    interval_cases p <;> first | exact absurd hp (by decide) | omega
  rcases h with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl ⟨rfl,.inr (.inr hn)⟩)
  · exact .inr (.inr (.inl ⟨rfl,by omega⟩))

/-- All variables retain the original domain through IsSolution.
Normalizing the inputs does not change the exponent or the twist. -/
structure OpenCases : Prop where
  squares : ∀ {p ε : ℕ} {X Y z : ℤ}, p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 →
    IsSolution p X Y z ε 2 → |Y| < X → (p = 23 →
      Real.log X < 19.36 ∧ X < 2^28 ∧
      ∃ ℓ ∈ split23, ¬ (ℓ : ℤ) ∣ X * Y * (X^2 - Y^2)) → False
  cubes : ∀ {p ε : ℕ} {X Y z : ℤ}, p = 5 ∨ p = 7 →
    IsSolution p X Y z ε 3 → |Y| < X → (p = 7 → Real.log X < 60) →
    (p = 5 → 100000 < |z|) → False
  five : ∀ {q ε : ℕ} {X Y z : ℤ}, q = 5 ∨ q = 7 ∨ q = 11 →
    IsSolution 5 X Y z ε q → |Y| < X → Real.log X < logCap q →
    100000 < |z| → |z| < twistCap q ε → False

private theorem normalized_max {X Y : ℤ} (hy : |Y| < X) : max |X| |Y| = X := by
  rw [abs_of_pos ((abs_nonneg Y).trans_lt hy),max_eq_left hy.le]

theorem OpenCases.toResidual (r : OpenCases) : ResidualCases where
  squares := by
    intro p ε x y z hp hs
    apply hs.trivial_of_abs_eq
    by_contra hn
    obtain ⟨X,Y,h,_,_,_,hy,_⟩ := hs.normalization hn
    apply r.squares hp h hy
    rintro rfl
    have hX := square_23_small h hy
    refine ⟨?_, hX, slope_failure_23 hy h.y_ne_zero hX⟩
    simpa only [normalized_max hy] using sharper_bound23 (square_23_bound h hy)
  cube7 := by
    intro x y z ε hs hh
    apply hs.trivial_of_abs_eq
    by_contra hn
    obtain ⟨X,Y,h,_,hx,_,hy,_⟩ := hs.normalization hn
    exact r.cubes (.inr rfl) h hy (fun _ => hx.symm ▸ hh)
      (fun he => (by decide : (7:ℕ) ≠ 5) he |>.elim)
  fourth5 := by
    intro x y z hs _
    exact Section5.trivial_four_dvd hs (by decide)
  oddFive := by
    intro q ε x y z hq ho hs _
    by_cases h12 : 12 ≤ q
    · exact five_from_twelve hs h12
    apply hs.trivial_of_abs_eq
    by_contra hn
    obtain ⟨X,Y,h,_,hx,_,hy,_⟩ := hs.normalization hn
    by_cases h3 : q = 3
    · subst q
      exact r.cubes (.inl rfl) h hy (fun e => (by decide : (5:ℕ) ≠ 7) e |>.elim)
        (fun _ => remaining_base_gt hs hn (.inl rfl))
    have he : q = 5 ∨ q = 7 ∨ q = 11 := by
      have hv := Nat.odd_iff.mp ho
      interval_cases q <;> first | exact absurd hq (by decide) | omega
    obtain ⟨hl,hu⟩ := remaining_base_interval hs hn he
    refine r.five he h hy ?_ hl hu
    rw [hx]
    exact quintic_height hs hn (by omega)

private theorem excluded_by_classification (h : ClassificationTheorem)
    (hs : IsSolution p x y z ε n) (hy : |y| < x) (hp : 5 ≤ p)
    (hne : p ≠ 5 ∨ n ≠ 2) : False := by
  rcases (h.1 p x y z ε n hs.hp hs.hodd hs.hε hs.hn).mp hs with
    ⟨h3,_⟩ | ⟨_,ht⟩ | ⟨h5,h2,_⟩
  · omega
  · exact (hy.trans_le (le_abs_self x)).ne ht.abs_eq.symm
  · omega

theorem classification_iff_open_cases : ClassificationTheorem ↔ OpenCases := by
  refine ⟨fun h => ?_, fun r => r.toResidual.classify⟩
  constructor
  · intro p ε X Y z hp hs hy _
    exact excluded_by_classification h hs hy (by omega) (by omega)
  · intro p ε X Y z hp hs hy _ _
    exact excluded_by_classification h hs hy (by omega) (by omega)
  · intro q ε X Y z hq hs hy _ _ _
    exact excluded_by_classification h hs hy (by decide) (by omega)

end CyclotomicForms
