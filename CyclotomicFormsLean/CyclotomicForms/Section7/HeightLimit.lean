import CyclotomicForms.Section7.Canonical
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField

/-!
# Construction of the quadratic height from explicit duplication bounds

The supremum of the normalized lower bounds agrees with the limit of the
normalized naive heights. Boundedness and scaling by four suffice for the proof.
-/
namespace CyclotomicForms.Fourth
open WeierstrassCurve.Affine

noncomputable def naive (Q : E0.Point) := logRatHeight (coords Q).1

lemma naive_eq (Q : E0.Point) : naive Q = Q.naiveHeight := by
  rw [Point.naiveHeight_eq_logHeight₁, Rat.logHeight₁_eq_log_max]
  cases Q with
  | zero => norm_num [naive, coords, logRatHeight, ratHeight, Point.xRep]
  | some => rfl

private lemma bounded_defect :
    ∃ C : ℝ, ∀ P Q : E0.Point,
      |naive (P+Q) + naive (P-Q) - 2*(naive P + naive Q)| ≤ C := by
  let _ : WeierstrassCurve.IsElliptic E0 := ⟨isUnit_iff_ne_zero.mpr E0_Δ_ne_zero⟩
  simpa only [naive_eq] using approx_parallelogram_law E0

private lemma exact_law (H : E0.Point → ℝ) (h₂ : ∀ Q, H ((2 : ℕ) • Q) = 4 * H Q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (lo : ∀ P, naive P - a ≤ H P) (hi : ∀ P, H P ≤ naive P + b) :
    ∀ P Q, H (P+Q) + H (P-Q) = 2*(H P + H Q) := by
  obtain ⟨C,hC⟩ := bounded_defect
  let d (P Q : E0.Point) := H (P+Q) + H (P-Q) - 2*(H P + H Q)
  have bd (P Q) : |d P Q| ≤ C + 4*(a+b) := by
    obtain ⟨h₁,h₃⟩ := abs_le.mp (hC P Q)
    dsimp [d]
    apply abs_le.mpr
    constructor <;> linarith [lo (P+Q), lo (P-Q), hi (P+Q), hi (P-Q), lo P, hi P, lo Q, hi Q]
  let f : E0.Point × E0.Point → ℝ := fun t ↦ |d t.1 t.2|
  have bdd : BddAbove (Set.range f) := ⟨_, by rintro _ ⟨t, rfl⟩; exact bd t.1 t.2⟩
  have he (t : E0.Point × E0.Point) : f t ≤ (⨆ t, f t) / 4 := by
    have h := le_ciSup bdd ((2:ℕ) • t.1, (2:ℕ) • t.2)
    have hd (P Q : E0.Point) : d ((2:ℕ) • P) ((2:ℕ) • Q) = 4 * d P Q := by
      unfold d
      rw [← nsmul_add, ← nsmul_sub, h₂, h₂, h₂, h₂]
      ring
    change |d ((2:ℕ) • t.1) ((2:ℕ) • t.2)| ≤ _ at h
    rw [hd, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)] at h
    change |d t.1 t.2| ≤ _
    linarith
  intro P Q
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  change f (P,Q) ≤ 0
  linarith [ciSup_le he, le_ciSup bdd (P,Q)]

lemma HeightComparison.parallelogram {H : E0.Point → ℝ} (h : HeightComparison H) (P Q) :
    H (P+Q) + H (P-Q) = 2 * (H P + H Q) := by
  apply exact_law H _ (a := Real.log 1600 / 3) (b := Real.log 44 / 3) _ _ h.lower h.upper P Q
  · intro R
    rw [h.quadratic]
    norm_num
  · exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  · exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)

private lemma quadratic_of_law {H : E0.Point → ℝ}
    (law : ∀ P Q, H (P+Q) + H (P-Q) = 2*(H P + H Q)) :
    (∀ n : ℕ, ∀ Q, H (n • Q) = (n : ℝ)^2 * H Q) ∧ ∀ Q, H (-Q) = H Q := by
  have h0 := law 0 0
  simp only [add_zero, sub_zero] at h0
  have hz : H 0 = 0 := by linarith
  constructor
  · intro n Q
    induction n using Nat.twoStepInduction with
    | zero => simp [hz]
    | one => simp
    | more n h₁ h₂ =>
      have h := law ((n+1) • Q) Q
      rw [← succ_nsmul, show (n+1) • Q - Q = n • Q by rw [succ_nsmul, add_sub_cancel_right],
        h₁, h₂] at h
      push_cast at h ⊢
      linarith
  · intro Q
    have h := law 0 Q
    rw [zero_add, zero_sub, hz] at h
    linarith

/-- Explicit estimates on the naive height suffice, without assuming a
canonical height or any finite generation property. -/
theorem height_from_duplication
    (bounds : ∀ Q, 4 * naive Q - Real.log 1600 ≤ naive ((2:ℕ) • Q) ∧
      naive ((2:ℕ) • Q) ≤ 4 * naive Q + Real.log 44) :
    ∃ H : E0.Point → ℝ, HeightComparison H := by
  let a := Real.log 1600 / 3
  let b := Real.log 44 / 3
  have ha : 0 ≤ a := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hb : 0 ≤ b := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  let f (Q : E0.Point) (n : ℕ) := (naive ((2^n : ℕ) • Q) - a) / 4^n
  have h0 (Q) : f Q 0 = naive Q - a := by simp [f]
  have hs (Q) (n : ℕ) : f Q (n+1) = f ((2:ℕ) • Q) n / 4 := by
    simp only [f, pow_succ, mul_smul, div_div]
  have hu (Q n) : f Q n ≤ naive Q + b := by
    induction n generalizing Q with
    | zero => rw [h0]; linarith
    | succ n ih =>
      rw [hs]
      specialize ih ((2:ℕ) • Q)
      dsimp [b] at ih ⊢
      linarith [(bounds Q).2]
  have bdd (Q) : BddAbove (Set.range (f Q)) :=
    ⟨naive Q + b, by rintro _ ⟨n,rfl⟩; exact hu Q n⟩
  let H (Q : E0.Point) := ⨆ n, f Q n
  have lo (Q) : naive Q - a ≤ H Q := by rw [← h0]; exact le_ciSup (bdd Q) 0
  have hi (Q) : H Q ≤ naive Q + b := ciSup_le (hu Q)
  have h₂ (Q) : H ((2:ℕ) • Q) = 4 * H Q := by
    apply le_antisymm
    · apply ciSup_le
      intro n
      have h : f Q (n+1) ≤ H Q := le_ciSup (bdd Q) _
      rw [hs] at h
      linarith
    · have h : H Q ≤ H ((2:ℕ) • Q) / 4 := by
        apply ciSup_le
        rintro (_|n)
        · rw [h0]
          have hl := lo ((2:ℕ) • Q)
          dsimp [a] at hl ⊢
          linarith [(bounds Q).1]
        · rw [hs]
          exact div_le_div_of_nonneg_right (le_ciSup (bdd _) n) (by norm_num)
      linarith
  obtain ⟨hq,hn⟩ := quadratic_of_law (exact_law H h₂ ha hb lo hi)
  exact ⟨H,hq,hn,lo,hi⟩

end CyclotomicForms.Fourth
