import CyclotomicForms.Section3.Content
import CyclotomicForms.Section3.Rates

/-!
# Section 3. Explicit local scores for the rational covers

This file applies the imported cyclic local constructors to jet data.
For the odd cover both choices of sign are used, and either can be short.
-/

namespace CyclotomicForms.Section3

open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cyclic
open Real

noncomputable section

variable {ℓ : Nat.Primes} {r : PadicAlgCl ℓ.val} {T c d m g : ℝ}

theorem hex_score_short (hT : 0 ≤ T) (c d : ℝ) :
    Shape.score T (Shape.hex.weightLog true) c d = flagScore T shortRho 0 c d := by
  have he : exp (-(log (4 / 3) / 4) / 2) = shortRho := by
    unfold shortRho
    rw [rpow_def_of_pos (by norm_num), log_div (by norm_num) (by norm_num),
      log_div (by norm_num) (by norm_num)]
    congr 1
    ring
  unfold Shape.score flagScore
  rw [show Shape.hex.weightLog true = log (4 / 3) / 4 from rfl, he,
    mul_assoc T d (2 * c - d), sqrt_mul hT]
  ring

theorem hex_score_long (hT : 0 ≤ T) (c d : ℝ) :
    Shape.score T (Shape.hex.weightLog false) c d = flagScore T longRho 0 c d := by
  have he : exp (-(log 12 / 4) / 2) = longRho := by
    unfold longRho
    rw [rpow_def_of_pos (by norm_num), log_div (by norm_num) (by norm_num), log_one]
    congr 1
    ring
  unfold Shape.score flagScore
  rw [show Shape.hex.weightLog false = log 12 / 4 from rfl, he,
    mul_assoc T d (2 * c - d), sqrt_mul hT]
  ring

/-- The two local scores needed for the signed odd cover. -/
def PairGain (ℓ : Nat.Primes) (r : PadicAlgCl ℓ.val) (g : ℝ) : Prop :=
  ∃ u v : ℝ, Shape.hex.Local ℓ 4 r u ∧ Shape.hex.Local ℓ 4 (-r) v ∧ 2 * g ≤ u + v

theorem PairGain.neg (h : PairGain ℓ r g) : PairGain ℓ (-r) g := by
  obtain ⟨u, v, hu, hv, he⟩ := h
  exact ⟨v, u, hv, by rwa [neg_neg], by rwa [add_comm]⟩

private theorem short_pair (h3 : ℓ.val ≠ 3) {Q : ℕ} (hq : 2 ≤ Q) (hm : (Q : ℝ) ≤ m)
    (hj : JBound (r - 1) m (m - 1)) (hg : g ≤ m * oddFlagRate Q) :
    PairGain ℓ r g := by
  have hm0 : 0 < m := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < Q)) hm
  let d := m * (1 - 1 / (Q : ℝ))
  have hc : ContactFits m m d := odd_contact hq hm
  have hdep (b : Bool) : Shape.hex.depth ℓ.val b m = m := by
    cases b <;> simp [Shape.depth, Shape.vf, Shape.vd, Shape.wild, Shape.n, h3]
  have hflag (b : Bool) : Shape.hex.vf ℓ.val b = 0 := by
    cases b <;> simp [Shape.vf, Shape.vd, Shape.wild, Shape.n, h3]
  have hmin : Shape.hex.vd ℓ.val < m - Shape.hex.wild ℓ.val := by
    simpa [Shape.vd, Shape.wild, Shape.n, h3] using hm0
  refine ⟨flagScore 4 shortRho 0 m d, flagScore 4 longRho 0 m d, ?_, ?_, ?_⟩
  · apply Shape.Local.active true m d (m := m)
    · exact hj
    · exact hmin
    · rw [hdep]
    · rw [hdep]; exact hc.2.2.2
    · exact hc.1
    · exact hc.2.1
    · rw [hflag, hex_score_short (by norm_num), mul_zero, zero_add]
  · apply Shape.Local.active false m d (m := m)
    · rw [show (-r) - Shape.ε false = -(r - 1) by simp [Shape.ε, sub_eq_add_neg, add_comm]]
      exact hj.neg
    · exact hmin
    · rw [hdep]
    · rw [hdep]; exact hc.2.2.2
    · exact hc.1
    · exact hc.2.1
    · rw [hflag, hex_score_long (by norm_num), mul_zero, zero_add]
  · have he : (flagScore 4 shortRho 0 m d + flagScore 4 longRho 0 m d) / 2 =
        m * oddFlagRate Q := odd_flag_average Q hm0.le
    linarith only [he, hg]

theorem pair_active (h2 : ℓ.val ≠ 2) (h3 : ℓ.val ≠ 3) {Q : ℕ}
    (hq : 2 ≤ Q) (hm : (Q : ℝ) ≤ m)
    (hj : JExact (r ^ 2 - 1) m (m - 1)) (hg : g ≤ m * oddFlagRate Q) :
    PairGain ℓ r g := by
  have ht : VExact ℓ.val (2 : PadicAlgCl ℓ.val) 0 := by simpa [h2] using VExact.two (p := ℓ.val)
  have hm0 : 0 < m := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < Q)) hm
  have h := hj.peel_sq_one ht hm0 (by linarith)
  simp only [sub_zero] at h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · exact short_pair h3 hq hm h.bound hg
  · have hv : JBound (-r - 1) m (m - 1) := by
      rw [show -r - 1 = -(r + 1) by ring]
      exact h.bound.neg
    simpa using (short_pair h3 hq hm hv hg).neg

theorem pair_inactive {D : ℝ} (h : JExact r m (m - D)) (hD : 0 ≤ D)
    (hd : D ≤ |m| / 3 + (if ℓ.val = 2 then 1 else 0))
    (hg : g ≤ -(if ℓ.val = 2 then 1 else 0) - (if ℓ.val = 3 then 1 / 2 else 0)) :
    PairGain ℓ r g := by
  have hv : g ≤ min (-Shape.hex.vd ℓ.val)
      (Shape.hex.vd ℓ.val - Shape.hex.wild ℓ.val - D + |m| / Shape.hex.n) := by
    by_cases h2 : ℓ.val = 2 <;> by_cases h3 : ℓ.val = 3 <;>
      simp only [Shape.vd, Shape.wild, Shape.n, Nat.cast_ofNat, h2, h3, ↓reduceIte] at hd hg ⊢ <;>
      apply le_min <;> norm_num at hd hg ⊢ <;> linarith only [hd, hg]
  exact ⟨g, g, .inactive h hD hv, .inactive h.neg hD hv, by linarith⟩

theorem square_active {p : ℕ} (hp : 23 ≤ p) (hm : (p : ℝ) ≤ m)
    (hj : JBound (r - 1) (m / 2) (m / 2 - 1))
    (hg : g ≤ squareRate p * m - (if ℓ.val = 3 then 1 / 2 else 0)) :
    Shape.hex.Local ℓ (squareT p) r g := by
  have hm' : 23 ≤ m := (show (23 : ℝ) ≤ p by exact_mod_cast hp).trans hm
  have ht : 0 ≤ squareT p := by unfold squareT; split <;> norm_num
  by_cases h3 : ℓ.val = 3
  · have hc := square_contact_three hp hm
    have hd : Shape.hex.depth ℓ.val true (m / 2) = m / 2 - 3 / 2 := by
      norm_num [Shape.depth, Shape.vf, Shape.vd, Shape.wild, Shape.n, h3]
      ring
    apply Shape.Local.active true (m / 2 - 2) ((m / 2 - 2) * (1 - 2 / (p : ℝ))) (m := m / 2)
    · exact hj
    · norm_num [Shape.vd, Shape.wild, Shape.n, h3]; linarith
    · rw [hd]; exact hc.2.2.1
    · rw [hd]; exact hc.2.2.2
    · exact hc.1
    · exact hc.2.1
    · rw [ite_eq_left h3] at hg
      rw [hex_score_short ht]
      apply hg.trans
      apply (square_flag_bound_three hp hm).trans
      norm_num [Shape.vf, Shape.vd, Shape.wild, Shape.n, h3, flagScore]
  · have hc := square_contact hp hm
    have hd : Shape.hex.depth ℓ.val true (m / 2) = m / 2 := by
      simp [Shape.depth, Shape.vf, Shape.vd, Shape.wild, Shape.n, h3]
    apply Shape.Local.active true (m / 2) (m / 2 * (1 - 2 / (p : ℝ))) (m := m / 2)
    · exact hj
    · simp [Shape.vd, Shape.wild, Shape.n, h3]; linarith
    · rw [hd]
    · rw [hd]; exact hc.2.2.2
    · exact hc.1
    · exact hc.2.1
    · rw [ite_eq_right h3, sub_zero] at hg
      rw [hex_score_short ht]
      simpa [Shape.vf, Shape.vd, Shape.wild, Shape.n, h3] using hg.trans (square_flag_bound hp hm)

end
end CyclotomicForms.Section3
