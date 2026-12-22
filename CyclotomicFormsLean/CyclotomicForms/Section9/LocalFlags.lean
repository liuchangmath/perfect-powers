import CyclotomicForms.Section3.SquareJets
import CyclotomicForms.Section9.Global

/-!
# Section 9. Local estimates for the two flags

This file starts from the three valuation and derivative estimates in
the number field. Either the quotient has nonzero order, or both its
numerator and denominator are units. In the latter case the formulas
for r - 1 and r + 1 absorb the cost of extracting square roots at 2.
-/

namespace CyclotomicForms.Section9

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Section3
open Real

noncomputable section

variable {ℓ : Nat.Primes} {u v r : PadicAlgCl ℓ.val} {q : ℕ} {a b c D : ℝ}

private theorem padVal_eq {x : PadicAlgCl ℓ.val} (hx : VExact ℓ.val x a) :
    padVal x = a := by
  have hl : (1 : ℝ) < ℓ.val := by exact_mod_cast ℓ.property.one_lt
  unfold padVal
  rw [show ‖x‖ = (ℓ.val : ℝ) ^ (-a) from hx, log_rpow (by linarith only [hl])]
  field_simp [(log_pos hl).ne']


private theorem content_zero {x y : PadicAlgCl ℓ.val}
    (hx : VExact ℓ.val x a) (hy : VExact ℓ.val y b) (h : min a b = 0) :
    Shape.hex.padMin x y = 0 := by
  rw [Shape.padMin, padVal_eq hx, padVal_eq hy, h, mul_zero]

private theorem unit_sides (hu : JBound u 0 D) (hv : JBound v 0 D)
    (hA : VExact ℓ.val (v^2 - u^2) 0) :
    JExact (v + u) 0 D ∧ JExact (v - u) 0 D := by
  have hsum := (hv.add hu).val
  have hdiff := (hv.sub hu).val
  rw [sq_sub_sq] at hA
  simp only [VExact, VBound, norm_mul, neg_zero, rpow_zero] at hA hsum hdiff
  have h1 := mul_le_mul_of_nonneg_left hdiff (norm_nonneg (v + u))
  have h2 := mul_le_mul_of_nonneg_right hsum (norm_nonneg (v - u))
  rw [hA, mul_one] at h1
  rw [hA, one_mul] at h2
  exact ⟨(hv.add hu).exact (by simpa [VExact] using hsum.antisymm h1),
    (hv.sub hu).exact (by simpa [VExact] using hdiff.antisymm h2)⟩

private theorem active_contact (q : ℕ) (h3 : ℓ.val ≠ 3) (short : Bool) (hm : 5 ≤ b)
    (hj : JBound (r - Shape.ε short) (b / 2) (b / 2 - 1)) :
    Shape.hex.Local ℓ (row q).T r (activeScore q (if short then shortRho else longRho) b) := by
  have ht : 0 ≤ (row q).T := le_trans (by norm_num) (row_certified q).t_gt.le
  have hd : Shape.hex.depth ℓ.val short (b / 2) = b / 2 := by
    cases short <;> simp [Shape.depth, Shape.vf, Shape.vd, Shape.wild, Shape.n, h3]
  have hv : Shape.hex.vf ℓ.val short = 0 := by
    cases short <;> simp [Shape.vf, Shape.vd, Shape.wild, Shape.n, h3]
  apply Shape.Local.active short (b / 2) (b / 2 - 1) (m := b / 2)
  · exact hj
  · simp [Shape.vd, Shape.wild, Shape.n, h3]; linarith
  · rw [hd]
  · rw [hd]
  · linarith only [hm]
  · linarith
  · rw [activeScore, ite_eq_right (by linarith only [hm] : b ≠ 0), hv, mul_zero, zero_add]
    cases short
    · rw [hex_score_long ht]; exact le_rfl
    · rw [hex_score_short ht]; exact le_rfl

private theorem unit_case (q : ℕ) (hA : VExact ℓ.val (v^2 - u^2) 0)
    (hB : JExact (u^2) 0 (-(if ℓ.val = 5 then 3/4 else 0)))
    (hC : JExact (v^2) 0 (-(if ℓ.val = 5 then 3/4 else 0))) :
    Shape.hex.Local ℓ (row q).T ((v + u) / (v - u))
      (0 - (if ℓ.val = 3 then 1/2 else 0) - (if ℓ.val = 5 then 3/4 else 0)) ∧
    Shape.hex.padMin (v + u) (v - u) = 0 := by
  let loss : ℝ := if ℓ.val = 5 then 3/4 else 0
  have hl : 0 ≤ loss := by unfold loss; split <;> norm_num
  have hu : JExact u 0 (0 - loss - twoOrder ℓ) := by
    have he : JExact (u^2) 0 (0 - loss) := by rw [zero_sub]; exact hB
    simpa only [zero_div] using root_jet he
  have hv : JExact v 0 (0 - loss - twoOrder ℓ) := by
    have he : JExact (v^2) 0 (0 - loss) := by rw [zero_sub]; exact hC
    simpa only [zero_div] using root_jet he
  obtain ⟨ha, hb⟩ := unit_sides hu.bound hv.bound hA
  refine ⟨?_, content_zero ha.val hb.val (min_self _)⟩
  have hj := twice_div_jet hl hu.bound hb
  have he : (v + u) / (v - u) - 1 = 2 * u / (v - u) := by
    rw [div_sub_one hb.val.ne, show v + u - (v - u) = 2 * u by ring]
  rw [← he] at hj
  have hh := hj.add (JExact.one.bound.mono le_rfl (sub_nonpos.mpr hl))
  rw [sub_add_cancel] at hh
  have hr := hh.exact (show VExact ℓ.val ((v + u) / (v - u)) 0 by
    simpa only [sub_zero] using ha.val.div hb.val)
  apply Shape.Local.inactive hr hl
  unfold loss
  by_cases h3 : ℓ.val = 3 <;> by_cases h5 : ℓ.val = 5 <;>
    norm_num [Shape.vd, Shape.wild, Shape.n, h3, h5]

private theorem at_A (q : ℕ) (h2 : ℓ.val ≠ 2) (h3 : ℓ.val ≠ 3) (hm : 5 ≤ a)
    (hA : JExact (v^2 - u^2) a (a - 1)) (hB : JExact (u^2) 0 0) :
    Shape.hex.Local ℓ (row q).T ((v + u) / (v - u)) 0 ∧
    Shape.hex.padMin (v + u) (v - u) = 0 := by
  have hu : JExact u 0 (0 - 1) := by
    have he : JExact (u^2) 0 (0 - 0) := by simpa using hB
    have h := root_jet he
    rw [zero_div, twoOrder, ite_eq_right h2, sub_zero, sub_zero] at h
    exact h.mono (by norm_num)
  have hv : VExact ℓ.val (2 : PadicAlgCl ℓ.val) 0 := by
    simpa [h2] using VExact.two (p := ℓ.val)
  have he := hA.peel_sq hu hv (by linarith only [hm]) (by linarith only [hm])
  simp only [sub_zero] at he
  rcases he with ⟨hb, ha⟩ | ⟨ha, hb⟩
  · refine ⟨?_, content_zero ha.val hb.val (min_eq_left (by linarith only [hm]))⟩
    apply Shape.Local.inactive (ha.div_loss hb) (by norm_num)
    simp [Shape.vd, Shape.wild, Shape.n, h3, abs_of_nonneg (by linarith only [hm] : 0 ≤ a)]
    linarith
  · refine ⟨?_, content_zero ha.val hb.val (min_eq_right (by linarith only [hm]))⟩
    apply Shape.Local.inactive (ha.div_loss hb) (by norm_num)
    simp [Shape.vd, Shape.wild, Shape.n, h3, abs_of_nonneg (by linarith only [hm] : 0 ≤ a)]
    linarith

private theorem root_weak (h : JExact (u^2) 0 0) :
    JBound u 0 (0 - 1 - twoOrder ℓ) := by
  have he := root_jet (show JExact (u^2) 0 (0 - 0) by simpa using h)
  rw [zero_div] at he
  exact he.bound.mono le_rfl (by linarith)

private theorem at_B (q : ℕ) (h3 : ℓ.val ≠ 3) (hm : 5 ≤ b)
    (hA : VExact ℓ.val (v^2 - u^2) 0)
    (hB : JExact (u^2) b (b - 1)) (hC : JExact (v^2) 0 0) :
    Shape.hex.Local ℓ (row q).T ((v + u) / (v - u)) (activeScore q shortRho b) ∧
    Shape.hex.padMin (v + u) (v - u) = 0 := by
  have hu := root_jet hB
  obtain ⟨ha, hb⟩ := unit_sides (hu.bound.mono (by linarith only [hm])
    (by linarith only [hm])) (root_weak hC) hA
  refine ⟨?_, content_zero ha.val hb.val (min_self _)⟩
  have he : (v + u) / (v - u) - Shape.ε true = 2 * u / (v - u) := by
    rw [show (Shape.ε true : PadicAlgCl ℓ.val) = 1 from rfl, div_sub_one hb.val.ne,
      show v + u - (v - u) = 2 * u by ring]
  apply active_contact q h3 true hm
  rw [he]
  exact twice_div_jet (by norm_num) hu.bound hb

private theorem at_C (q : ℕ) (h3 : ℓ.val ≠ 3) (hm : 5 ≤ c)
    (hA : VExact ℓ.val (v^2 - u^2) 0)
    (hB : JExact (u^2) 0 0) (hC : JExact (v^2) c (c - 1)) :
    Shape.hex.Local ℓ (row q).T ((v + u) / (v - u)) (activeScore q longRho c) ∧
    Shape.hex.padMin (v + u) (v - u) = 0 := by
  have hv := root_jet hC
  obtain ⟨ha, hb⟩ := unit_sides (root_weak hB)
    (hv.bound.mono (by linarith only [hm]) (by linarith only [hm])) hA
  refine ⟨?_, content_zero ha.val hb.val (min_self _)⟩
  have he : (v + u) / (v - u) - Shape.ε false = 2 * v / (v - u) := by
    rw [show (Shape.ε false : PadicAlgCl ℓ.val) = -1 from rfl, sub_neg_eq_add,
      div_add_one hb.val.ne, show v + u + (v - u) = 2 * v by ring]
  apply active_contact q h3 false hm
  rw [he]
  exact twice_div_jet (by norm_num) hv.bound hb

private theorem score_zero (q : ℕ) (ρ : ℝ) : activeScore q ρ 0 = 0 := by simp [activeScore]

/-- The two flags, their losses and the zero content at all rational primes.
The only inputs from the underlying number field are the three order
conditions and the associated derivative estimates. -/
theorem local_flags {ℓ : Nat.Primes} {u v : PadicAlgCl ℓ.val} {q : ℕ} {a b c : ℝ}
    (hq : 5 ≤ q) (ha : a = 0 ∨ (q : ℝ) ≤ a) (hb : b = 0 ∨ (q : ℝ) ≤ b)
    (hc : c = 0 ∨ (q : ℝ) ≤ c)
    (hone : (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0))
    (hwild : ℓ.val = 2 ∨ ℓ.val = 3 ∨ ℓ.val = 5 → a = 0 ∧ b = 0 ∧ c = 0)
    (hA : JExact (v^2-u^2) a (if a = 0 then -(if ℓ.val = 5 then 3/4 else 0) else a-1))
    (hB : JExact (u^2) b (if b = 0 then -(if ℓ.val = 5 then 3/4 else 0) else b-1))
    (hC : JExact (v^2) c (if c = 0 then -(if ℓ.val = 5 then 3/4 else 0) else c-1)) :
    Shape.hex.Local ℓ (row q).T ((v + u) / (v - u))
      (activeScore q shortRho b + activeScore q longRho c -
        (if ℓ.val = 3 then 1/2 else 0) - (if ℓ.val = 5 then 3/4 else 0)) ∧
    Shape.hex.padMin (v + u) (v - u) = 0 := by
  have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hq
  by_cases hall : a = 0 ∧ b = 0 ∧ c = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hall
    simp only [↓reduceIte, score_zero, add_zero] at hB hC ⊢
    exact unit_case q hA.val hB hC
  have h2 : ℓ.val ≠ 2 := fun he => hall (hwild (.inl he))
  have h3 : ℓ.val ≠ 3 := fun he => hall (hwild (.inr (.inl he)))
  have h5 : ℓ.val ≠ 5 := fun he => hall (hwild (.inr (.inr he)))
  simp only [h3, h5, ↓reduceIte, neg_zero, sub_zero] at hA hB hC ⊢
  rcases hone with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hn : c ≠ 0 := fun he => hall ⟨rfl, rfl, he⟩
    simp only [hn, ↓reduceIte, score_zero, zero_add] at hB hC ⊢
    exact at_C q h3 (hq'.trans (hc.resolve_left hn)) hA.val hB hC
  · have hn : b ≠ 0 := fun he => hall ⟨rfl, he, rfl⟩
    simp only [hn, ↓reduceIte, score_zero, add_zero] at hB hC ⊢
    exact at_B q h3 (hq'.trans (hb.resolve_left hn)) hA.val hB hC
  · have hn : a ≠ 0 := fun he => hall ⟨he, rfl, rfl⟩
    simp only [hn, ↓reduceIte, score_zero, add_zero] at hA hB ⊢
    exact at_A q h2 h3 (hq'.trans (ha.resolve_left hn)) hA hB

end
end CyclotomicForms.Section9
