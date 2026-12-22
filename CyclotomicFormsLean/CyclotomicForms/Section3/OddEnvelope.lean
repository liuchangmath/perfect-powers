import CyclotomicForms.Section2.Comparison
import CyclotomicForms.Section3.Archimedean

/-!
# Section 3.1. The rational odd-cover envelope

For a² = -X^p and b² = y^p we take the two signs of a, and close their
ratios under inversion. A square of either ratio is rational. Consequently
each conjugate is equal to that ratio up to sign.
-/

namespace CyclotomicForms.Section3

open OAI.NumberTheory.Beal.Cyclic
open Real
open scoped Classical

noncomputable section

def signedRoot (a : Qbar) (i : Bool) : Qbar := if i then a else -a

def oddRatios (r : Qbar) : Finset Qbar := {r, -r, r⁻¹, -r⁻¹}

/-- The only covering condition left here is the finite-place inequality
for a choice of square roots with zero content cap. -/
def OddLocal (p q ε : ℕ) (X y z : ℤ) : Prop :=
  ∃ a b : Qbar, a^2 = -(X : Qbar)^p ∧ b^2 = (y : Qbar)^p ∧
    Section2.AtFinite .hex 4 (Section2.primes (oddGain p q ε z)) 0
      (signedRoot a) (fun _ => b)

theorem odd_roots (p : ℕ) (X y : ℤ) :
    ∃ a b : Qbar, a^2 = -(X : Qbar)^p ∧ b^2 = (y : Qbar)^p := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(X : Qbar)^p) (by decide : 0 < 2)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq ((y : Qbar)^p) (by decide : 0 < 2)
  exact ⟨a, b, ha, hb⟩

theorem OddLocal.of_forall {p q ε : ℕ} {X y z : ℤ}
    (h : ∀ a b : Qbar, a^2 = -(X : Qbar)^p → b^2 = (y : Qbar)^p →
      Section2.AtFinite .hex 4 (Section2.primes (oddGain p q ε z)) 0
        (signedRoot a) (fun _ => b)) : OddLocal p q ε X y z := by
  obtain ⟨a, b, ha, hb⟩ := odd_roots p X y
  exact ⟨a, b, ha, hb, h a b ha hb⟩

theorem hex_root : ∃ w : Qbar, Shape.hex.Root w := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : Qbar) (by decide : 0 < 2)
  refine ⟨(a - 1) / 2, ?_⟩
  norm_num [Shape.Root, Shape.e]
  linear_combination ha / 4

theorem odd_ratios_card (r : Qbar) : (oddRatios r).card ≤ 4 := by
  unfold oddRatios
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

theorem odd_ratios_inv {r t : Qbar} (ht : t ∈ oddRatios r) : t⁻¹ ∈ oddRatios r := by
  simp only [oddRatios, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> simp [oddRatios, inv_neg]

theorem odd_ratios_stable {p : ℕ} {X y : ℤ} {a b : Qbar}
    (ha : a^2 = -(X : Qbar)^p) (hb : b^2 = (y : Qbar)^p) (w : Qbar) :
    inverseStable w (oddRatios (a / b)) := by
  intro t ht σ
  have he : (σ (a / b)) ^ 2 = (a / b) ^ 2 := by
    rw [← map_pow, div_pow, ha, hb, map_div₀, map_neg, map_pow, map_pow, map_intCast, map_intCast]
  have hr := sq_eq_sq_iff_eq_or_eq_neg.mp he
  have hh : σ t ∈ oddRatios (a / b) := by
    simp only [oddRatios, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> rcases hr with h | h <;>
      simp only [map_inv₀, map_neg, h, inv_neg, neg_neg] <;> simp [oddRatios]
  exact ⟨fun _ => hh, fun _ => odd_ratios_inv hh⟩

theorem odd_ratio_mem (a b : Qbar) (i : Bool) :
    signedRoot a i / b ∈ oddRatios (a / b) := by
  cases i <;> simp [signedRoot, oddRatios, neg_div]

private theorem odd_good_neg {r : Qbar} (h : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1) :
    -r ≠ 0 ∧ -r ≠ 1 ∧ -r ≠ -1 := by
  exact ⟨neg_ne_zero.mpr h.1, fun he => h.2.2 (neg_eq_iff_eq_neg.mp he),
    fun he => h.2.1 (neg_inj.mp he)⟩

private theorem odd_good_inv {r : Qbar} (h : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1) :
    r⁻¹ ≠ 0 ∧ r⁻¹ ≠ 1 ∧ r⁻¹ ≠ -1 := by
  refine ⟨inv_ne_zero h.1, fun he => h.2.1 ?_, fun he => h.2.2 ?_⟩
  · simpa using congrArg Inv.inv he
  · simpa using congrArg Inv.inv he

theorem odd_ratios_good {p q ε : ℕ} {X y z : ℤ} {a b : Qbar}
    (hs : IsSolution p X y z ε q)
    (ha : a^2 = -(X : Qbar)^p) (hb : b^2 = (y : Qbar)^p) :
    ∀ t ∈ oddRatios (a / b), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
  have ha0 : a ≠ 0 := by
    have hx : (X : Qbar) ≠ 0 := by exact_mod_cast hs.x_ne_zero
    exact fun he => (neg_ne_zero.mpr (pow_ne_zero p hx)) (ha.symm.trans (by simp [he]))
  have hb0 : b ≠ 0 := by
    have hy : (y : Qbar) ≠ 0 := by exact_mod_cast hs.y_ne_zero
    exact fun he => (pow_ne_zero p hy) (hb.symm.trans (by simp [he]))
  have hd : (X : Qbar)^p + (y : Qbar)^p ≠ 0 := by
    have h : X^p + y^p ≠ 0 := by
      rw [← add_mul_F hs.hodd, hs.heq]
      exact mul_ne_zero hs.add_ne_zero
        (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hs.hp.ne_zero)) (pow_ne_zero _ hs.z_ne_zero))
    exact_mod_cast h
  have hn : a^2 ≠ b^2 := by rw [ha, hb]; exact fun h => hd (by rw [← h]; ring)
  have hr : a / b ≠ 0 ∧ a / b ≠ 1 ∧ a / b ≠ -1 := by
    refine ⟨div_ne_zero ha0 hb0, fun h => hn ?_, fun h => hn ?_⟩
    · rw [(div_eq_one_iff_eq hb0).mp h]
    · rw [(div_eq_iff hb0).mp h, neg_one_mul, neg_sq]
  intro t ht
  simp only [oddRatios, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact hr
  · exact odd_good_neg hr
  · exact odd_good_inv hr
  · exact odd_good_neg (odd_good_inv hr)

theorem odd_cover_archimedean {p : ℕ} {X y : ℤ} {a b : Qbar}
    (hy : |y| < X) (ha : a^2 = -(X : Qbar)^p) (hb : b^2 = (y : Qbar)^p)
    (i : Bool) (σ : Qbar →+* ℂ) :
    log (‖σ (signedRoot a i)‖ ^ ((2 : ℝ) / Shape.hex.n) +
      ‖σ b‖ ^ ((2 : ℝ) / Shape.hex.n)) ≤ max 9 (p * log X / 3 + log 2) := by
  have hx : (0 : ℝ) < X := by exact_mod_cast (abs_nonneg y).trans_lt hy
  have ht : |(y : ℝ)| < X := by exact_mod_cast hy
  have ha' : ‖σ a‖^2 = (X : ℝ)^p := by
    rw [← norm_pow, ← map_pow, ha, map_neg, map_pow, map_intCast, norm_neg, norm_pow,
      Complex.norm_intCast, abs_of_nonneg hx.le]
  have hb' : ‖σ b‖^2 ≤ (X : ℝ)^p := by
    rw [← norm_pow, ← map_pow, hb, map_pow, map_intCast, norm_pow, Complex.norm_intCast]
    exact pow_le_pow_left₀ (abs_nonneg _) ht.le _
  have hs : ‖σ (signedRoot a i)‖ = ‖σ a‖ := by
    cases i <;> simp [signedRoot]
  rw [hs, show (Shape.hex.n : ℝ) = 3 by norm_num [Shape.n]]
  exact (odd_archimedean hx (norm_nonneg _) (norm_nonneg _) ha' hb').trans (le_max_right ..)

theorem odd_envelope {p q ε : ℕ} {X y z : ℤ}
    (hs : IsSolution p X y z ε q) (hy : |y| < X) (hl : OddLocal p q ε X y z) :
    Section2.Envelope .hex 4 (max 9 (p * log X / 3 + log 2))
      (Section2.primes (oddGain p q ε z)) 4 := by
  obtain ⟨a, b, ha, hb, hf⟩ := hl
  obtain ⟨w, hw⟩ := hex_root
  refine ⟨w, oddRatios (a / b), Bool, inferInstance, inferInstance, signedRoot a, fun _ => b, 0,
    hw, odd_ratios_card _, odd_ratios_stable ha hb w, odd_ratios_good hs ha hb,
    odd_ratio_mem a b, ?_, ?_, odd_cover_archimedean hy ha hb, hf⟩
  · simp [Function.HasFiniteSupport]
  · simp [primeSum]

end
end CyclotomicForms.Section3
