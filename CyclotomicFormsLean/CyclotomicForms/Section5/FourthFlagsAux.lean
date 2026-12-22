import CyclotomicForms.Section9.FifthPlace
import CyclotomicForms.Section5.Constants

/-!
# Four rotations at finite places for the fourth-power cover (§5)

When A is a unit, all eight linear factors v ± i^j u are units. The bound
on the derivatives of fourth roots allows B or C to have positive order,
provided that order is at least four.
-/

namespace CyclotomicForms.Section5

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Section3 Section9

noncomputable section

variable {ℓ : Nat.Primes} {u v I : PadicAlgCl ℓ.val} {a b c : ℝ}

private def fourthLoss (ℓ : Nat.Primes) : ℝ :=
  (if ℓ.val = 2 then 2 else 0) + (if ℓ.val = 5 then 1 else 0)

private theorem fourthLoss_nonneg (ℓ : Nat.Primes) : 0 ≤ fourthLoss ℓ := by
  unfold fourthLoss
  split_ifs <;> norm_num

private theorem four_exact (ℓ : Nat.Primes) :
    VExact ℓ.val ((4 : ℕ) : PadicAlgCl ℓ.val) (if ℓ.val = 2 then 2 else 0) := by
  have h := (two_val ℓ).pow 2
  rw [← Nat.cast_pow, show (2 : ℕ)^2 = 4 by rfl] at h
  split <;> rename_i he <;> simpa [he] using h

private theorem fourth_root_bound (hb : b = 0 ∨ 4 ≤ b) (hB : atOrder (u^4) b) :
    JBound u 0 (0 - fourthLoss ℓ) := by
  unfold atOrder at hB
  rcases hb with rfl | hb
  · have h : JExact (u^4) 0 (0 - cost ℓ) := by simpa using hB
    apply (h.of_pow (four_exact ℓ)).bound.mono (by norm_num)
    unfold cost fourthLoss
    split_ifs <;> norm_num
  · rw [ite_eq_right (by linarith only [hb] : b ≠ 0)] at hB
    apply (hB.of_pow (four_exact ℓ)).bound.mono
    · push_cast; linarith only [hb]
    · unfold fourthLoss
      push_cast
      split_ifs <;> linarith only [hb]

private theorem product_units {r s : PadicAlgCl ℓ.val}
    (hr : VBound ℓ.val r 0) (hs : VBound ℓ.val s 0) (he : VExact ℓ.val (r*s) 0) :
    VExact ℓ.val r 0 ∧ VExact ℓ.val s 0 := by
  simp only [VBound, VExact, norm_mul, neg_zero, Real.rpow_zero] at *
  have h1 := mul_le_mul_of_nonneg_left hs (norm_nonneg r)
  have h2 := mul_le_mul_of_nonneg_right hr (norm_nonneg s)
  rw [he, mul_one] at h1
  rw [he, one_mul] at h2
  exact ⟨hr.antisymm h1, hs.antisymm h2⟩

private theorem fourth_unit_sides {D : ℝ} (hu : JBound u 0 D) (hv : JBound v 0 D)
    (hA : VExact ℓ.val (v^4-u^4) 0) :
    JExact (v+u) 0 D ∧ JExact (v-u) 0 D := by
  have huv := (hv.add hu).val
  have hvu := (hv.sub hu).val
  have hp : VBound ℓ.val ((v+u)*(v-u)) 0 := by simpa using huv.mul hvu
  have hq : VBound ℓ.val (v^2+u^2) 0 := by simpa using (hv.val.pow 2).add (hu.val.pow 2)
  rw [show v^4-u^4 = (v+u)*(v-u)*(v^2+u^2) by ring] at hA
  obtain ⟨ha, hb⟩ := product_units huv hvu (product_units hp hq hA).1
  exact ⟨(hv.add hu).exact ha, (hv.sub hu).exact hb⟩

private theorem fourth_rotation (hI : I^2 = -1)
    (hb : b = 0 ∨ 4 ≤ b) (hc : c = 0 ∨ 4 ≤ c)
    (hA : atOrder (v^4-u^4) 0) (hB : atOrder (u^4) b) (hC : atOrder (v^4) c)
    (i : Fin 4) :
    Shape.hex.Local ℓ 4 ((I * (v + I^i.val*u))/(v - I^i.val*u))
      (-((if ℓ.val = 2 then 2 else 0) + (if ℓ.val = 3 then 1/2 else 0) +
         (if ℓ.val = 5 then 1 else 0))) ∧
    Shape.hex.padMin (I * (v + I^i.val*u)) (v - I^i.val*u) = 0 := by
  have hI4 : I^4 = 1 := by rw [show 4 = 2*2 by rfl, pow_mul, hI]; norm_num
  have hI0 : atOrder (I^4) 0 := by
    rw [hI4, atOrder, ite_eq_left rfl]
    exact JExact.one.mono (by unfold cost; split <;> norm_num)
  have hIe : JExact I 0 (0-fourthLoss ℓ) :=
    (fourth_root_bound (Or.inl rfl) hI0).exact (by simpa using hI0.val.of_pow (by decide))
  have hi : JExact (I^i.val) 0 (0-fourthLoss ℓ) := by
    simpa only [mul_zero] using hIe.pow_loss i.val
  have hu : JBound (I^i.val*u) 0 (0-fourthLoss ℓ) := by
    simpa only [zero_add] using hi.bound.mul_loss (fourth_root_bound hb hB)
  have ht : (I^i.val*u)^4 = u^4 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hI4, one_pow, one_mul]
  obtain ⟨ha, hd⟩ := fourth_unit_sides hu (fourth_root_bound hc hC) (by rw [ht]; exact hA.val)
  have hn : JExact (I * (v + I^i.val*u)) 0 (0-fourthLoss ℓ) := by
    simpa only [zero_add] using hIe.mul_loss ha
  constructor
  · have hr := hn.div_loss hd
    rw [sub_zero] at hr
    apply Shape.Local.inactive hr (fourthLoss_nonneg ℓ)
    unfold fourthLoss Shape.vd Shape.wild Shape.n
    split_ifs <;> norm_num
  · have h₁ := hn.val
    have h₂ := hd.val
    simp only [VExact, neg_zero, Real.rpow_zero] at h₁ h₂
    simp [Shape.padMin, padVal, h₁, h₂]

theorem fourth_inactive (hI : I^2 = -1)
    (hb : b = 0 ∨ 4 ≤ b) (hc : c = 0 ∨ 4 ≤ c)
    (hA : atOrder (v^4-u^4) 0) (hB : atOrder (u^4) b) (hC : atOrder (v^4) c) :
    ∃ d : Fin 4 → ℝ, (∀ i : Fin 4,
      Shape.hex.Local ℓ 4 ((I * (v + I^i.val * u))/(v - I^i.val * u)) (d i) ∧
      Shape.hex.padMin (I * (v + I^i.val * u)) (v - I^i.val * u) = 0) ∧
      4 * gain rhoHex 4 4 2 * 0 - 4 * ((if ℓ.val = 2 then 2 else 0) +
        (if ℓ.val = 3 then 1/2 else 0) + (if ℓ.val = 5 then 1 else 0)) ≤ ∑ i, d i := by
  refine ⟨_, fourth_rotation hI hb hc hA hB hC, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, mul_zero, zero_sub, mul_neg, le_refl]

/-- Taking a fourth root of a unit costs nothing away from 2. -/
theorem fourth_tame_root (h2 : ℓ.val ≠ 2) (hu : JExact (u^4) 0 0) : JExact u 0 0 := by
  have hh : JExact (u^4) 0 (0-0) := by simpa using hu
  simpa [h2] using hh.of_pow (four_exact ℓ)

/-- A fourth root of unity is an unramified unit away from 2. -/
theorem fourth_tame_i (h2 : ℓ.val ≠ 2) (hI : I^2 = -1) : JExact I 0 0 := by
  apply fourth_tame_root h2
  rw [show 4 = 2*2 by rfl, pow_mul, hI, neg_sq, one_pow]
  exact JExact.one

theorem fourth_content_zero (hu : VExact ℓ.val u a) (hv : VExact ℓ.val v b)
    (h : min a b = 0) : Shape.hex.padMin u v = 0 := by
  have hp : 1 < (ℓ.val : ℝ) := by exact_mod_cast ℓ.property.one_lt
  have hu' : padVal u = a := by
    rw [padVal, hu, Real.log_rpow (by linarith only [hp])]
    field_simp [(Real.log_pos hp).ne']
  have hv' : padVal v = b := by
    rw [padVal, hv, Real.log_rpow (by linarith only [hp])]
    field_simp [(Real.log_pos hp).ne']
  rw [Shape.padMin, hu', hv', h, mul_zero]

end
end CyclotomicForms.Section5
