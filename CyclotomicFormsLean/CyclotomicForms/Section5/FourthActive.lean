import CyclotomicForms.Section9.FifthPlace
import CyclotomicForms.Section5.Constants
import CyclotomicForms.Section5.FourthFlagsAux
import CyclotomicForms.Section5.FourthGain

/-!
# §5. The four rotations at positive order of A

Group the rotations into two opposite pairs. One pair gives two inactive
ratios of opposite orders. In the other pair the ratios multiply to −1,
so the two measured contacts have opposite signs.
-/
namespace CyclotomicForms.Section5

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Section3 Section9
open Real

noncomputable section

variable {ℓ : Nat.Primes} {u v I r s : PadicAlgCl ℓ.val} {a m b : ℝ}

private def good (I v u : PadicAlgCl ℓ.val) (d : ℝ) : Prop :=
  Shape.hex.Local ℓ 4 (I * (v + u) / (v - u)) d ∧
  Shape.hex.padMin (I * (v + u)) (v - u) = 0

private def flag (a : ℝ) (short : Bool) : ℝ :=
  Shape.score 4 (Shape.hex.weightLog short) a (3 * a / 4)

private theorem measured (short : Bool) (h3 : ℓ.val ≠ 3) (ha : 4 ≤ a)
    (he : JExact (r - Shape.ε short) a (a - 1)) :
    Shape.hex.Local ℓ 4 r (flag a short) := by
  have hd : Shape.hex.depth ℓ.val short a = a := by
    cases short <;> simp [Shape.depth, Shape.vf, Shape.vd, Shape.wild, Shape.n, h3]
  have hv : Shape.hex.vf ℓ.val short = 0 := by
    cases short <;> simp [Shape.vf, Shape.vd, Shape.wild, Shape.n, h3]
  apply Shape.Local.active short a (3 * a / 4) (m := a)
  · exact he.bound
  · simp [Shape.vd, Shape.wild, Shape.n, h3]; linarith
  · rw [hd]
  · rw [hd]; linarith
  · linarith
  · linarith
  · rw [hv, mul_zero, zero_add]
    exact le_rfl

private theorem active_pair (h2 : ℓ.val ≠ 2) (h3 : ℓ.val ≠ 3) (ha : 4 ≤ a)
    (hr : JExact r 0 (0 - 1)) (he : JExact (r ^ 2 - 1) a (a - 1)) (hrs : r * s = -1) :
    ∃ d e : ℝ, Shape.hex.Local ℓ 4 r d ∧ Shape.hex.Local ℓ 4 s e ∧
      d + e = flag a true + flag a false := by
  have hv : VExact ℓ.val (2 : PadicAlgCl ℓ.val) 0 := by
    simpa [h2] using VExact.two (p := ℓ.val)
  have peel := he.peel_sq_one hv (by linarith) (by linarith)
  simp only [sub_zero] at peel
  rcases peel with ⟨h, _⟩ | ⟨h, _⟩
  · refine ⟨_, _, measured true h3 ha h, measured false h3 ha ?_, rfl⟩
    have hsub : s - Shape.ε false = (r - 1) / r := by
      rw [eq_div_iff hr.val.ne]
      simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
      linear_combination hrs
    rw [hsub]
    simpa only [sub_zero] using h.div_loss hr
  · refine ⟨_, _, measured false h3 ha ?_, measured true h3 ha ?_, add_comm _ _⟩
    · simpa [Shape.ε] using h
    · have hsub : s - Shape.ε true = -(r + 1) / r := by
        rw [eq_div_iff hr.val.ne]
        simp only [Shape.ε, ↓reduceIte]
        linear_combination hrs
      rw [hsub]
      simpa only [sub_zero] using h.neg.div_loss hr

private theorem inactive_one (hI : JExact I 0 (0 - 1)) (h3 : ℓ.val ≠ 3)
    (hp : JExact (v + u) a (a - 1)) (hm : JExact (v - u) b (b - 1))
    (hmin : min a b = 0) (hd : 4 ≤ |a - b|) : good I v u 0 := by
  have hn := hI.mul_loss hp
  rw [zero_add] at hn
  refine ⟨?_, fourth_content_zero hn.val hm.val hmin⟩
  apply Shape.Local.inactive (hn.div_loss hm) (by norm_num)
  simp [Shape.vd, Shape.wild, Shape.n, h3]
  linarith

private theorem inactive_pair (hI : JExact I 0 (0 - 1))
    (h2 : ℓ.val ≠ 2) (h3 : ℓ.val ≠ 3) (ha : 4 ≤ a)
    (hu : JExact u 0 (0 - 1)) (he : JExact (v^2 - u^2) a (a - 1)) :
    good I v u 0 ∧ good I v (-u) 0 := by
  have hv : VExact ℓ.val (2 : PadicAlgCl ℓ.val) 0 := by
    simpa [h2] using VExact.two (p := ℓ.val)
  have peel := he.peel_sq hu hv (by linarith) (by linarith)
  simp only [sub_zero] at peel
  have hp : 0 ≤ a := by linarith
  have h₁ : 4 ≤ |a - 0| := by rwa [sub_zero, abs_of_nonneg hp]
  have h₂ : 4 ≤ |0 - a| := by rwa [abs_sub_comm]
  rcases peel with ⟨hm, hplus⟩ | ⟨hplus, hm⟩
  · exact ⟨inactive_one hI h3 hplus hm (min_eq_left hp) h₂,
      inactive_one hI h3 (by rw [← sub_eq_add_neg]; exact hm)
        (by rw [sub_neg_eq_add]; exact hplus) (min_eq_right hp) h₁⟩
  · exact ⟨inactive_one hI h3 hplus hm (min_eq_right hp) h₁,
      inactive_one hI h3 (by rw [← sub_eq_add_neg]; exact hm)
        (by rw [sub_neg_eq_add]; exact hplus) (min_eq_left hp) h₂⟩

private theorem cross_units (hu : JExact u 0 (0 - 1)) (hv : JExact v 0 (0 - 1))
    (he : VExact ℓ.val (v ^ 2 - u ^ 2) 0) :
    JExact (v + u) 0 (0 - 1) ∧ JExact (v - u) 0 (0 - 1) := by
  have hp := (hv.bound.add hu.bound).val
  have hm := (hv.bound.sub hu.bound).val
  rw [sq_sub_sq] at he
  simp only [VBound, VExact, norm_mul, neg_zero, rpow_zero] at he hp hm
  have hp' := mul_le_mul_of_nonneg_left hm (norm_nonneg (v + u))
  have hm' := mul_le_mul_of_nonneg_right hp (norm_nonneg (v - u))
  rw [he, mul_one] at hp'
  rw [he, one_mul] at hm'
  exact ⟨(hv.bound.add hu.bound).exact (by simpa [VExact] using hp.antisymm hp'),
    (hv.bound.sub hu.bound).exact (by simpa [VExact] using hm.antisymm hm')⟩

/-- If the sum of squares is the high-order factor, the two opposite
ratios r and s satisfy r s = -1. Their respective contact orders are a. -/
private theorem active_rotations (hI : I ^ 2 = -1) (hi : JExact I 0 (0 - 1))
    (h2 : ℓ.val ≠ 2) (h3 : ℓ.val ≠ 3) (ha : 4 ≤ a)
    (hu : JExact u 0 (0 - 1)) (hv : JExact v 0 (0 - 1))
    (he : VExact ℓ.val (v ^ 2 - u ^ 2) 0) (hs : JExact (v ^ 2 + u ^ 2) a (a - 1)) :
    ∃ d e : ℝ, good I v u d ∧ good I v (-u) e ∧ d + e = flag a true + flag a false := by
  let r := I * (v + u) / (v - u)
  let s := I * (v - u) / (v + u)
  obtain ⟨hp, hm⟩ := cross_units hu hv he
  have hi' := hi.mul_loss hp
  have hj' := hi.mul_loss hm
  rw [zero_add] at hi' hj'
  have hr : JExact r 0 (0 - 1) := by
    simpa only [r, sub_zero] using hi'.div_loss hm
  have hrs : r * s = -1 := by
    dsimp [r, s]
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hm.val.ne hp.val.ne)]
    linear_combination (v + u) * (v - u) * hI
  have heq : r ^ 2 - 1 = -2 * (v ^ 2 + u ^ 2) / (v - u) ^ 2 := by
    dsimp [r]
    rw [div_pow, mul_pow, hI, div_sub_one (pow_ne_zero 2 hm.val.ne)]
    ring
  have htwo : VExact ℓ.val (2 : PadicAlgCl ℓ.val) 0 := by
    simpa [h2] using VExact.two (p := ℓ.val)
  have hj : JExact (r ^ 2 - 1) a (a - 1) := by
    rw [heq]
    simpa only [zero_add, mul_zero, sub_zero] using
      ((JExact.two_of htwo).neg.mul_loss hs).div_loss (hm.pow_loss 2)
  obtain ⟨d, e, hd, hg, hde⟩ := active_pair h2 h3 ha hr hj hrs
  refine ⟨d, e, ⟨hd, fourth_content_zero hi'.val hm.val (min_self _)⟩, ?_, hde⟩
  unfold good
  rw [← sub_eq_add_neg, sub_neg_eq_add]
  exact ⟨hg, fourth_content_zero hj'.val hp.val (min_self _)⟩

/-- Interleave the two opposite pairs in the cyclic order 1, I, -1, -I. -/
private theorem merge_rotations (hI : I ^ 2 = -1) {d₀ d₁ d₂ d₃ : ℝ}
    (h₀ : good I v u d₀) (h₁ : good I v (I * u) d₁)
    (h₂ : good I v (-u) d₂) (h₃ : good I v (-(I * u)) d₃) :
    ∃ d : Fin 4 → ℝ, (∀ i : Fin 4, good I v (I ^ i.val * u) (d i)) ∧
      ∑ i, d i = d₀ + d₁ + d₂ + d₃ := by
  refine ⟨![d₀, d₁, d₂, d₃], ?_, by rw [Fin.sum_univ_four]; rfl⟩
  have hI3 : I ^ 3 = -I := by rw [pow_succ, hI, neg_one_mul]
  intro i
  fin_cases i
  · simpa using h₀
  · simpa using h₁
  · simpa [hI] using h₂
  · simpa [hI3] using h₃

/-- Two of the four rotations are measured, the other two are inactive.
No loss at five is needed in this calculation once the stated jets hold. -/
theorem fourth_active {ℓ : Nat.Primes} {u v I : PadicAlgCl ℓ.val} {a : ℝ}
    (hI : I ^ 2 = -1) (ha : 4 ≤ a) (h2 : ℓ.val ≠ 2) (h3 : ℓ.val ≠ 3) (_h5 : ℓ.val ≠ 5)
    (hA : JExact (v ^ 4 - u ^ 4) a (a - 1))
    (hB : JExact (u ^ 4) 0 0) (hC : JExact (v ^ 4) 0 0) :
    ∃ d : Fin 4 → ℝ, (∀ i : Fin 4,
      Shape.hex.Local ℓ 4 ((I * (v + I^i.val * u))/(v - I^i.val * u)) (d i) ∧
      Shape.hex.padMin (I * (v + I^i.val * u)) (v - I^i.val * u) = 0) ∧
      4 * gain rhoHex 4 4 2 * a ≤ ∑ i, d i := by
  have ht : VExact ℓ.val (2 : PadicAlgCl ℓ.val) 0 := by
    simpa [h2] using VExact.two (p := ℓ.val)
  have hi : JExact I 0 (0 - 1) := (fourth_tame_i h2 hI).mono (by norm_num)
  have hu : JExact u 0 (0 - 1) := (fourth_tame_root h2 hB).mono (by norm_num)
  have hv : JExact v 0 (0 - 1) := (fourth_tame_root h2 hC).mono (by norm_num)
  have hu' : JExact (I * u) 0 (0 - 1) := by simpa only [zero_add] using hi.mul_loss hu
  have hu2 : JExact (u ^ 2) 0 (0 - 1) := by simpa only [mul_zero] using hu.pow_loss 2
  have he : JExact ((v ^ 2) ^ 2 - (u ^ 2) ^ 2) a (a - 1) := by
    rw [← pow_mul, ← pow_mul]
    exact hA
  have peel := he.peel_sq hu2 ht (by linarith) (by linarith)
  simp only [sub_zero] at peel
  have hminus : v ^ 2 - (I * u) ^ 2 = v ^ 2 + u ^ 2 := by rw [mul_pow, hI]; ring
  have hplus : v ^ 2 + (I * u) ^ 2 = v ^ 2 - u ^ 2 := by rw [mul_pow, hI]; ring
  have hg : 4 * gain rhoHex 4 4 2 * a ≤ flag a true + flag a false := fourth_gain ha
  rcases peel with ⟨hm, hp⟩ | ⟨hp, hm⟩
  · obtain ⟨h₀, h₂⟩ := inactive_pair hi h2 h3 ha hu hm
    obtain ⟨d₁, d₃, h₁, h₃, hsum⟩ := active_rotations hI hi h2 h3 ha hu' hv
      (by rw [hminus]; exact hp.val) (by rw [hplus]; exact hm)
    obtain ⟨d, hd, hs⟩ := merge_rotations hI h₀ h₁ h₂ h₃
    exact ⟨d, hd, by linarith only [hg, hsum, hs]⟩
  · obtain ⟨h₁, h₃⟩ := inactive_pair hi h2 h3 ha hu' (by rw [hminus]; exact hp)
    obtain ⟨d₀, d₂, h₀, h₂, hsum⟩ := active_rotations hI hi h2 h3 ha hu hv hm.val hp
    obtain ⟨d, hd, hs⟩ := merge_rotations hI h₀ h₁ h₂ h₃
    exact ⟨d, hd, by linarith only [hg, hsum, hs]⟩

end
end CyclotomicForms.Section5
