import CyclotomicForms.Section8.SevenTable
import CyclotomicForms.Section3.RepeatBits

/-! Periodic extension of each certified local table, and the concurrent
test of the two signs of the first coordinate. -/
namespace CyclotomicForms.Section8.SevenMask
open Section3.Cube11 (repeat_mul)

private lemma red_neg {l : ℕ} (hl : 0 < l) (X : ℕ) :
    red l (-(X:ℤ)) = (l - X % l) % l := by
  have h₁ : (l : ℤ) ≡ 0 [ZMOD (l:ℤ)] := by simp [Int.ModEq]
  have h₂ : ((X % l : ℕ) : ℤ) ≡ X [ZMOD (l:ℤ)] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  have h : (((l - X % l : ℕ) : ℤ) % l) = -(X:ℤ) % l := by
    rw [Int.natCast_sub (Nat.mod_lt X hl).le]
    simpa only [Int.ModEq,zero_sub] using h₁.sub h₂
  unfold red
  rw [← h, ← Int.natCast_emod, Int.toNat_natCast]

theorem expanded {m : Mask} {x w : ℤ} {q c y : ℕ}
    (hc : m.check q c = true) (he : (x^7 + (y:ℤ)^7)*((x+y)*c)^(q-1) = w^q)
    (hy : y < 330000) :
    (m.expandNat (red m.l x)).testBit y = true := by
  have h₀ := hc
  simp only [Mask.check, Bool.and_eq_true, decide_eq_true_eq] at h₀
  have hl : 0 < m.l := by have := h₀.1.1; omega
  unfold Mask.expandNat Mask.multiplier
  apply repeat_mul hl (Nat.mod_lt _ (by positivity))
  · rw [Nat.mul_add, mul_one]
    have := Nat.div_add_mod 330000 m.l
    have := Nat.mod_lt 330000 hl
    omega
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Mask.allowed hc he]
  simp [Nat.mod_lt y hl]

theorem both_impossible {q X y c : ℕ} {x w : ℤ} {ms : List Mask} {u v : ℕ}
    (hc : ms.all (Mask.check q c) = true)
    (he : (x^7 + (y:ℤ)^7)*((x+y)*c)^(q-1) = w^q) (hy : 0 < y) (hb : y < 330000)
    (hv : (x = (X:ℤ) ∧ u.testBit y = true) ∨ (x = -(X:ℤ) ∧ v.testBit y = true))
    (ht : both X ms u v = true) : False := by
  induction ms generalizing u v with
  | nil =>
    simp only [both, Bool.and_eq_true, beq_iff_eq] at ht
    rcases hv with ⟨_,h⟩|⟨_,h⟩
    · have hz := congrArg (fun t : ℕ => t.testBit (y-1)) ht.1
      simp [Nat.testBit_shiftRight, show 1 + (y-1) = y by omega, h] at hz
    · have hz := congrArg (fun t : ℕ => t.testBit (y-1)) ht.2
      simp [Nat.testBit_shiftRight, show 1 + (y-1) = y by omega, h] at hz
  | cons m ms ih =>
    rw [List.all_cons, Bool.and_eq_true] at hc
    have ha := expanded hc.1 he hb
    rw [both] at ht
    refine ih hc.2 ?_ ht
    rcases hv with ⟨hx,h⟩|⟨hx,h⟩
    · rw [hx, red, ← Int.natCast_emod, Int.toNat_natCast] at ha
      exact .inl ⟨hx, by rw [Nat.testBit_and,h,ha]; rfl⟩
    · have hl : 0 < m.l := by
        have hm := hc.1
        simp only [Mask.check, Bool.and_eq_true, decide_eq_true_eq] at hm
        have := hm.1.1
        omega
      rw [hx, red_neg hl] at ha
      exact .inr ⟨hx, by rw [Nat.testBit_and,h,ha]; rfl⟩

theorem impossible {q c y X : ℕ} {x w : ℤ} {ms : List Mask} (hc : ms.all (Mask.check q c) = true)
    (he : (x^7 + (y:ℤ)^7)*((x+y)*c)^(q-1) = w^q) (hx : x = X ∨ x = -(X:ℤ))
    (hy : 0 < y) (hxy : y < X) (hu : X < 330000) (hrow : rowOK ms X = true) : False := by
  have hv : (2^X-1 : ℕ).testBit y = true := by simp [Nat.testBit_two_pow_sub_one,hxy]
  exact both_impossible hc he hy (hxy.trans hu) (hx.imp (fun h => ⟨h,hv⟩) (fun h => ⟨h,hv⟩)) hrow

end CyclotomicForms.Section8.SevenMask
