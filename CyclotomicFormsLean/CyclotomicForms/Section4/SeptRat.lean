import CyclotomicForms.Section4.SeptRatDefs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Integral coordinates and denominators on the twisted seventh-form curve

The monic cubic has reduced denominator equal to the cube of that of x.
Its being a square forces the denominator of x to be a square as well.
-/
namespace CyclotomicForms.Sept

private theorem coordinates {x y : ℚ} (h : y^2 = E x) :
    ∃ B : ℤ, (x.den : ℤ) = B^2 ∧
      y.num^2 = x.num*(x.num + 49*B^2)^2 + 16807*B^6 := by
  let A := x.num
  let D : ℤ := x.den
  let N := A * (A + 49*D)^2 + 16807*D^3
  have hp : 0 < D := by unfold D; exact_mod_cast x.den_pos
  have hc : IsCoprime A D := x.isCoprime_num_den
  have hg : IsCoprime N (D^3) :=
    (hc.mul_left (hc.add_mul_right_left 49).pow_left).pow_right.add_mul_right_left _
  have hg' : Nat.Coprime N.natAbs (D^3).natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact Int.isCoprime_iff_gcd_eq_one.mp hg
  have hr : y^2 = (N:ℚ) / ((D^3:ℤ):ℚ) := by
    have ha : (A : ℚ) = x * D := by simp [A,D]
    rw [h, E]
    unfold N
    push_cast
    rw [ha,eq_div_iff (by positivity)]
    ring
  have hN := congrArg Rat.num hr
  have hD := congrArg (fun q : ℚ => (q.den : ℤ)) hr
  rw [Rat.num_pow,Rat.num_div_eq_of_coprime (by positivity) hg'] at hN
  rw [Rat.den_pow, Nat.cast_pow,Rat.den_div_eq_of_coprime (by positivity) hg'] at hD
  have hs : IsSquare D := by
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨(y.den:ℚ)/D, ?_⟩
    have he : (y.den:ℚ)^2 = (D:ℚ)^3 := by exact_mod_cast hD
    rw [← sq,div_pow,he,eq_div_iff (by positivity)]
    ring
  obtain ⟨B,hB⟩ := hs
  rw [← sq] at hB
  refine ⟨B,hB,?_⟩
  unfold N at hN
  rw [hB,← pow_mul] at hN
  exact hN

variable {A B C : ℤ}

private theorem seven : Prime (7:ℤ) := Int.prime_ofNat_iff.mpr (by decide)

/-- If 7 divides A, successive removal of the square factors on both sides
forces 7 to divide B as well. -/
private theorem seven_free (hc : IsCoprime A B)
    (he : C^2 = A*(A+49*B^2)^2 + 16807*B^6) : ¬(7:ℤ) ∣ A := by
  intro h
  have hb : ¬(7:ℤ) ∣ B := fun hd => seven.not_isUnit (hc.isUnit_of_dvd' h hd)
  obtain ⟨a,rfl⟩ := h
  have hC : 7 ∣ C^2 := by
    rw [he]
    exact dvd_add ((dvd_mul_right _ _).mul_right _) ((by decide : (7:ℤ) ∣ 16807).mul_right _)
  obtain ⟨c,rfl⟩ := seven.dvd_of_dvd_pow hC
  have hc1 : c^2 = 7 * (a * (a + 7*B^2)^2 + 49*B^6) := by
    apply mul_left_cancel₀ (by decide : (49:ℤ) ≠ 0)
    linear_combination he
  obtain ⟨e,rfl⟩ := seven.dvd_of_dvd_pow (show 7 ∣ c^2 from ⟨_,hc1⟩)
  have he1 : 7*e^2 = a * (a + 7*B^2)^2 + 49*B^6 := by
    apply mul_left_cancel₀ (by decide : (7:ℤ) ≠ 0)
    linear_combination hc1
  have haa : 7 ∣ a^3 := by
    refine ⟨e^2 - 2*a^2*B^2 - 7*a*B^4 - 7*B^6, ?_⟩
    linear_combination -he1
  obtain ⟨t,rfl⟩ := seven.dvd_of_dvd_pow haa
  have he2 : e^2 = 7 * (7*t*(t+B^2)^2 + B^6) := by
    apply mul_left_cancel₀ (by decide : (7:ℤ) ≠ 0)
    linear_combination he1
  obtain ⟨f,rfl⟩ := seven.dvd_of_dvd_pow (show 7 ∣ e^2 from ⟨_,he2⟩)
  apply hb
  apply seven.dvd_of_dvd_pow (n := 6)
  refine ⟨f^2 - t*(t+B^2)^2, ?_⟩
  apply mul_left_cancel₀ (by decide : (7:ℤ) ≠ 0)
  linear_combination -he2

private theorem four (hc : IsCoprime A B)
    (he : C^2 = A*(A+49*B^2)^2 + 16807*B^6) :
    (A % 4 = 1 ∧ B^2 % 4 = 0) ∨ (A % 4 = 2 ∧ B^2 % 4 = 1) := by
  have test : ∀ a b c : ZMod 4,
      c^2 = a*(a+49*b^2)^2 + 16807*b^6 →
      (a.val % 2 = 1 ∨ b.val % 2 = 1) →
      (a.val = 1 ∧ (b^2).val = 0) ∨ (a.val = 2 ∧ (b^2).val = 1) := by decide +kernel
  have he' : (C : ZMod 4)^2 = (A : ZMod 4)*(A+49*(B:ZMod 4)^2)^2 + 16807*(B:ZMod 4)^6 := by
    norm_cast
    rw [he]
  have hA := ZMod.val_intCast (n := 4) A
  have hB := ZMod.val_intCast (n := 4) B
  have hBB := ZMod.val_intCast (n := 4) (B^2)
  push_cast at hA hB hBB
  have hh : ¬ (2 ∣ A ∧ 2 ∣ B) := by
    rintro ⟨ha,hb⟩
    exact (by decide : ¬IsUnit (2:ℤ)) (hc.isUnit_of_dvd' ha hb)
  have ht := test _ _ _ he' (by omega)
  omega

/-- Integral coordinates obtained solely from the elliptic curve equation. -/
theorem integral {x y : ℚ} (h : y^2 = E x) :
    ∃ A B C : ℤ, IsCoprime A B ∧ B ≠ 0 ∧ x = (A:ℚ)/B^2 ∧
    C^2 = A*(A+49*B^2)^2+16807*B^6 ∧ ¬(7:ℤ) ∣ A ∧
    ((A % 4 = 1 ∧ B^2 % 4 = 0) ∨ (A % 4 = 2 ∧ B^2 % 4 = 1)) := by
  obtain ⟨B,hB,he⟩ := coordinates h
  have hc := x.isCoprime_num_den
  rw [hB, IsCoprime.pow_right_iff (by decide : 0 < 2)] at hc
  have hb : B ≠ 0 := by
    rintro rfl
    norm_num at hB
  have hx : x = (x.num:ℚ) / B^2 := by
    rw [← Int.cast_pow,← hB,Int.cast_natCast,Rat.num_div_den]
  exact ⟨x.num,B,y.num,hc,hb,hx,he,seven_free hc he,four hc he⟩

private theorem C_ne (he : C^2 = A*(A+49*B^2)^2+16807*B^6) (ha : ¬(7:ℤ) ∣ A) : C ≠ 0 := by
  rintro rfl
  apply ha
  apply seven.dvd_of_dvd_pow (n := 3)
  refine ⟨-14*A^2*B^2 - 343*A*B^4 - 2401*B^6,?_⟩
  linear_combination -he

private theorem E_mul {x : ℚ} (hb : B ≠ 0) (hx : x = (A:ℚ)/B^2)
    (he : C^2 = A*(A+49*B^2)^2+16807*B^6) :
    E x * (B:ℚ)^6 = (C:ℚ)^2 := by
  rw [E,hx,← Int.cast_pow C,he]
  push_cast
  field_simp

theorem E_ne {x y : ℚ} (h : y^2 = E x) : E x ≠ 0 := by
  obtain ⟨A,B,C,_,hb,hx,he,ha,_⟩ := integral h
  intro h0
  have hc := E_mul hb hx he
  rw [h0,zero_mul] at hc
  exact (pow_ne_zero 2 (by exact_mod_cast C_ne he ha : (C:ℚ) ≠ 0)) hc.symm

/-- Cancelling a fraction with odd numerator preserves the two-adic
valuation of its denominator. -/
private theorem depth_fraction {q : ℚ} {N D : ℤ} (hd : D ≠ 0) (hn : ¬(2:ℤ) ∣ N)
    (hq : q = N / (D : ℚ)) : depth q = padicValNat 2 D.natAbs := by
  rw [← Rat.divInt_eq_div] at hq
  obtain ⟨c,hc,hd'⟩ := Rat.num_den_mk hd hq
  have hc0 : c ≠ 0 := by rintro rfl; simp at hd'; contradiction
  have hc2 : ¬2 ∣ c.natAbs := by
    intro h
    exact hn ((Int.natCast_dvd.mpr h).trans ⟨_,hc⟩)
  rw [hd',Int.natAbs_mul,Int.natAbs_natCast,padicValNat.mul (Int.natAbs_ne_zero.mpr hc0)
    q.den_nz,padicValNat.eq_zero_of_not_dvd hc2,zero_add]
  rfl

private def top (A B C : ℤ) : ℤ :=
  (3*A^2 + 196*A*B^2 + 2401*B^4)^2 - (98*B^2 + 2*A)*4*C^2

private theorem top_odd
    (hf : (A % 4 = 1 ∧ B^2 % 4 = 0) ∨ (A % 4 = 2 ∧ B^2 % 4 = 1)) :
    ¬ (2:ℤ) ∣ top A B C := by
  have test : ∀ a b c : ZMod 2, a.val ≠ (b^2).val →
      (3*a^2 + 196*a*b^2 + 2401*b^4)^2 - (98*b^2 + 2*a)*4*c^2 ≠ 0 := by decide +kernel
  have hA := ZMod.val_intCast (n := 2) A
  have hB := ZMod.val_intCast (n := 2) (B^2)
  push_cast at hA hB
  intro h
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd (top A B C) 2).mpr h
  unfold top at hv
  push_cast at hv
  exact test _ _ _ (by omega) hv

private theorem dbl_fraction {x : ℚ} (hb : B ≠ 0) (hx : x = (A:ℚ)/B^2)
    (he : C^2 = A*(A+49*B^2)^2+16807*B^6) (hc : C ≠ 0) :
    dbl x = (top A B C:ℚ) / ((4*C^2*B^2:ℤ):ℚ) := by
  have ht : E x = (C:ℚ)^2 / (B:ℚ)^6 := (eq_div_iff (by positivity)).mpr (E_mul hb hx he)
  rw [dbl, ht, hx]
  unfold top
  push_cast
  field_simp
  ring

/-- Doubling strictly increases the two-adic depth of any rational point. -/
theorem depth_dbl {x y : ℚ} (h : y^2 = E x) : depth x < depth (dbl x) := by
  obtain ⟨A,B,C,hc,hb,hx,he,ha,hf⟩ := integral h
  have hc0 := C_ne he ha
  have hg : Nat.Coprime A.natAbs (B^2).natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact Int.isCoprime_iff_gcd_eq_one.mp hc.pow_right
  have hxD : (x.den:ℤ) = B^2 := by
    rw [hx, ← Int.cast_pow]
    exact Rat.den_div_eq_of_coprime (by positivity) hg
  rw [depth_fraction (by positivity) (top_odd hf) (dbl_fraction hb hx he hc0)]
  rw [← hxD, Int.natAbs_mul,Int.natAbs_natCast,
    padicValNat.mul (Int.natAbs_ne_zero.mpr (by positivity)) x.den_nz,
    Int.natAbs_mul, padicValNat.mul (by decide) (Int.natAbs_ne_zero.mpr (by positivity))]
  have h4 := one_le_padicValNat_of_dvd (p := 2) (by decide : (4:ℤ).natAbs ≠ 0) (by decide)
  unfold depth
  omega

end CyclotomicForms.Sept
