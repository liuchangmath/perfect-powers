import CyclotomicForms.Section3.Packed

/-!
A bit-parallel certificate for p = 13, q = 3. The identity
  (x^13 + y^13) * ((x+y)c)^2 = ((x+y)c z)^3,  c = 13^ε
holds even at a prime dividing x+y. No division in the residue ring is used.
-/
namespace CyclotomicForms.Section3.CubicSieve
open Packed

def bit (m i : ℕ) : Bool := (m >>> i) % 2 == 1

lemma bit_eq (m i : ℕ) : bit m i = m.testBit i := by
  rw [← show (m >>> i).testBit 0 = m.testBit i by rw [Nat.testBit_shiftRight, add_zero],
    Nat.testBit_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [bit, beq_iff_eq, decide_eq_true_eq]

def val (c a b : ℕ) := (a^13 + b^13) * ((a+b)*c)^2

structure Mask where
  l : ℕ
  cubes : ℕ
  rows : ℕ

def Mask.check (c : ℕ) (m : Mask) : Bool :=
  decide (19 ≤ m.l) &&
  allBelow m.l (fun a => bit m.cubes (a^3 % m.l)) &&
  allBelow m.l (fun a => allBelow m.l fun b =>
    !bit m.cubes (val c a b % m.l) || bit m.rows (a*m.l+b))

def red (m : ℕ) (x : ℤ) : ℕ := (x % (m : ℤ)).toNat

lemma red_spec {m : ℕ} (hm : 0 < m) (x : ℤ) :
    red m x < m ∧ (red m x : ℤ) ≡ x [ZMOD (m:ℤ)] := by
  have hh : 0 < (m:ℤ) := by omega
  have h := Int.emod_nonneg x hh.ne'
  have h' := Int.emod_lt_of_pos x hh
  unfold red
  rw [Int.toNat_of_nonneg h]
  exact ⟨by omega, Int.mod_modEq _ _⟩

lemma Mask.allowed {c y : ℕ} {x w : ℤ} {m : Mask}
    (hc : m.check c = true) (he : (x^13 + (y:ℤ)^13)*((x+y)*c)^2 = w^3) :
    m.rows.testBit (red m.l x * m.l + y % m.l) = true := by
  simp only [Mask.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hp : 0 < m.l := by have := hc.1.1; omega
  obtain ⟨hx,hx'⟩ := red_spec hp x
  obtain ⟨hw,hw'⟩ := red_spec hp w
  have hy : ((y % m.l : ℕ):ℤ) ≡ (y:ℤ) [ZMOD (m.l:ℤ)] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  have hv : val c (red m.l x) (y % m.l) ≡ (red m.l w)^3 [MOD m.l] := by
    apply Int.natCast_modEq_iff.mp
    unfold val
    push_cast
    exact (((hx'.pow 13).add (hy.pow 13)).mul (((hx'.add hy).mul_right (c:ℤ)).pow 2)).trans
      (by rw [he]; exact (hw'.pow 3).symm)
  have hh := at_index (at_index hc.2 hx) (Nat.mod_lt y hp)
  rw [show val c (red m.l x) (y % m.l) % m.l = _ from hv, at_index hc.1.2 hw] at hh
  simpa only [Bool.not_true, Bool.false_or, bit_eq] using hh

def repeatRow (l row : ℕ) : ℕ → ℕ
  | 0 => row
  | k+1 => let r := repeatRow l row k; r ||| (r <<< (l * 2^k))

lemma periodic {l row k i : ℕ} (hi : i < l*2^k) (h : row.testBit (i % l) = true) :
    (repeatRow l row k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, mul_one] at hi
    rw [Nat.mod_eq_of_lt hi] at h
    exact h
  | succ k ih =>
    rw [repeatRow, Nat.testBit_or]
    rw [pow_succ, ← mul_assoc] at hi
    by_cases he : i < l * 2^k
    · simp [ih he h]
    have hle : l * 2^k ≤ i := by omega
    have hr : (i - l * 2^k) % l = i % l := by
      conv => rhs; rw [← Nat.sub_add_cancel hle, Nat.add_mul_mod_self_left]
    rw [Nat.testBit_shiftLeft, ih (by omega : i - l * 2^k < l * 2^k) (by rwa [hr])]
    simp [hle]

def Mask.expand (m : Mask) (x : ℤ) : ℕ :=
  repeatRow m.l ((m.rows >>> (red m.l x * m.l)) % 2^m.l) 9

def screen (x : ℤ) : List Mask → ℕ → ℕ
  | [], v => v
  | m::ms, v => screen x ms (v &&& m.expand x)

lemma sound {c y : ℕ} {x w : ℤ} {ms : List Mask} {v : ℕ}
    (hc : ms.all (Mask.check c) = true)
    (he : (x^13 + (y:ℤ)^13)*((x+y)*c)^2 = w^3)
    (hy : y < 5300) (hv : v.testBit y = true) : (screen x ms v).testBit y = true := by
  induction ms generalizing v with
  | nil => exact hv
  | cons m ms ih =>
    rw [List.all_cons, Bool.and_eq_true] at hc
    have hm : 19 ≤ m.l := by
      have h := hc.1
      simp only [Mask.check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1
    rw [screen]
    apply ih hc.2
    rw [Nat.testBit_and, hv, Bool.true_and]
    unfold Mask.expand
    apply periodic (by norm_num; omega)
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Mask.allowed hc.1 he]
    simp [Nat.mod_lt y (by omega : 0 < m.l)]

def rowOK (ms : List Mask) (X : ℕ) : Bool :=
  (screen X ms (2^X-1) >>> 1 == 0) && (screen (-(X:ℤ)) ms (2^X-1) >>> 1 == 0)

theorem impossible {c y X : ℕ} {x w : ℤ} {ms : List Mask} (hc : ms.all (Mask.check c) = true)
    (he : (x^13 + (y:ℤ)^13)*((x+y)*c)^2 = w^3) (hx : x = X ∨ x = -(X:ℤ))
    (hy : 0 < y) (hxy : y < X) (hu : X < 5300) (hrow : rowOK ms X = true) : False := by
  have hv := sound (v := 2^X-1) hc he (by omega) (by simp [Nat.testBit_two_pow_sub_one,hxy])
  simp only [rowOK, Bool.and_eq_true, beq_iff_eq] at hrow
  have h0 : screen x ms (2^X-1) >>> 1 = 0 := by rcases hx with rfl|rfl; exact hrow.1; exact hrow.2
  have ht := congrArg (fun n : ℕ => n.testBit (y-1)) h0
  simp only [Nat.testBit_shiftRight, show 1 + (y-1) = y by omega, hv] at ht
  simp at ht

end CyclotomicForms.Section3.CubicSieve
