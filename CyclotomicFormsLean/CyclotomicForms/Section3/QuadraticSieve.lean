import CyclotomicForms.Section3.CubicSieve

/-! The quadratic analogue of the bit-parallel sieve for p = 29, 31.
The necessary identity is (x^p+y^p)(x+y)c = ((x+y)c z)^2.
All reductions allow zero residues, even when the prime divides x+y. -/
namespace CyclotomicForms.Section3.QuadraticSieve
open Packed
open CubicSieve (bit bit_eq red red_spec repeatRow periodic)

def val (p c a b : ℕ) := (a^p + b^p) * ((a+b)*c)

structure Mask where
  l : ℕ
  squares : ℕ
  rows : ℕ

def Mask.check (p c : ℕ) (m : Mask) : Bool :=
  decide (11 ≤ m.l) &&
  allBelow m.l (fun a => bit m.squares (a^2 % m.l)) &&
  allBelow m.l (fun a => allBelow m.l fun b =>
    !bit m.squares (val p c a b % m.l) || bit m.rows (a*m.l+b))

lemma Mask.allowed {p c y : ℕ} {x w : ℤ} {m : Mask}
    (hc : m.check p c = true) (he : (x^p + (y:ℤ)^p)*((x+y)*c) = w^2) :
    m.rows.testBit (red m.l x * m.l + y % m.l) = true := by
  simp only [Mask.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hp : 0 < m.l := by have := hc.1.1; omega
  obtain ⟨hx,hx'⟩ := red_spec hp x
  obtain ⟨hw,hw'⟩ := red_spec hp w
  have hy : ((y % m.l : ℕ):ℤ) ≡ (y:ℤ) [ZMOD (m.l:ℤ)] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  have hv : val p c (red m.l x) (y % m.l) ≡ (red m.l w)^2 [MOD m.l] := by
    apply Int.natCast_modEq_iff.mp
    unfold val
    push_cast
    exact (((hx'.pow p).add (hy.pow p)).mul ((hx'.add hy).mul_right (c:ℤ))).trans
      (by rw [he]; exact (hw'.pow 2).symm)
  have hh := at_index (at_index hc.2 hx) (Nat.mod_lt y hp)
  rw [show val p c (red m.l x) (y % m.l) % m.l = _ from hv, at_index hc.1.2 hw] at hh
  simpa only [Bool.not_true, Bool.false_or, bit_eq] using hh

def Mask.expand (m : Mask) (x : ℤ) : ℕ :=
  repeatRow m.l ((m.rows >>> (red m.l x * m.l)) % 2^m.l) 8

def screen (x : ℤ) : List Mask → ℕ → ℕ
  | [], v => v
  | m::ms, v => screen x ms (v &&& m.expand x)

lemma sound {p c y : ℕ} {x w : ℤ} {ms : List Mask} {v : ℕ}
    (hc : ms.all (Mask.check p c) = true)
    (he : (x^p + (y:ℤ)^p)*((x+y)*c) = w^2)
    (hy : y < 1932) (hv : v.testBit y = true) : (screen x ms v).testBit y = true := by
  induction ms generalizing v with
  | nil => exact hv
  | cons m ms ih =>
    rw [List.all_cons, Bool.and_eq_true] at hc
    have hm : 11 ≤ m.l := by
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

theorem impossible {p c y X : ℕ} {x w : ℤ} {ms : List Mask} (hc : ms.all (Mask.check p c) = true)
    (he : (x^p + (y:ℤ)^p)*((x+y)*c) = w^2) (hx : x = X ∨ x = -(X:ℤ))
    (hy : 0 < y) (hxy : y < X) (hu : X < 1932) (hrow : rowOK ms X = true) : False := by
  have hv := sound (v := 2^X-1) hc he (by omega) (by simp [Nat.testBit_two_pow_sub_one,hxy])
  simp only [rowOK, Bool.and_eq_true, beq_iff_eq] at hrow
  have h0 : screen x ms (2^X-1) >>> 1 = 0 := by rcases hx with rfl|rfl; exact hrow.1; exact hrow.2
  have ht := congrArg (fun n : ℕ => n.testBit (y-1)) h0
  simp only [Nat.testBit_shiftRight, show 1 + (y-1) = y by omega, hv] at ht
  simp at ht

end CyclotomicForms.Section3.QuadraticSieve
