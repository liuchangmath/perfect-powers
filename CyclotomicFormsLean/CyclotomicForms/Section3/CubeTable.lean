import CyclotomicForms.Section3.Packed

/-!
A bit-parallel certificate for p = 11, q = 3. The identity
  (x^11 + y^11) * ((x+y)c)^2 = ((x+y)c z)^3,  c = 11^ε
holds even at a prime dividing x+y. No division in the residue ring is used.
-/
namespace CyclotomicForms.Section3.Cube11
open Packed

def bit (m i : ℕ) : Bool := (m >>> i) % 2 == 1

lemma bit_eq (m i : ℕ) : bit m i = m.testBit i := by
  rw [← show (m >>> i).testBit 0 = m.testBit i by rw [Nat.testBit_shiftRight, add_zero],
    Nat.testBit_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [bit, beq_iff_eq, decide_eq_true_eq]

def val (c a b : ℕ) := (a^11 + b^11) * ((a+b)*c)^2

structure Mask where
  l : ℕ
  cubes : ℕ
  rows : ℕ

def Mask.check (c : ℕ) (m : Mask) : Bool :=
  decide (7 ≤ m.l) &&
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
    (hc : m.check c = true) (he : (x^11 + (y:ℤ)^11)*((x+y)*c)^2 = w^3) :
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
    exact (((hx'.pow 11).add (hy.pow 11)).mul (((hx'.add hy).mul_right (c:ℤ)).pow 2)).trans
      (by rw [he]; exact (hw'.pow 3).symm)
  have hh := at_index (at_index hc.2 hx) (Nat.mod_lt y hp)
  rw [show val c (red m.l x) (y % m.l) % m.l = _ from hv, at_index hc.1.2 hw] at hh
  simpa only [Bool.not_true, Bool.false_or, bit_eq] using hh


def Mask.multiplier (m : Mask) : ℕ :=
  (2 ^ (m.l * (162000 / m.l + 1)) - 1) / (2^m.l-1)

def Mask.expandNat (m : Mask) (i : ℕ) : ℕ :=
  ((m.rows >>> (i * m.l)) % 2^m.l) * m.multiplier

def both (X : ℕ) : List Mask → ℕ → ℕ → Bool
  | [], u, v => (u >>> 1 == 0) && (v >>> 1 == 0)
  | m::ms, u, v =>
    both X ms (u &&& m.expandNat (X % m.l)) (v &&& m.expandNat ((m.l - X % m.l) % m.l))

def rowOK (ms : List Mask) (X : ℕ) : Bool :=
  both X ms (2^X-1) (2^X-1)

end CyclotomicForms.Section3.Cube11
