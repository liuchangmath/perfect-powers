import CyclotomicForms.Section11.SevenSplitDefs
import CyclotomicForms.Section3.Packed

/-! Kernel calculation with homogeneous coordinates.
Each pair of nonzero numerators must give the same seventh-power
character after clearing the denominators. -/
namespace CyclotomicForms.Section11.SevenSplit
open Residue CyclotomicForms.Section3

def roots : ℕ → List ℕ
  | 71 => [5,25,54,57]
  | 211 => [55,71,107,188]
  | 281 => [86,90,153,232]
  | 421 => [252,279,354,377]
  | 491 => [101,183,316,381]
  | 631 => [228,242,279,512]
  | 701 => [89,210,464,638]
  | 911 => [19,48,361,482]
  | _ => []

def denom (ℓ ε : ℕ) (k : ℤ) (t : ℕ) : ℕ :=
  let d := V.factor ε k
  ((d.a + d.b*t + d.c*(t:ℤ)^2 + d.d*(t:ℤ)^3) % ℓ).toNat

def chi (ℓ x : ℕ) : ℕ := (x % ℓ)^((ℓ-1)/7) % ℓ

def passes (ℓ ε : ℕ) (k : ℤ) (X Y : ℕ) : Bool :=
  (roots ℓ).all fun t => (roots ℓ).all fun u =>
    let T := X + t * Y
    let U := X + u * Y
    (T % ℓ == 0) || (U % ℓ == 0) ||
      (chi ℓ (T * denom ℓ ε k u) == chi ℓ (U * denom ℓ ε k t))

private def rows : List (ℕ × ℤ) :=
  [(0,0),(0,1),(0,3),(1,0),(1,-3),(1,-2)]

private def check (ℓ ε : ℕ) (k : ℤ) : Bool :=
  (decide (axis ε k) || !(passes ℓ ε k 1 0)) &&
  Packed.allBelow ℓ (fun s => !(passes ℓ ε k s 1) || decide (s ∈ slopes ℓ ε k))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checked :
    primes.all (fun ℓ => rows.all (fun r => check ℓ r.1 r.2)) = true := by
  decide +kernel

variable {ℓ ε : ℕ} {k : ℤ}

theorem prime_props (hp : ℓ ∈ primes) : ℓ.Prime ∧ 7 ∣ ℓ-1 := by
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem root_props {t : ℕ} (hp : ℓ ∈ primes) (ht : t ∈ roots ℓ) :
    ((t:ZMod ℓ)^5 = 1) ∧ (1+(t:ZMod ℓ)+(t:ZMod ℓ)^2+(t:ZMod ℓ)^3+(t:ZMod ℓ)^4 = 0) := by
  have h : primes.all (fun p => (roots p).all fun r =>
    r^5 % p == 1 % p && (1+r+r^2+r^3+r^4) % p == 0) = true := by decide +kernel
  have hr := List.all_eq_true.mp (List.all_eq_true.mp h ℓ hp) t ht
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  constructor
  · have := (ZMod.natCast_eq_natCast_iff' _ _ ℓ).mpr hr.1
    push_cast at this
    exact this
  · have := (ZMod.natCast_eq_natCast_iff' _ 0 ℓ).mpr hr.2
    push_cast at this
    exact this

private theorem for_row (hp : ℓ ∈ primes) (hr : axis ε k ∨ plus ε k ∨ minus ε k) :
    check ℓ ε k = true := by
  have h : (ε,k) ∈ rows := by
    rcases hr with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      decide
  exact List.all_eq_true.mp (List.all_eq_true.mp checked ℓ hp) (ε,k) h

theorem at_infinity (hp : ℓ ∈ primes) (hr : axis ε k ∨ plus ε k ∨ minus ε k)
    (h : passes ℓ ε k 1 0 = true) : axis ε k := by
  have hc := for_row hp hr
  rw [check, Bool.and_eq_true] at hc
  simpa [h] using hc.1

theorem at_finite {s : ℕ} (hp : ℓ ∈ primes) (hr : axis ε k ∨ plus ε k ∨ minus ε k)
    (hs : s < ℓ) (h : passes ℓ ε k s 1 = true) : s ∈ slopes ℓ ε k := by
  have hc := for_row hp hr
  rw [check, Bool.and_eq_true] at hc
  simpa [h] using Packed.at_index hc.2 hs

end CyclotomicForms.Section11.SevenSplit

