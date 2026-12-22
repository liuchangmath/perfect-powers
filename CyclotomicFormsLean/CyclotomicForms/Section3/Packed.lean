import CyclotomicForms.Section3.PowerTest

/-! Rectangles with one integer per row. Each 48-bit field is an independent
witness. Correctness of the proof does not require knowing how they were found. -/
namespace CyclotomicForms.Section3
namespace Packed

def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && allBelow n f

theorem at_index {n i : ℕ} {f : ℕ → Bool} (h : allBelow n f = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

def cell (c j : ℕ) : ℕ := (c >>> (48*j)) % 281474976710656

def run (p q A B : ℕ) (cert : List ℕ) : Bool :=
  allBelow (B-A) fun i =>
    let x := A+i
    allBelow (2*x-1) fun j =>
      gapTest p q x ((j : ℤ) - x + 1) (cell (cert.getD i 0) j)

theorem no_run {x y z : ℤ} {p q ε A B : ℕ}
    (hs : IsSolution p x y z ε q) (hp : 5 ≤ p) (hx : (A:ℤ) ≤ x) (hb : x < (B:ℤ))
    (hy : |y| < x) (cert : List ℕ) (hc : run p q A B cert = true) : False := by
  have hyl := abs_lt.mp hy
  let i := (x - A).toNat
  let j := (y+x-1).toNat
  have hi : i < B-A := by unfold i; omega
  have hj : j < 2 * (A+i) - 1 := by unfold i j; omega
  have hx' : (↑(A+i) : ℤ) = x := by unfold i; omega
  have hy' : (j:ℤ) - x + 1 = y := by unfold j; omega
  have h := at_index (at_index hc hi) hj
  simp only [hx', hy'] at h
  exact no_gap hs hp hy _ h

end Packed
end CyclotomicForms.Section3
