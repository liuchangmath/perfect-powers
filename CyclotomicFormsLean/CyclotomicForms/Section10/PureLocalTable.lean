import CyclotomicForms.Section10.PureInertDefs
import CyclotomicForms.Section10.PureSplit
import CyclotomicForms.Section10.PureResidues
import CyclotomicForms.Section3.Packed

/-! The projective image of each permitted residue for pure fifth powers. -/

namespace CyclotomicForms.Section10.PureCRT.Local

def primes : List ℕ := [3,19,29,59,751,79,199,271,251,239,109,101,499,661,421,401,349]

def choices (p : ℕ) : List ℕ :=
  0 :: (if p ∈ PureInert.primes then PureInert.slopes p else PureSplit.slopes p)

def q (s : ℕ) : ℕ := 2*(s^2 + 1) - s
def u (r : ℕ) : ℕ := 1 + 50*r^2 + 125*r^4
def v (r : ℕ) : ℕ := 5*r*(1+10*r^2+5*r^4)

private def check (p : ℕ) : Bool :=
  (choices p).all (fun s ↦ q s % p != 0) &&
    Section3.Packed.allBelow p fun r ↦
      (residues p).contains r ||
        (choices p).all fun s ↦ (u r * s) % p != (v r * q s) % p

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem checked : primes.all check = true := by decide +kernel

theorem params {p : ℕ} (hp : p ∈ primes) :
    p.Prime ∧ 2 < p ∧ 0 ∈ choices p := by
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by decide⟩

theorem q_ne_zero {p s : ℕ} (hp : p ∈ primes) (hs : s ∈ choices p) :
    (q s : ZMod p) ≠ 0 := by
  have h0 := List.all_eq_true.mp checked p hp
  rw [check, Bool.and_eq_true] at h0
  have h := List.all_eq_true.mp h0.1 s hs
  rw [Ne, ZMod.natCast_eq_zero_iff, ← Nat.modEq_zero_iff_dvd]
  exact bne_iff_ne.mp h

theorem mem_residues {p r s : ℕ} (hp : p ∈ primes) (hr : r < p) (hs : s ∈ choices p)
    (he : (u r : ZMod p) * s = v r * (q s : ZMod p)) : r ∈ residues p := by
  have h0 := List.all_eq_true.mp checked p hp
  rw [check, Bool.and_eq_true] at h0
  have h := Section3.Packed.at_index h0.2 hr
  rw [Bool.or_eq_true] at h
  rcases h with h|h
  · exact List.contains_iff_mem.mp h
  · refine False.elim (bne_iff_ne.mp (List.all_eq_true.mp h s hs) ?_)
    rw [← Nat.cast_mul,← Nat.cast_mul] at he
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp he

end CyclotomicForms.Section10.PureCRT.Local
