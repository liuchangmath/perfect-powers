import CyclotomicForms.Section6.NinthInertDefs
import CyclotomicForms.Section6.NinthResidues

/-! Verified transition from x/y to b/a (or −b/a in the negative row). -/

namespace CyclotomicForms.Section6.NinthNorm.Local

inductive Row where | main | pos | neg

def Row.useAxis : Row → Bool
  | .main => true
  | _ => false

def q (s : ℕ) : Row → ℕ
  | .main => 2*(s^2 + 1)-s
  | .pos => 3*(s^2 + 1)-4*s
  | .neg => 5*(s^2 + 1)

def signed (p s : ℕ) : Row → ℕ
  | .main => s
  | .pos => p - (s^2+1-2*s) % p
  | .neg => p - (s+1)^2 % p

def u (r : ℕ) : ℕ := 1 + 180*r^2 + 3150*r^4 + 10500*r^6 + 5625*r^8
def v (r : ℕ) : ℕ := r*(9 + 420*r^2 + 3150*r^4 + 4500*r^6 + 625*r^8)

private def check (e : Row) (p : ℕ) : Bool :=
  (NinthInert.slopes p).all (fun s ↦ q s e % p != 0) &&
    Section3.Packed.allBelow p fun r ↦
      (residues e.useAxis p).contains r ||
        (NinthInert.slopes p).all fun s ↦ (u r * signed p s e) % p != (v r * q s e) % p

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private theorem checked (e : Row) : NinthInert.primes.all (check e) = true := by
  cases e <;> decide +kernel

theorem zero_mem {p : ℕ} (hp : p ∈ NinthInert.primes) : 0 ∈ NinthInert.slopes p := by
  simp only [NinthInert.primes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem q_ne_zero {p s : ℕ} (e : Row) (hp : p ∈ NinthInert.primes)
    (hs : s ∈ NinthInert.slopes p) : (q s e : ZMod p) ≠ 0 := by
  have h0 := List.all_eq_true.mp (checked e) p hp
  rw [check,Bool.and_eq_true] at h0
  have h := List.all_eq_true.mp h0.1 s hs
  rw [Ne,ZMod.natCast_eq_zero_iff,←Nat.modEq_zero_iff_dvd]
  exact bne_iff_ne.mp h

theorem mem_residues {p r s : ℕ} (e : Row) (hp : p ∈ NinthInert.primes)
    (hr : r < p) (hs : s ∈ NinthInert.slopes p)
    (he : (u r : ZMod p) * signed p s e = v r * (q s e : ZMod p)) :
    r ∈ residues e.useAxis p := by
  have h0 := List.all_eq_true.mp (checked e) p hp
  rw [check,Bool.and_eq_true] at h0
  have h := Section3.Packed.at_index h0.2 hr
  rw [Bool.or_eq_true] at h
  rcases h with h|h
  · exact List.contains_iff_mem.mp h
  · refine False.elim (bne_iff_ne.mp (List.all_eq_true.mp h s hs) ?_)
    rw [←Nat.cast_mul,←Nat.cast_mul] at he
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp he

end CyclotomicForms.Section6.NinthNorm.Local
