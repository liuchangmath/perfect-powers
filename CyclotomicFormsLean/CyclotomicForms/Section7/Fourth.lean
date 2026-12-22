import CyclotomicForms.Defs

/-!
# The finite fourth-power obstruction of Section 7

The parameter w would be a square or minus a square in ℚ. We test the absolute
numerator in lowest terms, so no rounding or real-number computation is required.
-/

namespace CyclotomicForms.Fourth

def step (a : ℚ × ℚ) : ℚ × ℚ :=
  let L := (5 - a.2) / (5 - a.1)
  let U := L ^ 2 - a.1
  (U, L * (5 - U) - 5)

def seed : ℚ × ℚ := (4, -2)

def ordinate (a : ℚ × ℚ) : ℚ :=
  (2 * a.1 - 5) * (a.1 / a.2) ^ 2 - 1

def obstructed (a : ℚ × ℚ) : Bool :=
  let t := (ordinate a).num.natAbs
  decide (a.1 ≠ 5 ∧ a.2 ≠ 0 ∧ t.sqrt ^ 2 ≠ t)

def run : ℕ → ℚ × ℚ → Bool
  | 0, _ => true
  | k + 1, a => obstructed a && run k (step a)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem verified : run 54 seed = true := by decide +kernel

lemma run_spec {n : ℕ} {a : ℚ × ℚ} (h : run n a = true) (j : ℕ) (hj : j < n) :
    obstructed (step^[j] a) = true := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    rw [run, Bool.and_eq_true] at h
    cases j with
    | zero => exact h.1
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact ih h.2 j (by omega)

lemma check_at {k : ℕ} (hk : k < 54) :
    (step^[k] seed).1 ≠ 5 ∧ (step^[k] seed).2 ≠ 0 ∧
    (ordinate (step^[k] seed)).num.natAbs.sqrt ^ 2 ≠ (ordinate (step^[k] seed)).num.natAbs :=
  of_decide_eq_true (run_spec verified k hk)

open WeierstrassCurve.Affine

/-- The origin is assigned (0,0) only for this projection. The finite check
rules it out by verifying a nonzero second coordinate at each iteration. -/
def coords : E0.Point → ℚ × ℚ
  | .zero => (0, 0)
  | .some x y _ => (x, y)

lemma coords_two : coords ((2 : ℕ) • E0_P) = seed := by
  have hy : (5 : ℚ) ≠ E0.negY 5 5 := by norm_num [negY, E0]
  rw [two_nsmul, E0_P, Point.add_self_of_Y_ne hy]
  change (_, _) = _
  norm_num [seed, slope, addX, addY, negAddY, negY, E0]

lemma coords_next (Q : E0.Point) (hx : (coords Q).1 ≠ 5) (hy : (coords Q).2 ≠ 0) :
    coords (E0_P + Q) = step (coords Q) := by
  cases Q with
  | zero => exact (hy rfl).elim
  | some x y h =>
    change x ≠ 5 at hx
    rw [E0_P, Point.add_of_X_ne (Ne.symm hx)]
    simp only [coords, step, addY, negAddY, addX, negY, slope_of_X_ne (Ne.symm hx)]
    apply Prod.ext <;> simp [E0]
    ring

theorem multiple_coords {k : ℕ} (hk : k < 54) :
    coords ((k + 2) • E0_P) = step^[k] seed := by
  induction k with
  | zero => exact coords_two
  | succ k ih =>
    have h := check_at (show k < 54 by omega)
    have hi := ih (by omega)
    rw [show k.succ + 2 = (k + 2).succ by omega, succ_nsmul, add_comm,
      coords_next _ (by rw [hi]; exact h.1) (by rw [hi]; exact h.2.1),
      hi, Function.iterate_succ_apply']

/-- No rational square up to sign for the inverse quartic coordinate of mP. -/
theorem no_signed_square (m : ℕ) (hm : 2 ≤ m) (hu : m ≤ 55) (r : ℚ) :
    ordinate (coords (m • E0_P)) ≠ r ^ 2 ∧ ordinate (coords (m • E0_P)) ≠ -(r ^ 2) := by
  have hk : m - 2 < 54 := by omega
  have hc := multiple_coords hk
  rw [Nat.sub_add_cancel hm] at hc
  rw [hc]
  have h := (check_at hk).2.2
  have hn : (r.num.natAbs ^ 2).sqrt ^ 2 = r.num.natAbs ^ 2 := by
    rw [pow_two r.num.natAbs, Nat.sqrt_eq, pow_two]
  constructor
  · intro he
    rw [he, Rat.num_pow, Int.natAbs_pow] at h
    exact h hn
  · intro he
    rw [he, Rat.neg_num, Int.natAbs_neg, Rat.num_pow, Int.natAbs_pow] at h
    exact h hn

end CyclotomicForms.Fourth
