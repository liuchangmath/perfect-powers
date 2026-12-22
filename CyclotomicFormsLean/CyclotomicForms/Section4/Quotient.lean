import CyclotomicForms.Section1.Exponent
import CyclotomicForms.Section1.Reductions

/-!
# Section 4, reciprocal quotient maps at index nineteen

The genus-four rational point restrictions are explicit hypotheses.
The quotient polynomial identities, excluded values and passage from
integral homogeneous solutions to rational points are proved here.
-/

namespace CyclotomicForms.Nineteen

def phi (t : ℚ) : ℚ := ∑ j ∈ Finset.range 19, t ^ j

def f (T : ℚ) : ℚ :=
  T ^ 9 + T ^ 8 - 8 * T ^ 7 - 7 * T ^ 6 + 21 * T ^ 5 + 15 * T ^ 4 -
  20 * T ^ 3 - 10 * T ^ 2 + 5 * T + 1

def gMinus (X : ℚ) : ℚ :=
  1 - 17 * X + 120 * X ^ 2 - 455 * X ^ 3 + 1001 * X ^ 4 - 1287 * X ^ 5 +
  924 * X ^ 6 - 330 * X ^ 7 + 45 * X ^ 8 - X ^ 9

def gPlus (X : ℚ) : ℚ :=
  1 + 19 * X + 152 * X ^ 2 + 665 * X ^ 3 + 1729 * X ^ 4 + 2717 * X ^ 5 +
  2508 * X ^ 6 + 1254 * X ^ 7 + 285 * X ^ 8 + 19 * X ^ 9

/-- The only possible finite X-coordinates on the untwisted quotient. -/
def MinusPoints : Prop :=
  ∀ X Y : ℚ, Y ^ 2 = gMinus X → X = 0 ∨ X = 1

/-- The twisted quotient has no finite rational point. -/
def PlusPoints : Prop :=
  ∀ X Y : ℚ, Y ^ 2 = 19 * gPlus X → False

lemma phi_expand (t : ℚ) :
    phi t = 1 + t + t ^ 2 + t ^ 3 + t ^ 4 + t ^ 5 + t ^ 6 + t ^ 7 + t ^ 8 + t ^ 9 +
    t ^ 10 + t ^ 11 + t ^ 12 + t ^ 13 + t ^ 14 + t ^ 15 + t ^ 16 + t ^ 17 + t ^ 18 := by
  norm_num [phi, Finset.sum_range_succ]

set_option maxHeartbeats 800000 in
lemma trace_identity {t : ℚ} (ht : t ≠ 0) : t ^ 9 * f (t + t⁻¹) = phi t := by
  rw [phi_expand, f]
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma gMinus_identity {X : ℚ} (hX : X ≠ 0) : X ^ 9 * f (-2 + X⁻¹) = gMinus X := by
  rw [f, gMinus]
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma gPlus_identity {X : ℚ} (hX : X ≠ 0) : X ^ 9 * f (2 + X⁻¹) = gPlus X := by
  rw [f, gPlus]
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma minus_pullback {t : ℚ} (ht : t ≠ -1) :
    (t + 1) ^ 18 * gMinus (t / (t + 1) ^ 2) = phi t := by
  have hd : t + 1 ≠ 0 := by intro hh; apply ht; linarith
  rw [gMinus, phi_expand]
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma plus_pullback {t : ℚ} (ht : t ≠ 1) :
    (t - 1) ^ 18 * gPlus (t / (t - 1) ^ 2) = phi t := by
  have hd := sub_ne_zero.mpr ht
  rw [gPlus, phi_expand]
  field_simp
  ring

/-- The untwisted quotient map is defined also at t = 0. -/
theorem to_minus {t Z : ℚ} (ht : t ≠ -1) (heq : Z ^ 2 = phi t) :
    (Z / (t + 1) ^ 9) ^ 2 = gMinus (t / (t + 1) ^ 2) := by
  have hd : t + 1 ≠ 0 := by intro hh; apply ht; linarith
  rw [div_pow, ← pow_mul, div_eq_iff (by positivity), heq, mul_comm]
  exact (minus_pullback ht).symm

/-- Twisted quotient map away from the omitted point t = 1. -/
theorem to_plus {t Z : ℚ} (ht : t ≠ 1) (heq : Z ^ 2 = 19 * phi t) :
    (Z / (t - 1) ^ 9) ^ 2 = 19 * gPlus (t / (t - 1) ^ 2) := by
  have hd := sub_ne_zero.mpr ht
  rw [div_pow, ← pow_mul, div_eq_iff (by positivity), heq, ← plus_pullback ht]
  ring

/-- A rational preimage of X = 1 would imply (2t + 1)² + 3 = 0. -/
lemma ratio_ne_one {t : ℚ} (ht : t ≠ -1) : t / (t + 1) ^ 2 ≠ 1 := by
  have hd : t + 1 ≠ 0 := by intro hh; apply ht; linarith
  intro he
  have h := (div_eq_iff (pow_ne_zero 2 hd)).mp he
  nlinarith [sq_nonneg (2 * t + 1)]

/-- Proposition 4.1 in the untwisted case, conditional only on the finite
point restriction for its quotient. -/
theorem untwisted_iff (hm : MinusPoints) (t : ℚ) :
    (∃ Z : ℚ, Z ^ 2 = phi t) ↔ t = -1 ∨ t = 0 := by
  constructor
  · rintro ⟨Z, heq⟩
    by_cases ht : t = -1
    · exact Or.inl ht
    have hd : t + 1 ≠ 0 := by intro hh; apply ht; linarith
    have hz := (hm _ _ (to_minus ht heq)).resolve_right (ratio_ne_one ht)
    right
    simpa using (div_eq_iff (pow_ne_zero 2 hd)).mp hz
  · rintro (rfl | rfl) <;> exact ⟨1, by norm_num [phi_expand]⟩

/-- Proposition 4.1 in the twisted case, including the omitted t = 1. -/
theorem twisted_iff (hp : PlusPoints) (t : ℚ) :
    (∃ Z : ℚ, Z ^ 2 = 19 * phi t) ↔ t = 1 := by
  constructor
  · rintro ⟨Z, heq⟩
    by_contra ht
    exact hp _ _ (to_plus ht heq)
  · rintro rfl
    exact ⟨19, by norm_num [phi_expand]⟩

/-- Dehomogenization with the sign convention t = -x/y. -/
lemma dehomogenize {x y : ℤ} (hy : y ≠ 0) (hs : x + y ≠ 0) :
    phi (-(x : ℚ) / y) = (F 19 x y : ℚ) / (y : ℚ) ^ 18 := by
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have hs' : (x : ℚ) + y ≠ 0 := by exact_mod_cast hs
  have ht : -(x : ℚ) / y - 1 ≠ 0 := by
    intro hh
    have ht' := (div_eq_iff hy').mp (sub_eq_zero.mp hh)
    apply hs'
    linarith
  have he : ((x : ℚ) + y) * F 19 x y = (x : ℚ) ^ 19 + (y : ℚ) ^ 19 := by
    exact_mod_cast add_mul_F (by decide : Odd 19) x y
  apply mul_right_cancel₀ ht
  rw [phi, geom_sum_mul]
  field_simp
  linear_combination he

/-- The factor d in Z = d z / y^9 must appear on both sides of the map. -/
theorem rational_point {x y z : ℤ} {ε : ℕ} (h : IsSolution 19 x y z ε 2) :
    ∃ Z : ℚ, Z ^ 2 = (19 : ℚ) ^ ε * phi (-(x : ℚ) / y) := by
  refine ⟨19 ^ ε * z / (y : ℚ) ^ 9, ?_⟩
  rw [dehomogenize h.y_ne_zero h.add_ne_zero, h.heq]
  push_cast
  ring

/-- The two stated genus-four restrictions suffice for the homogeneous
square branch, including both values of ε and all signs of x,y,z. -/
theorem trivial_of_quotients (hm : MinusPoints) (hp : PlusPoints) {x y z : ℤ} {ε : ℕ}
    (h : IsSolution 19 x y z ε 2) : IsTrivialSolution x y z ε 2 := by
  obtain ⟨Z, hz⟩ := rational_point h
  have hy : (y : ℚ) ≠ 0 := by exact_mod_cast h.y_ne_zero
  rcases h.hε with he | he
  · rw [he, pow_zero, one_mul] at hz
    rcases (untwisted_iff hm _).mp ⟨Z, hz⟩ with ht | ht
    · have heq := (div_eq_iff hy).mp ht
      have hxy : x = y := by exact_mod_cast (show (x : ℚ) = y by linarith)
      exact h.trivial_of_abs_eq (congrArg abs hxy)
    · have heq := (div_eq_iff hy).mp ht
      exact (h.x_ne_zero (by exact_mod_cast (show (x : ℚ) = 0 by linarith))).elim
  · rw [he, pow_one] at hz
    have ht := (div_eq_iff hy).mp ((twisted_iff hp _).mp ⟨Z, hz⟩)
    exact (h.add_ne_zero (by exact_mod_cast (show (x : ℚ) + y = 0 by linarith))).elim

end CyclotomicForms.Nineteen
