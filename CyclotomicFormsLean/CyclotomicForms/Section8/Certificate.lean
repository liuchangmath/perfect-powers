import CyclotomicForms.Section8.AtRoots

/-!
# From split-prime tests to an integer contradiction (§8)

The finite data to verify are separated from the algebraic argument. A
certificate forces all surviving slopes for each listed prime to lie in
one target set. Distinct prime divisibility and an integer size bound then
exclude the target. The empty target handles elimination at the first prime.
-/

namespace CyclotomicForms

open NumberField

variable {p q ε j ℓ X : ℕ} {x y z : ℤ} {d : ℕ → ℕ}

/-- The local test ignores zero numerators, allowing ℓ to divide z. -/
def PassesSplit (p q : ℕ) (d : ℕ → ℕ) (j : ℕ) {ℓ : ℕ} [Fact ℓ.Prime]
    (a b : ZMod ℓ) : Prop :=
  IsSplitSlope a b ∧ ∃ c : ZMod ℓ, ∀ u : ZMod ℓ, IsPrimitiveRoot u p →
    a + b * u ≠ 0 → splitChar q ((a + b * u) / splitUnit p d j u) = c

/-- The possible target sets in the slope table, including no surviving slope. -/
inductive SplitTarget
  | empty | zeroInfinity | zero | infinity | one | negOne
  deriving DecidableEq

namespace SplitTarget

/-- Each target is cut out by a homogeneous equation in the slope coordinates. -/
def form {R : Type*} [CommRing R] (t : SplitTarget) (a b : R) : R :=
  match t with
  | .empty => 1
  | .zeroInfinity => a * b
  | .zero => b
  | .infinity => a
  | .one => a - b
  | .negOne => a + b

/-- Bounds for |form(x,y)| when |x| and |y| are strictly below X. -/
def bound (t : SplitTarget) (X : ℕ) : ℕ :=
  match t with
  | .empty => 2
  | .zeroInfinity => X ^ 2
  | _ => 2 * X

theorem form_ne_zero (t : SplitTarget) (hs : IsSolution p x y z ε q) (hne : x ≠ y) :
    t.form x y ≠ 0 := by
  cases t
  · exact one_ne_zero
  · exact mul_ne_zero hs.x_ne_zero hs.y_ne_zero
  · exact hs.y_ne_zero
  · exact hs.x_ne_zero
  · exact sub_ne_zero.mpr hne
  · exact hs.add_ne_zero

theorem form_lt_bound (t : SplitTarget) (hx : x.natAbs < X) (hy : y.natAbs < X) :
    (t.form x y).natAbs < t.bound X := by
  cases t <;> simp only [form, bound]
  · decide
  · rw [Int.natAbs_mul, sq]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  · omega
  · omega
  · have := Int.natAbs_sub_le x y
    omega
  · have := Int.natAbs_add_le x y
    omega

theorem dvd_of_form_eq_zero (t : SplitTarget) [Fact ℓ.Prime] {s : ZMod ℓ} (hs : s ≠ 0)
    (hf : t.form (s * x) (s * y) = 0) : ℓ ∣ (t.form x y).natAbs := by
  suffices h : ((t.form x y : ℤ) : ZMod ℓ) = 0 by
    simpa only [Int.natAbs_natCast] using
      (Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
  cases t <;> simp only [form, Int.cast_one, Int.cast_mul, Int.cast_sub, Int.cast_add] at hf ⊢
  · exact hf
  · simpa only [mul_eq_zero, hs, false_or] using hf
  · exact (mul_eq_zero.mp hf).resolve_left hs
  · exact (mul_eq_zero.mp hf).resolve_left hs
  · rw [← mul_sub] at hf
    exact (mul_eq_zero.mp hf).resolve_left hs
  · rw [← mul_add] at hf
    exact (mul_eq_zero.mp hf).resolve_left hs

end SplitTarget

/-- The local checks required for one exponent vector and a given size bound. -/
def SplitCertificate (p q X : ℕ) (d : ℕ → ℕ) (j : ℕ) : Prop :=
  ∃ (t : SplitTarget) (S : Finset ℕ), t.bound X ≤ ∏ ℓ ∈ S, ℓ ∧
    ∀ ℓ ∈ S, ℓ.Prime ∧ p ∣ ℓ - 1 ∧ q ∣ ℓ - 1 ∧
    ∀ [Fact ℓ.Prime] (a b : ZMod ℓ), PassesSplit p q d j a b → t.form a b = 0

/-- A certificate cannot coexist with a single global solution passing all the tests. -/
theorem SplitCertificate.elim (hc : SplitCertificate p q X d j) (hs : IsSolution p x y z ε q)
    (hne : x ≠ y) (hx : x.natAbs < X) (hy : y.natAbs < X)
    (ht : ∀ (ℓ : ℕ) [Fact ℓ.Prime], p ∣ ℓ - 1 → q ∣ ℓ - 1 →
      ∃ s : ZMod ℓ, s ≠ 0 ∧ PassesSplit p q d j (ℓ := ℓ) (s * x) (s * y)) : False := by
  obtain ⟨t, S, hsize, htest⟩ := hc
  have hd : (∏ ℓ ∈ S, ℓ) ∣ (t.form x y).natAbs := by
    apply Finset.prod_primes_dvd _ (fun ℓ hℓ ↦ (htest ℓ hℓ).1.prime)
    intro ℓ hℓ
    obtain ⟨hp, hpd, hqd, hlocal⟩ := htest ℓ hℓ
    have : Fact ℓ.Prime := ⟨hp⟩
    obtain ⟨s, hs', hpass⟩ := ht ℓ hpd hqd
    exact t.dvd_of_form_eq_zero hs' (hlocal _ _ hpass)
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (t.form_ne_zero hs hne)) hd
  exact (not_lt_of_ge (hsize.trans hle)) (t.form_lt_bound hx hy)

/-- The unit-class input: every unit is represented modulo q-th powers by
one of the vectors in the specified search space. -/
def SplitUnitCoverage (p q : ℕ) {R : Type*} [CommRing R] (ζ : R)
    (allowed : (ℕ → ℕ) → ℕ → Prop) : Prop :=
  ∀ η : Rˣ, ∃ (d : ℕ → ℕ) (j : ℕ) (v : Rˣ), allowed d j ∧
    (η : R) = splitUnit p d j ζ * (v : R) ^ q

/-- The final implication in the split-prime argument. The class number,
unit coverage, height and finite tests are explicit inputs. -/
theorem IsSolution.false_of_split_certificates
    {K : Type*} [Field K] [NumberField K] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    [Fintype (ClassGroup (𝓞 K))] {ζ : K} {allowed : (ℕ → ℕ) → ℕ → Prop}
    (hs : IsSolution p x y z ε q) (hζ : IsPrimitiveRoot ζ p)
    (hc : q.Coprime (Fintype.card (ClassGroup (𝓞 K)))) (hq : (p - 1).Coprime q)
    (hne : x ≠ y) (hx : x.natAbs < X) (hy : y.natAbs < X)
    (hunits : SplitUnitCoverage p q hζ.toInteger allowed)
    (hcert : ∀ d j, allowed d j → SplitCertificate p q X d j) : False := by
  obtain ⟨k, η, _, _, ht⟩ := hs.split_character_at_roots hζ hc hq
  obtain ⟨d, j, v, ha, he⟩ := hunits η
  apply (hcert d j ha).elim hs hne hx hy
  intro ℓ hℓ hpd hqd
  obtain ⟨s, hs', hsl⟩ := hs.exists_split_slope ℓ
  refine ⟨s, hs', hsl, splitChar q (s * (p : ZMod ℓ) ^ k), ?_⟩
  exact ht d j v he hpd hqd rfl rfl

end CyclotomicForms
