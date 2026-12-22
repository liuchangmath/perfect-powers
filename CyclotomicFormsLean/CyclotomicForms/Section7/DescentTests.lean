import CyclotomicForms.Defs

/-!
# Two finite checks in the proof of Lemma 7.1

The obstruction to the negative square class on the isogenous curve is a congruence.
The search for a generator only concerns rational abscissas of bounded height.
These checks do not assume or compute the rank.
-/
namespace CyclotomicForms.Quintic

/-! ## The obstruction modulo 32 -/

private def sq32 (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 9
  | 4 => 16
  | 5 => 17
  | _ => 25

private lemma square_residues : ∀ n : Fin 32, ∃ i : Fin 7,
    (n.val : ℤ) ^ 2 % 32 = sq32 i ∧ (n.val : ℤ) % 2 = sq32 i % 2 := by
  decide +kernel

private lemma square_mod_32 (n : ℤ) :
    ∃ i : Fin 7, n ^ 2 ≡ sq32 i [ZMOD 32] ∧ n % 2 = sq32 i % 2 := by
  obtain ⟨i, hi, hp⟩ := square_residues ⟨(n % 32).toNat, by omega⟩
  have ht : ((n % 32).toNat : ℤ) = n % 32 := by omega
  dsimp only at hi hp
  rw [ht] at hi hp
  refine ⟨i, ?_, by omega⟩
  rw [← hi]
  exact ((Int.mod_modEq n 32).pow 2).symm.trans (Int.mod_modEq _ _).symm

set_option maxHeartbeats 1000000 in
private lemma negative_residues : ∀ i j k : Fin 7,
    (-(sq32 i) ^ 2 + 50 * sq32 i * sq32 j - 125 * sq32 j ^ 2) % 32 = sq32 k % 32 →
    sq32 i % 2 = 0 ∧ sq32 j % 2 = 0 := by
  decide +kernel

/-- The class −1 is impossible for E₁' in the notation of the paper. -/
theorem no_negative_class {M e : ℤ} (hc : Int.gcd M e = 1) (N : ℤ) :
    N ^ 2 ≠ -M ^ 4 + 50 * M ^ 2 * e ^ 2 - 125 * e ^ 4 := by
  intro h
  obtain ⟨i, hi, hm⟩ := square_mod_32 M
  obtain ⟨j, hj, he⟩ := square_mod_32 e
  obtain ⟨k, hk, _⟩ := square_mod_32 N
  have hp := ((hi.pow 2).neg.add ((hi.mul_left 50).mul hj)).sub ((hj.pow 2).mul_left 125)
  rw [← pow_mul, ← pow_mul] at hp
  rw [h] at hk
  obtain ⟨h1, h2⟩ := negative_residues i j k (hp.symm.trans hk).eq
  have hbad := Int.dvd_coe_gcd (show (2 : ℤ) ∣ M by omega) (show (2 : ℤ) ∣ e by omega)
  rw [hc] at hbad
  norm_num at hbad

/-! ## The bounded saturation search -/

/-- Here B is the denominator b², rather than b. -/
abbrev Candidate (a B : ℤ) : Prop :=
  (a = 1 ∧ B = 1) ∨ (a = 4 ∧ B = 1) ∨ (a = 5 ∧ B = 1) ∨
  (a = 5 ∧ B = 4) ∨ (a = 1 ∧ B = 9)

private def value (a B : ℤ) : ℤ := a * (a ^ 2 - 5 * a * B + 5 * B ^ 2)

set_option maxHeartbeats 1000000 in
private lemma bounded_search : ∀ i j : Fin 13,
    let a := (i.val : ℤ)
    let B := (j.val : ℤ)
    1 ≤ a → 1 ≤ B → j.val.sqrt ^ 2 = j.val → Int.gcd a B = 1 →
      (value a B).natAbs.sqrt ^ 2 = (value a B).natAbs → Candidate a B := by
  decide +kernel

private lemma sqrt_sq {t : ℤ} (h : IsSquare t) : t.natAbs.sqrt ^ 2 = t.natAbs := by
  obtain ⟨u, rfl⟩ := h
  rw [Int.natAbs_mul, Nat.sqrt_eq, pow_two]

/-- Exact finite list of pairs (a,b²) giving a square under the saturation bound. -/
theorem saturation_list {a b : ℤ} (ha : 1 ≤ a) (ha' : a ≤ 12) (hb : 1 ≤ b ^ 2)
    (hb' : b ^ 2 ≤ 12) (hc : Int.gcd a b = 1) :
    IsSquare (a * (a ^ 2 - 5 * a * b ^ 2 + 5 * b ^ 4)) ↔ Candidate a (b ^ 2) := by
  rw [show b ^ 4 = (b ^ 2) ^ 2 by ring]
  constructor
  · intro h
    have h1 := bounded_search ⟨a.natAbs, by omega⟩ ⟨(b ^ 2).natAbs, by omega⟩
    dsimp only at h1
    rw [show (a.natAbs : ℤ) = a by omega,
      show ((b ^ 2).natAbs : ℤ) = b ^ 2 by omega] at h1
    exact h1 ha hb (sqrt_sq ⟨b, pow_two b⟩) (Int.gcd_pow_right_of_gcd_eq_one hc) (sqrt_sq h)
  · rintro (⟨ha1,hb1⟩|⟨ha1,hb1⟩|⟨ha1,hb1⟩|⟨ha1,hb1⟩|⟨ha1,hb1⟩) <;>
      rw [ha1,hb1]
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨19, by norm_num⟩


open WeierstrassCurve.Affine

/-- Affine point with prescribed abscissa. -/
def AtX (Q : E0.Point) (U : ℚ) : Prop :=
  ∃ V : ℚ, ∃ h : E0.Nonsingular U V, Q = Point.some U V h

theorem two_P_coords :
    ∃ h : E0.Nonsingular 4 (-2), (2 : ℕ) • E0_P = Point.some 4 (-2) h := by
  refine ⟨(E0_nonsingular_iff _ _).mpr (by norm_num), ?_⟩
  have hy : (5 : ℚ) ≠ E0.negY 5 5 := by norm_num [negY, E0]
  rw [two_nsmul, E0_P, Point.add_self_of_Y_ne hy, Point.some.injEq]
  norm_num [slope, addX, addY, negAddY, negY, E0]

theorem three_P_coords :
    ∃ h : E0.Nonsingular 45 (-285), (3 : ℕ) • E0_P = Point.some 45 (-285) h := by
  obtain ⟨_, ht⟩ := two_P_coords
  refine ⟨(E0_nonsingular_iff _ _).mpr (by norm_num), ?_⟩
  rw [succ_nsmul E0_P 2, ht, E0_P,
    Point.add_of_X_ne (by norm_num : (4 : ℚ) ≠ 5), Point.some.injEq]
  norm_num [slope, addX, addY, negAddY, negY, E0]

/-- Witnesses for every abscissa in the finite search, in the order of Lemma 7.1. -/
theorem saturation_witnesses :
    AtX (E0_P + E0_T) 1 ∧ AtX ((2 : ℕ) • E0_P) 4 ∧ AtX E0_P 5 ∧
    AtX ((2 : ℕ) • E0_P + E0_T) (5 / 4) ∧ AtX ((3 : ℕ) • E0_P + E0_T) (1 / 9) := by
  obtain ⟨h2, ht⟩ := two_P_coords
  obtain ⟨h3, hu⟩ := three_P_coords
  refine ⟨?_, ⟨-2, h2, ht⟩, ⟨5, E0_P_ns, rfl⟩, ?_, ?_⟩
  · refine ⟨-1, (E0_nonsingular_iff _ _).mpr (by norm_num), ?_⟩
    rw [E0_P, E0_T, Point.add_of_X_ne (by norm_num : (5 : ℚ) ≠ 0), Point.some.injEq]
    norm_num [slope, addX, addY, negAddY, negY, E0]
  · refine ⟨5 / 8, (E0_nonsingular_iff _ _).mpr (by norm_num), ?_⟩
    rw [ht, E0_T, Point.add_of_X_ne (by norm_num : (4 : ℚ) ≠ 0), Point.some.injEq]
    norm_num [slope, addX, addY, negAddY, negY, E0]
  · refine ⟨19 / 27, (E0_nonsingular_iff _ _).mpr (by norm_num), ?_⟩
    rw [hu, E0_T, Point.add_of_X_ne (by norm_num : (45 : ℚ) ≠ 0), Point.some.injEq]
    norm_num [slope, addX, addY, negAddY, negY, E0]

lemma AtX.signs {Q : E0.Point} {U V : ℚ} (hx : AtX Q U) (h : E0.Nonsingular U V) :
    Point.some U V h = Q ∨ Point.some U V h = -Q := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact Point.X_eq_iff.mp rfl

/-- The five abscissas in reduced rational form. -/
lemma Candidate.rational {a B : ℤ} (h : Candidate a B) :
    (a : ℚ) / B = 1 ∨ (a : ℚ) / B = 4 ∨ (a : ℚ) / B = 5 ∨
    (a : ℚ) / B = 5 / 4 ∨ (a : ℚ) / B = 1 / 9 := by
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

lemma points_of_candidate {a B : ℤ} (hcand : Candidate a B)
    {U V : ℚ} (h : E0.Nonsingular U V) (hu : U = (a : ℚ) / B) :
    let Q := Point.some U V h
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧
      (Q = k • E0_P ∨ Q = -(k • E0_P) ∨ Q = k • E0_P + E0_T ∨ Q = -(k • E0_P) + E0_T) := by
  intro Q
  have hx := hcand.rational
  rw [← hu] at hx
  have hT : -E0_T = E0_T := by
    rw [E0_T, Point.neg_some, Point.some.injEq]
    norm_num [E0, negY]
  obtain ⟨h1,h2,h5,h54,h19⟩ := saturation_witnesses
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · refine ⟨1, by decide, by decide, Or.inr (Or.inr ?_)⟩
    simpa only [one_smul, neg_add, hT] using h1.signs h
  · refine ⟨2, by decide, by decide, ?_⟩
    exact (h2.signs h).imp_right Or.inl
  · refine ⟨1, by decide, by decide, ?_⟩
    rw [one_smul]
    exact (h5.signs h).imp_right Or.inl
  · refine ⟨2, by decide, by decide, Or.inr (Or.inr ?_)⟩
    simpa only [neg_add, hT] using h54.signs h
  · refine ⟨3, by decide, by decide, Or.inr (Or.inr ?_)⟩
    simpa only [neg_add, hT] using h19.signs h

/-- The bounded-height candidates lie in the stated small orbits up to sign and 2-torsion. -/
theorem saturation_points {a b : ℤ} (ha : 1 ≤ a) (ha' : a ≤ 12) (hb : 1 ≤ b ^ 2)
    (hb' : b ^ 2 ≤ 12) (hc : Int.gcd a b = 1)
    (hsq : IsSquare (a * (a ^ 2 - 5 * a * b ^ 2 + 5 * b ^ 4)))
    {U V : ℚ} (h : E0.Nonsingular U V) (hu : U = (a : ℚ) / b ^ 2) :
    let Q := Point.some U V h
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧
      (Q = k • E0_P ∨ Q = -(k • E0_P) ∨ Q = k • E0_P + E0_T ∨ Q = -(k • E0_P) + E0_T) := by
  exact points_of_candidate ((saturation_list ha ha' hb hb' hc).mp hsq) h (by simpa using hu)

/-! ## General rational denominator

For U = a/B in lowest terms, V² = U³ − 5U² + 5U implies that
aB(a² − 5aB + 5B²) = (B² V)². Testing this integer over the full box
avoids needing a separate lemma on square denominators.
-/

set_option maxHeartbeats 1000000 in
private lemma denominator_search : ∀ i j : Fin 13,
    let a := (i.val : ℤ)
    let B := (j.val : ℤ)
    let t := value a B * B
    1 ≤ a → 1 ≤ B → Int.gcd a B = 1 → 0 ≤ t →
      t.natAbs.sqrt ^ 2 = t.natAbs → Candidate a B := by
  decide +kernel

theorem small_height_points {U V : ℚ} (h : E0.Nonsingular U V) (hu : U ≠ 0)
    (hh : ratHeight U ≤ 12) :
    let Q := Point.some U V h
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧
      (Q = k • E0_P ∨ Q = -(k • E0_P) ∨ Q = k • E0_P + E0_T ∨ Q = -(k • E0_P) + E0_T) := by
  have he := (E0_nonsingular_iff _ _).mp h
  have hu' : 0 < U := by
    by_contra! hneg
    have hU : U < 0 := lt_of_le_of_ne hneg hu
    have hc : U ^ 3 < 0 := by
      rw [pow_succ]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hu) hU
    nlinarith only [he, hU, hc, sq_nonneg V, sq_nonneg U]
  have hN : 0 < U.num := by
    have hq : (0 : ℚ) < U.num := by
      rw [← U.num_div_den] at hu'
      exact (div_pos_iff_of_pos_right (by positivity : (0 : ℚ) < U.den)).mp hu'
    exact_mod_cast hq
  have hD := U.den_pos
  obtain ⟨hnum, hden⟩ := max_le_iff.mp hh
  let a : ℤ := U.num
  let B : ℤ := U.den
  have hB : 0 < B := by dsimp [B]; exact_mod_cast hD
  have hUeq : U = (a : ℚ) / B := by simpa [a, B] using U.num_div_den.symm
  have hcop : Int.gcd a B = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
    exact U.reduced
  have hs : IsSquare (value a B * B) := by
    rw [← Rat.isSquare_intCast_iff, isSquare_iff_exists_sq]
    refine ⟨(B : ℚ) ^ 2 * V, ?_⟩
    unfold value
    push_cast
    rw [mul_pow, he, hUeq]
    field_simp
  have hs0 : 0 ≤ value a B * B := by
    obtain ⟨u, hmul⟩ := hs
    rw [hmul]
    exact mul_self_nonneg u
  have hsearch := denominator_search ⟨U.num.natAbs, by omega⟩ ⟨U.den, by omega⟩
  dsimp only at hsearch
  rw [show (U.num.natAbs : ℤ) = a by dsimp [a]; omega] at hsearch
  exact points_of_candidate
    (hsearch (by dsimp [a]; omega) (by omega) hcop hs0 (sqrt_sq hs)) h hUeq

end CyclotomicForms.Quintic
