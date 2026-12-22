import CyclotomicForms.Section7.Fourth

/-!
# §7. Numerator obstructions for the sixth and tenth powers

For each of the 54 rational points we test four possible forms of
the absolute reduced numerator. For each form it suffices to find
one positive modulus for which no residue can give that numerator.
-/
namespace CyclotomicForms.Fourth

private def blocked (u c q : ℕ) (mods : List ℕ) : Bool :=
  mods.any fun n => decide (0 < n ∧ ∀ i : Fin n, u % n ≠ c * i.val ^ q % n)

private theorem blocked_spec {u c q : ℕ} {mods : List ℕ}
    (h : blocked u c q mods = true) (t : ℕ) : u ≠ c * t ^ q := by
  obtain ⟨n, _, hn⟩ := List.any_eq_true.mp h
  obtain ⟨hp, he⟩ := of_decide_eq_true hn
  intro hut
  rw [hut] at he
  exact he ⟨t % n, Nat.mod_lt t hp⟩ (((Nat.mod_modEq t n).pow q).mul_left c).symm

private def tests (a : ℚ × ℚ) : Bool :=
  let u := (ordinate a).num.natAbs
  blocked u 1 3 [7,8,9,37] &&
  blocked u 4 3 [2,7,9,13,19] &&
  blocked u 1 5 [8,11,25,61,71] &&
  blocked u 4 5 [2,11,41,31,131]

private def scan : ℕ → ℚ × ℚ → Bool
  | 0, _ => true
  | k + 1, a => tests a && scan k (step a)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
private theorem verified_even : scan 54 seed = true := by decide +kernel

private theorem scan_spec {n : ℕ} {a : ℚ × ℚ} (h : scan n a = true)
    (j : ℕ) (hj : j < n) : tests (step^[j] a) = true := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    cases j with
    | zero => exact h.1
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact ih h.2 j (by omega)

/-- For 2 ≤ m ≤ 55, the numerator excludes cubes and fifth powers,
including the alternative factor of four in each case. -/
theorem even_table (m : ℕ) (hm : 2 ≤ m) (hu : m ≤ 55) (t : ℕ) :
    let u := (ordinate (coords (m • E0_P))).num.natAbs
    u ≠ t^3 ∧ u ≠ 4*t^3 ∧ u ≠ t^5 ∧ u ≠ 4*t^5 := by
  have hk : m - 2 < 54 := by omega
  have hc := multiple_coords hk
  rw [Nat.sub_add_cancel hm] at hc
  rw [hc]
  have ht := scan_spec verified_even _ hk
  simp only [tests, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨h3, h43⟩, h5⟩, h45⟩ := ht
  exact ⟨by simpa only [one_mul] using blocked_spec h3 t, blocked_spec h43 t,
    by simpa only [one_mul] using blocked_spec h5 t, blocked_spec h45 t⟩

end CyclotomicForms.Fourth
