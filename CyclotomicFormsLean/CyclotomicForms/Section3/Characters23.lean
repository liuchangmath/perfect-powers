import CyclotomicForms.Section3.RealSplit23

namespace CyclotomicForms.Section3.Characters23

private def squares (ℓ : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => squares ℓ n ||| (1 <<< ((n*n) % ℓ))

private def test (ℓ g ε s i : ℕ) : ℕ :=
  let t := (g^i + g^(23-i)) % ℓ
  ((s*s + t*s + 1) * (ℓ + 2 - t)^ε) % ℓ

private def passes (ℓ g ε s : ℕ) : Bool :=
  Packed.allBelow 11 fun i => (squares ℓ ℓ).testBit (test ℓ g ε s (i+1))

private def checks (ℓ g ε : ℕ) : Bool :=
  Packed.allBelow ℓ fun s => !(passes ℓ g ε s) || decide (s = 0 ∨ s = 1 ∨ s+1 = ℓ)

private theorem in_squares {ℓ n a : ℕ} (ha : a < n) :
    (squares ℓ n).testBit (a*a % ℓ) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [squares, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl | h
    · right
      simp [Nat.testBit_shiftLeft]
    · exact .inl (ih h)

private theorem square_bit {ℓ : ℕ} [NeZero ℓ] {u : ZMod ℓ} (h : IsSquare u) :
    (squares ℓ ℓ).testBit u.val = true := by
  obtain ⟨a,rfl⟩ := h
  rw [ZMod.val_mul]
  exact in_squares (ZMod.val_lt a)

private theorem all_checked {n : ℕ} {f : ℕ → Bool} (h : ∀ i < n, f i = true) :
    Packed.allBelow n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Packed.allBelow, Bool.and_eq_true]
    exact ⟨h n (by omega), ih fun i hi => h i (by omega)⟩

private theorem val_test {ℓ : ℕ} [NeZero ℓ] (g ε i : ℕ) (s : ZMod ℓ) :
    let t := (g : ZMod ℓ)^i + (g : ZMod ℓ)^(23-i)
    test ℓ g ε s.val i = ((s^2 + t*s + 1) * (2-t)^ε).val := by
  have ht : (g^i + g^(23-i)) % ℓ ≤ ℓ + 2 :=
    (Nat.mod_lt _ (NeZero.pos ℓ)).le.trans (by omega)
  unfold test
  dsimp only
  rw [← ZMod.val_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub ht, Nat.cast_add ℓ 2,
    ZMod.natCast_self, zero_add, Nat.cast_ofNat, ZMod.natCast_mod]
  push_cast
  simp only [ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_add, Nat.cast_pow, sq]

private theorem slope_passes {ℓ g ε : ℕ} [Fact ℓ.Prime] {x y : ℤ}
    (hs : RealSquares ℓ g x y ε) (hy : (y : ZMod ℓ) ≠ 0) :
    passes ℓ g ε ((x : ZMod ℓ) / y).val = true := by
  apply all_checked
  intro j hj
  rw [val_test]
  apply square_bit
  obtain ⟨b,hb⟩ := hs (j+1) (by omega) (by omega)
  refine ⟨b/y, ?_⟩
  field_simp
  linear_combination hb

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checked : pairs.all (fun p => checks p.1 p.2 0 && checks p.1 p.2 1) = true := by
  decide +kernel

private theorem get_slope {ℓ g ε s : ℕ} (hp : (ℓ,g) ∈ pairs)
    (he : ε = 0 ∨ ε = 1) (hs : s < ℓ) (ha : passes ℓ g ε s = true) :
    s = 0 ∨ s = 1 ∨ s+1 = ℓ := by
  have ht := List.all_eq_true.mp checked (ℓ,g) hp
  rw [Bool.and_eq_true] at ht
  have hc : checks ℓ g ε = true := by
    rcases he with rfl | rfl
    · exact ht.1
    · exact ht.2
  have h := Packed.at_index hc hs
  simpa [ha] using h

theorem slope_dvd {ℓ g ε : ℕ} {x y : ℤ} (hp : (ℓ,g) ∈ pairs) (he : ε = 0 ∨ ε = 1)
    (hs : RealSquares ℓ g x y ε) : (ℓ : ℤ) ∣ x*y*(x^2-y^2) := by
  let : Fact ℓ.Prime := ⟨(prime_root hp).1⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp
  push_cast
  by_cases hy : (y : ZMod ℓ) = 0
  · simp [hy]
  have h := get_slope hp he (ZMod.val_lt _) (slope_passes hs hy)
  rcases h with h | h | h
  · have heq := congrArg (Nat.cast : ℕ → ZMod ℓ) h
    rw [ZMod.natCast_zmod_val, Nat.cast_zero, div_eq_zero_iff] at heq
    simp [heq.resolve_right hy]
  · have heq := congrArg (Nat.cast : ℕ → ZMod ℓ) h
    rw [ZMod.natCast_zmod_val, Nat.cast_one, div_eq_iff hy, one_mul] at heq
    simp [heq]
  · have heq := congrArg (Nat.cast : ℕ → ZMod ℓ) h
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, ZMod.natCast_self,
      ← eq_neg_iff_add_eq_zero, div_eq_iff hy, neg_one_mul] at heq
    simp [heq]

end CyclotomicForms.Section3.Characters23

