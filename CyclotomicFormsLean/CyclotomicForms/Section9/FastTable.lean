import CyclotomicForms.Section9.ShortCert

/-! Interval certificates for the quintic base. A position is either
eliminated by a prime divisor, eliminated by four short vectors,
or included in the explicit list checked by a second certificate. -/
namespace CyclotomicForms.Section9
namespace FastTable

inductive Entry
| bad (p : ℕ)
| keep
| test (p m : ℕ) (B u : ℤ) (a b c d : ℤ × ℤ)

/-- In the table all candidate primes are below 155². For the large
ones a single gcd with 155! suffices. -/
private def smallPrime (p : ℕ) : Bool :=
  if p ≤ 155 then decide p.Prime else
    decide (p ≤ 24000 ∧ Nat.gcd p 4789142901463393876335775239063022722176295591337767174070096339929153381622433264146569329274347655956110484372311586936020749175429076661003216274382475477806479918110524333880196139452687559896255940215628508414806740389616633144934400000000000000000000000000000000000000 = 1)

private theorem smallPrime_sound {p : ℕ} (h : smallPrime p = true) : p.Prime := by
  unfold smallPrime at h
  split at h
  · exact of_decide_eq_true h
  rename_i hp
  obtain ⟨hl,hg⟩ := of_decide_eq_true h
  by_contra hn
  have hm := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hs : p.minFac ≤ 155 := by nlinarith
  have hd : p.minFac ∣ Nat.factorial 155 := Nat.dvd_factorial (Nat.minFac_pos p) hs
  rw [show Nat.factorial 155 = 4789142901463393876335775239063022722176295591337767174070096339929153381622433264146569329274347655956110484372311586936020749175429076661003216274382475477806479918110524333880196139452687559896255940215628508414806740389616633144934400000000000000000000000000000000000000 by decide +kernel] at hd
  have hu := Nat.dvd_gcd (Nat.minFac_dvd p) hd
  rw [hg] at hu
  exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hu)

def valid (q : ℕ) (rest : List ℤ) (b : ℤ) : Entry → Bool
  | .bad p => decide (p.Prime ∧ (p:ℤ) ∣ b ∧ ¬ p ≡ 1 [MOD 10])
  | .keep => decide (b ∈ rest)
  | .test p m B u a b' c d =>
      smallPrime p && decide (0 ≤ B ∧ B^4 ≤ 10*b^q ∧ 10*b^q < (B+1)^4 ∧ p ≠ 5 ∧ 0 < m ∧ (p:ℤ) ∣ b ∧ (p:ℤ)^m ∣ b^q ∧
        u^5 ≡ 1 [ZMOD (p:ℤ)^m] ∧ ¬ (p:ℤ) ∣ u - 1) &&
      shortFour ((p:ℤ)^m) B u a b' c d

def scan (q : ℕ) (rest : List ℤ) (i : ℕ) : List Entry → Bool
  | [] => true
  | e :: es => valid q rest (10*(i:ℤ)+1) e && scan q rest (i+1) es

variable {q ε : ℕ} {x y z : ℤ} {rest : List ℤ}

theorem sound (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|)
    {e : Entry} (h : valid q rest |z| e = true) : |z| ∈ rest := by
  cases e with
  | keep => simpa [valid] using h
  | bad p =>
    simp only [valid, decide_eq_true_eq] at h
    exact (h.2.2 (hs.prime_factor_modEq_one h.1 ((dvd_abs _ _).mp h.2.1))).elim
  | test p m B u a b c d =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, hb,hl,hr,h5,hm,hd,hM,hu,hu'⟩,hc⟩ := h
    have hz : 0 ≤ |z| ^ q := by positivity
    have h1 := (le_radius hz hb).mpr hl
    have h2 : ¬ B+1 ≤ radius (|z|^q) := mt (le_radius hz (by omega : 0 ≤ B+1)).mp (not_le.mpr hr)
    rw [show B = radius (|z|^q) by omega] at hc
    exact (reject_at_power hs hn (smallPrime_sound hp) h5 hm hd hM hu hu' hc).elim

theorem interval (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) {k : ℕ}
    (he : |z| = 10*(k:ℤ)+1) {i : ℕ} {es : List Entry}
    (h : scan q rest i es = true) (hl : i ≤ k) (hu : k < i + es.length) : |z| ∈ rest := by
  induction es generalizing i with
  | nil => simp at hu; omega
  | cons e es ih =>
    simp only [scan, Bool.and_eq_true] at h
    simp only [List.length_cons] at hu
    by_cases hik : i = k
    · subst i
      apply sound hs hn (e := e)
      rw [he]
      exact h.1
    exact ih h.2 (by omega) (by omega)

theorem grid (hs : IsSolution 5 x y z ε q) {L : ℕ}
    (hl : 11 ≤ |z|) (hu : |z| ≤ (10:ℤ)*L) :
    ∃ k : ℕ, |z| = 10*(k:ℤ)+1 ∧ 1 ≤ k ∧ k < L := by
  have hm : z.natAbs % 10 = 1 := hs.natAbs_modEq_one
  rw [← Int.natCast_natAbs] at hl hu ⊢
  exact ⟨z.natAbs / 10, by omega, by omega, by omega⟩

end FastTable
end CyclotomicForms.Section9
