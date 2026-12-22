import CyclotomicForms.Section9.MidTable

/-!
# §9. Packed finite certificates for exponent 11

The stream is read from its least significant end. Each entry has a
two-bit tag. The absolute value of a witness denominator is enough:
recover a second coordinate by rounding and check the resulting
pair by the usual short-vector predicate. A wrong rounding or a
truncated stream cannot bypass the arithmetic checks.
-/

namespace CyclotomicForms.Section9.Packed11
open MidTable

/-- Product of the primes up to 4664. Only its gcd tests below matter. -/
private def primorial : ℕ :=
  0x1d4fb20542ff765b4f26e258a4b77ebd4c7a8fe3492b70dc9906d256f0f93e50a9620b4138345bb28f138c71970970808d71a440bc0ab19efb353df04082b99a2bcbb8aab1bc18dd498fdd8d84087417bc5fce7e4dc23742792d59282c8ac37b540807bbf5cad12919d01a3b8e667506fc135b5f0c50232d6a3e1dacdd4512603a35aa8097627a9e07ed35f578b0be526185229bcab848f47513673f26ba9af96a1a20aeea3365704fd2e46eceb9a6f8bdba54b4b504f8145a3f3e19da89b079d2c092eb0b3aef2399e1914005abbd9239314f89653f0d16ae5ea232e58c565a5486c6db55ccc71726152354dde5a1c75c6da95b40f91491e9f5cdbe4b334e652dab84259d2a6416c272cd778b8779459c289c03e02f8385c21f504bcc3ca70a03579f0336bd686e5c80c35edf07e5a047bbe46d39f8c001ac3f96dc917bf0c695570fb4fd123e4cb9316f8c1629ae289921309d300031e753be01616335151e42164628928575a3dd51576f9be20eeaf45cd7377e82d3bdee07dfee21f37bc98c9ae188f7376c0575caf63415136be7f5beaade8d359f3114a065e7d02257582388a3d4f13df2a504fbd252f337502da47e266b862f9d44bc7fa1dac9db8f857ea3cbdc391a74e7b801c9552c6369973a967689c24fbdae910b8efa78c4fe4ec9c4743b48ac42d7b672310527d55a0bed0a814d9f1df0be11d666e62265ea83e970ce3bf7a84748773963aec87f44ddc27eea14e18cb173b9df67f55f28bb3c11749e901639ff1eebd1d46f63e58cf5485f9bc2c8ec38d79702b017f1e042b9bce7baa0f1fda5be1ab6f54d1002e76a70217ba766a1a45bbb8390264fa1c940409c0cf27ea93335b95e2f8870f0587c3ba5a5b7ad15cafe004e670972a7baed8d8f69a3fecd51f08bdc1a75e096f349582f47162242ec863e3416e9d3b896a5aac77e187bae0147d016ffc38d74001ce6da17000b92c313d9c21131d168e6175abb646762896e503abfdc7288f5b9df4abf3c93e85372044541ce55e0a6c4eddb1cdfc3d9fae4142b6b5891727404f64f070976e90311ccb754097fcf764e9b103e7a6d9acbbe7b5a2c6323ca97dee68aa60aa3c147980212f0daec8150f1560ad5802fd949bb2ff1443ca8ce75b925a23ebd448fe78ba8a4652972

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
private theorem small_gcd :
    ∀ i : Fin 88, ∀ j : Fin 53, Nat.gcd (i.val * 53 + j.val + 2) primorial ≠ 1 := by
  decide +kernel

def primeOK (p : ℕ) : Bool :=
  if p ≤ 8 then decide p.Prime
  else if p ≤ 68 then decide (Nat.gcd p 40320 = 1)
  else if p ≤ 4664 then decide (Nat.gcd p 2480035542436830599600990418569171581047399201355367672371710738018221445712183296000000000000000 = 1)
  else decide (p ≤ 21750000 ∧ Nat.gcd p primorial = 1)

private theorem prime_of_gcd {p k : ℕ} (hp : 1 < p) (hpk : p < (k + 1) ^ 2)
    (hg : Nat.gcd p (Nat.factorial k) = 1) : p.Prime := by
  by_contra hn
  have hm := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hs : p.minFac ≤ k := by
    by_contra! hh
    exact (not_le_of_gt hpk) ((Nat.pow_le_pow_left hh 2).trans hm)
  have hd := Nat.dvd_factorial (Nat.minFac_pos p) hs
  have hu := Nat.dvd_gcd (Nat.minFac_dvd p) hd
  rw [hg] at hu
  exact (Nat.minFac_prime hp.ne').ne_one (Nat.eq_one_of_dvd_one hu)

theorem prime_sound {p : ℕ} (h : primeOK p = true) : p.Prime := by
  unfold primeOK at h
  split at h
  · exact of_decide_eq_true h
  split at h
  · apply prime_of_gcd (k := 8) (by omega) (by norm_num; omega)
    rw [show Nat.factorial 8 = 40320 by decide +kernel]
    exact of_decide_eq_true h
  split at h
  · apply prime_of_gcd (k := 68) (by omega) (by norm_num; omega)
    rw [show Nat.factorial 68 = 2480035542436830599600990418569171581047399201355367672371710738018221445712183296000000000000000 by decide +kernel]
    exact of_decide_eq_true h
  rename_i hp
  obtain ⟨hl, hg⟩ := of_decide_eq_true h
  by_contra hn
  have hm := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hs : p.minFac ≤ 4664 := by nlinarith
  have ht := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  have ha := small_gcd ⟨(p.minFac - 2) / 53, by omega⟩ ⟨(p.minFac - 2) % 53, by omega⟩
  dsimp only at ha
  rw [show (p.minFac - 2) / 53 * 53 + (p.minFac - 2) % 53 + 2 = p.minFac by omega] at ha
  apply ha
  apply Nat.eq_one_of_dvd_one
  rw [← hg]
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.minFac_dvd p)) (Nat.gcd_dvd_right _ _)

private def word (s offset width : ℕ) : ℕ :=
  (s >>> offset) &&& (2 ^ width - 1)

private def single (s : ℕ) : Entry :=
  let p := word s 2 25
  let m := 11 * (word s 27 3 + 1)
  let B := word s 30 68
  let u := word s 98 272
  let n := p ^ m
  let w := fun i : ℕ =>
    let d := word s (370 + i * 204) 204
    ((d : ℤ), (((d * u ^ (i + 1) + n / 2) / n : ℕ) : ℤ))
  .test p m B u (w 0) (w 1) (w 2) (w 3)

private def double (s : ℕ) : Entry :=
  let p := word s 2 25
  let m := 11 * (word s 27 3 + 1)
  let r := word s 30 25
  let k := 11 * (word s 55 3 + 1)
  let B := word s 58 68
  let u : ℤ := word s 126 272
  let v : ℤ := word s 398 272
  let c : ℤ := word s 670 272
  let n : ℤ := (p : ℤ) ^ m * (r : ℤ) ^ k
  let ws := List.ofFn fun i : Fin 16 =>
    let d : ℤ := word s (942 + i.val * 204) 204
    let a := u ^ (i.val / 4 + 1) * c + v ^ (i.val % 4 + 1) * (1 - c)
    (d, (d * a + n / 2) / n)
  .pair p m r k B u v c ws

def decode (s : ℕ) : Entry :=
  if s % 4 = 0 then .bad (word s 2 13)
  else if s % 4 = 1 then single s else double s

private def width (s : ℕ) : ℕ :=
  if s % 4 = 0 then 15 else if s % 4 = 1 then 1186 else 4206

def valid (q : ℕ) (b : ℤ) : Entry → Bool
  | .bad p => primeOK p && decide ((p:ℤ) ∣ b ∧ ¬ p ≡ 1 [MOD 10])
  | .pair p m r k B u v c ws =>
      primeOK p && primeOK r && pairOK b q p m r k B u v c ws
  | .test p m B u a b' c d =>
      primeOK p && decide (0 ≤ B ∧ B^4 ≤ 10*b^q ∧ 10*b^q < (B+1)^4 ∧ p ≠ 5 ∧ 0 < m ∧ (p:ℤ) ∣ b ∧ (p:ℤ)^m ∣ b^q ∧
        u^5 ≡ 1 [ZMOD (p:ℤ)^m] ∧ ¬ (p:ℤ) ∣ u - 1) &&
      shortFour ((p:ℤ)^m) B u a b' c d

variable {q ε : ℕ} {x y z : ℤ} 

theorem sound (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|)
    {e : Entry} (h : valid q |z| e = true) : False := by
  cases e with
  | pair p m r k B u v c ws =>
    simp only [valid, Bool.and_eq_true] at h
    exact reject_pair hs hn (prime_sound h.1.1) (prime_sound h.1.2) h.2
  | bad p =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (h.2.2 (hs.prime_factor_modEq_one (prime_sound h.1) ((dvd_abs _ _).mp h.2.1))).elim
  | test p m B u a b c d =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, hb,hl,hr,h5,hm,hd,hM,hu,hu'⟩,hc⟩ := h
    have hz : 0 ≤ |z| ^ q := by positivity
    have h1 := (le_radius hz hb).mpr hl
    have h2 : ¬ B+1 ≤ radius (|z|^q) := mt (le_radius hz (by omega : 0 ≤ B+1)).mp (not_le.mpr hr)
    rw [show B = radius (|z|^q) by omega] at hc
    exact reject_at_power hs hn (prime_sound hp) h5 hm hd hM hu hu' hc

/-- `scan len start stream` checks all positions from `start` through
`start + len - 1`. The length comes from the theorem statement. -/
def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len + 1, i, s =>
    valid 11 (10 * (i : ℤ) + 1) (decode s) && scan len (i + 1) (s >>> width s)

theorem checked {len i s : ℕ} (h : scan len i s = true) : Clear 11 i (i + len) := by
  induction len generalizing i s with
  | zero => intro x y z ε k hs hn he hl hu; omega
  | succ len ih =>
    intro x y z ε k hs hn he hl hu
    rw [scan, Bool.and_eq_true] at h
    by_cases hk : i = k
    · subst k
      apply sound hs hn (e := decode s)
      rw [he]
      exact h.1
    exact ih h.2 x y z ε k hs hn he (by omega) (by omega)

end CyclotomicForms.Section9.Packed11
