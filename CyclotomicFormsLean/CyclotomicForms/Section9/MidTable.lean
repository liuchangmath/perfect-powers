import CyclotomicForms.Section9.MidPrime
import CyclotomicForms.Section9.PairCert

/-! A complete base interval, using either one or two prime powers. -/
namespace CyclotomicForms.Section9.MidTable

inductive Entry
| bad (p : ℕ)
| pair (p m r k : ℕ) (B u v c : ℤ) (ws : List (ℤ × ℤ))
| test (p m : ℕ) (B u : ℤ) (a b c d : ℤ × ℤ)

def valid (q : ℕ) (b : ℤ) : Entry → Bool
  | .bad p => decide (p.Prime ∧ (p:ℤ) ∣ b ∧ ¬ p ≡ 1 [MOD 10])
  | .pair p m r k B u v c ws =>
      smallPrime p && smallPrime r && pairOK b q p m r k B u v c ws
  | .test p m B u a b' c d =>
      smallPrime p && decide (0 ≤ B ∧ B^4 ≤ 10*b^q ∧ 10*b^q < (B+1)^4 ∧ p ≠ 5 ∧ 0 < m ∧ (p:ℤ) ∣ b ∧ (p:ℤ)^m ∣ b^q ∧
        u^5 ≡ 1 [ZMOD (p:ℤ)^m] ∧ ¬ (p:ℤ) ∣ u - 1) &&
      shortFour ((p:ℤ)^m) B u a b' c d

def scan (q : ℕ) (i : ℕ) : List Entry → Bool
  | [] => true
  | e :: es => valid q (10*(i:ℤ)+1) e && scan q (i+1) es

variable {q ε : ℕ} {x y z : ℤ} 

theorem sound (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|)
    {e : Entry} (h : valid q |z| e = true) : False := by
  cases e with
  | pair p m r k B u v c ws =>
    simp only [valid, Bool.and_eq_true] at h
    exact reject_pair hs hn (smallPrime_sound h.1.1) (smallPrime_sound h.1.2) h.2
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
    exact reject_at_power hs hn (smallPrime_sound hp) h5 hm hd hM hu hu' hc

theorem interval (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) {k : ℕ}
    (he : |z| = 10*(k:ℤ)+1) {i : ℕ} {es : List Entry}
    (h : scan q i es = true) (hl : i ≤ k) (hu : k < i + es.length) : False := by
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

def Clear (q i j : ℕ) : Prop :=
  ∀ (x y z : ℤ) (ε k : ℕ), IsSolution 5 x y z ε q → |x| ≠ |y| →
    |z| = 10*(k:ℤ)+1 → i ≤ k → k < j → False

theorem checked {es : List Entry} {i j : ℕ} (h : scan q i es = true)
    (hj : i + es.length = j) : Clear q i j := by
  subst j
  intro x y z ε k hs hn he hl hu
  exact interval hs hn he h hl hu

theorem Clear.join {i j l : ℕ} (h₁ : Clear q i j) (h₂ : Clear q j l) : Clear q i l := by
  intro x y z ε k hs hn he hl hu
  rcases lt_or_ge k j with h|h
  · exact h₁ x y z ε k hs hn he hl h
  · exact h₂ x y z ε k hs hn he h hu

theorem Clear.exclude {L : ℕ} (h : Clear q 1 L) (hs : IsSolution 5 x y z ε q)
    (hn : |x| ≠ |y|) (hl : 11 ≤ |z|) (hu : |z| ≤ (10:ℤ)*L) : False := by
  obtain ⟨k,he,hk,hk'⟩ := FastTable.grid hs hl hu
  exact h x y z ε k hs hn he hk hk'

end CyclotomicForms.Section9.MidTable
