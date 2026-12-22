import CyclotomicForms.Section11.SevenIndex
import CyclotomicForms.Section11.SevenVector

/-! Blocks of 32-bit signed-vector certificates. The block interval and
each slope are reconstructed by Lean independently of the producer. -/
namespace CyclotomicForms.Section11.SevenNorm

structure Sieve where
  M : ℕ
  A : ℕ
  B : ℕ
  weights : List (ℕ × ℕ)
  aux : List ℕ

namespace Sieve

def scan (c : Sieve) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, i, s =>
    shortCheck c.M c.A c.B c.aux (indexSum c.weights i) (s%4294967296) &&
      scan c n (i+1) (s >>> 32)

def Clear (c : Sieve) (lo hi : ℕ) : Prop :=
  ∀ (i : ℕ), lo ≤ i → i < hi → ∀ a b : ℤ,
  |a| ≤ (c.A:ℤ) → |b| ≤ (c.B:ℤ) → b ≠ 0 → (∀ p ∈ c.aux, Pass a b p) →
    a * (indexSum c.weights i : ℤ) ≡ b [ZMOD (c.M:ℤ)] → False

theorem checked {c : Sieve} {len i s : ℕ} (h : scan c len i s = true) :
    Clear c i (i + len) := by
  induction len generalizing i s with
  | zero => intro j hl hu; omega
  | succ n ih =>
    intro j hl hu a b ha hb hb0 hp ht
    rw [scan, Bool.and_eq_true] at h
    by_cases he : i = j
    · subst j
      exact shortCheck_sound ha hb hb0 hp ht h.1
    exact ih h.2 j (by omega) (by omega) a b ha hb hb0 hp ht

theorem join {c : Sieve} {lo mid hi : ℕ} (l : Clear c lo mid)
    (r : Clear c mid hi) : Clear c lo hi := by
  intro i hl hu
  rcases lt_or_ge i mid with h | h
  · exact l i hl h
  · exact r i h hu

end Sieve
end CyclotomicForms.Section11.SevenNorm
