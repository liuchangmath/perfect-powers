import CyclotomicForms.Section10.PurePacked
import CyclotomicForms.Section10.PureVector

/-! The 1500 × 1350 sum table is accessed without expanding a nested CRT.
Each of the two arrays is checked against the corresponding weighted sum. -/
namespace CyclotomicForms.Section10.PureCRT

def modulus : ℕ := 514167124744576676312776965
def word (pack i : ℕ) : ℕ := (pack >>> (104*i)) % 20282409603651670423947251286016

def slope (k : ℕ) : ℕ := word leftData (k%1500) + word rightData (k/1500)

def checks : List ℕ := [661,421,401,349]

def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, i, s =>
    shortCheck modulus 50000000000000 4550000000000 checks (slope i) (s%281474976710656) &&
      scan n (i+1) (s >>> 48)

def Clear (lo hi : ℕ) : Prop :=
  ∀ (i : ℕ), lo ≤ i → i < hi → ∀ a b : ℤ,
  |a| ≤ 50000000000000 → |b| ≤ 4550000000000 → b ≠ 0 → (∀ p ∈ checks, Pass a b p) →
    a * (slope i : ℤ) ≡ b [ZMOD (modulus:ℤ)] → False

theorem checked {len i s : ℕ} (h : scan len i s = true) : Clear i (i + len) := by
  induction len generalizing i s with
  | zero => intro j hl hu; omega
  | succ n ih =>
    intro j hl hu a b ha hb hb0 hp ht
    rw [scan, Bool.and_eq_true] at h
    by_cases he : i = j
    · subst j
      exact shortCheck_sound (A := 50000000000000) (B := 4550000000000) ha hb hb0 hp ht h.1
    exact ih h.2 j (by omega) (by omega) a b ha hb hb0 hp ht

theorem Clear.join {lo mid hi : ℕ} (l : Clear lo mid) (r : Clear mid hi) : Clear lo hi := by
  intro i hl hu
  rcases lt_or_ge i mid with h | h
  · exact l i hl h
  · exact r i h hu

end CyclotomicForms.Section10.PureCRT
