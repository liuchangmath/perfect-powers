import CyclotomicForms.Section8.SevenTable

/-! Concatenation of adjacent blocks of rows, with no gaps or overlaps. -/
namespace CyclotomicForms.Section8.SevenMask
open Section3.Packed

def Rows (ms : List Mask) (a b : ℕ) : Prop :=
  ∀ X, a ≤ X → X < b → rowOK ms X = true

theorem run_rows {ms : List Mask} {a b : ℕ}
    (h : allBelow (b-a) (fun i => rowOK ms (a+i)) = true) : Rows ms a b := by
  intro X h1 h2
  have hv := at_index h (i := X-a) (by omega)
  simpa only [show a+(X-a) = X by omega] using hv

theorem Rows.join {ms : List Mask} {a b c : ℕ}
    (ha : Rows ms a b) (hb : Rows ms b c) : Rows ms a c := by
  intro X h₁ h₂
  rcases lt_or_ge X b with h|h
  · exact ha X h₁ h
  · exact hb X h h₂

end CyclotomicForms.Section8.SevenMask
