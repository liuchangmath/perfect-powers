import CyclotomicForms.Section8.SevenSound
import CyclotomicForms.Section8.SevenRun

/-! The seventh powers admit imprimitive solutions. We may toggle one bit
only when its index has an explicit common divisor with X. All other
positions of the row are still screened. -/
namespace CyclotomicForms.Section8.SevenMask
open Section3.Packed

def primitiveRow (ms : List Mask) (X : ℕ) : Prop :=
  rowOK ms X = true ∨ ∃ t : ℕ, X.gcd t ≠ 1 ∧
    both X ms ((2^X-1) ^^^ (2^t)) ((2^X-1) ^^^ (2^t)) = true

def PrimitiveRows (ms : List Mask) (a b : ℕ) : Prop :=
  ∀ X, a ≤ X → X < b → primitiveRow ms X

theorem plain {ms : List Mask} {a b : ℕ}
    (h : allBelow (b-a) (fun i => rowOK ms (a+i)) = true) : PrimitiveRows ms a b :=
  fun X h₁ h₂ => Or.inl (run_rows h X h₁ h₂)

theorem exceptionRow {ms : List Mask} {a : ℕ} (t : ℕ)
    (h : a.gcd t ≠ 1)
    (ht : both a ms ((2^a-1) ^^^ (2^t)) ((2^a-1) ^^^ (2^t)) = true) :
    PrimitiveRows ms a (a+1) := by
  intro X h1 h2
  have : X = a := by omega
  subst X
  exact .inr ⟨t,h,ht⟩

theorem PrimitiveRows.join {ms : List Mask} {a b c : ℕ}
    (ha : PrimitiveRows ms a b) (hb : PrimitiveRows ms b c) : PrimitiveRows ms a c := by
  intro X h₁ h₂
  rcases lt_or_ge X b with h|h
  · exact ha X h₁ h
  · exact hb X h h₂

theorem primitive_impossible {q c y X : ℕ} {x w : ℤ} {ms : List Mask}
    (hc : ms.all (Mask.check q c) = true)
    (he : (x^7 + (y:ℤ)^7)*((x+y)*c)^(q-1) = w^q) (hx : x = X ∨ x = -(X:ℤ))
    (hy : 0 < y) (hxy : y < X) (hu : X < 330000) (hg : X.gcd y = 1)
    (hrow : primitiveRow ms X) : False := by
  rcases hrow with h|⟨t,ht,ht'⟩
  · exact impossible hc he hx hy hxy hu h
  have hne : t ≠ y := by rintro rfl; contradiction
  have hv : ((2^X-1 : ℕ) ^^^ (2^t)).testBit y = true := by
    simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hxy, Nat.testBit_two_pow, hne, Ne.symm hne]
  exact both_impossible hc he hy (hxy.trans hu) (hx.imp (fun h => ⟨h,hv⟩) (fun h => ⟨h,hv⟩)) ht'

end CyclotomicForms.Section8.SevenMask
