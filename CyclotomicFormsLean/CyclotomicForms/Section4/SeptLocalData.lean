import CyclotomicForms.Section6.SevenFilterData

/-! Local square classes for the twisted seventh form.
The coordinates use the integral basis 1, ζ, …, ζ⁵ in the seventh cyclotomic field.
The two vectors are the coordinates of t = ζ + ζ⁻¹ and t² − 2, respectively. -/

namespace CyclotomicForms.Sept.LocalData
open Section6.SevenFilter

def tv : V := ⟨-1, 0, -1, -1, -1, -1⟩
def sv : V := ⟨0, 0, 1, 0, 0, 1⟩

def unitV (i j k : ℕ) : V :=
  ((tv.power j).prod (sv.power k)).scale ((-1)^i)

def target (A C : ℤ) : V := ⟨A+21*C, 0, -14*C, -21*C, -21*C, -14*C⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
/-- For each of the eight units and 64 squares modulo four, check the two
possible left sides, according to the parity of the denominator. -/
theorem table : ∀ (i j k a b c d e f : Fin 2),
    let u : V := ⟨a,b,c,d,e,f⟩
    let v := (unitV i j k).prod (u.prod u)
    (v.a % 4 = 1 ∧ v.b % 4 = 0 ∧ v.c % 4 = 0 ∧
      v.d % 4 = 0 ∧ v.e % 4 = 0 ∧ v.f % 4 = 0 →
      i.val = 0 ∧ j.val = 0 ∧ k.val = 0) ∧
    (v.a % 4 = 3 ∧ v.b % 4 = 0 ∧ v.c % 4 = 2 ∧
      v.d % 4 = 3 ∧ v.e % 4 = 3 ∧ v.f % 4 = 2 →
      i.val = 0 ∧ j.val = 0 ∧ k.val = 1) := by
  decide +kernel

end CyclotomicForms.Sept.LocalData
