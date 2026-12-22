import CyclotomicForms.Section6.NinthNormDefs
import CyclotomicForms.Section6.NinthDescent

namespace CyclotomicForms.Section6.NinthNorm

def axis (ε : ℕ) (k : ℤ) : Prop := (ε = 0 ∧ k = 0) ∨ (ε = 1 ∧ k = -4)
def plus (ε : ℕ) (k : ℤ) : Prop := (ε = 0 ∧ k = 1) ∨ (ε = 1 ∧ k = -3)
def minus (ε : ℕ) (k : ℤ) : Prop := (ε = 0 ∧ k = 4) ∨ (ε = 1 ∧ k = 0)

instance (ε k) : Decidable (axis ε k) := by unfold axis; infer_instance
instance (ε k) : Decidable (plus ε k) := by unfold plus; infer_instance
instance (ε k) : Decidable (minus ε k) := by unfold minus; infer_instance

end CyclotomicForms.Section6.NinthNorm
