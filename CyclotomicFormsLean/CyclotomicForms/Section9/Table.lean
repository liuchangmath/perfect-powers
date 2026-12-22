import CyclotomicForms.Defs

/-! # Strict upper bounds for log X in the eight rows of §9 -/

namespace CyclotomicForms.Section9

noncomputable def logCap (q : ℕ) : ℝ :=
  if 61 ≤ q then 39.65 else if 31 ≤ q then 40.26 else
  if 23 ≤ q then 40.95 else if 17 ≤ q then 42.30 else
  if 13 ≤ q then 44.61 else if 11 ≤ q then 47.04 else
  if 7 ≤ q then 64.58 else 145.52

end CyclotomicForms.Section9
