import CyclotomicForms.Section9.TwistCap
import CyclotomicForms.Section9.Mid3
import CyclotomicForms.Section9.Mid5
import CyclotomicForms.Section9.Mid7
import CyclotomicForms.Section9.Mid11

/-! Kernel-checked initial intervals for all four outstanding odd
prime exponents at index five. The lower bound includes exponent three
and uses no upper bound on the height. -/
namespace CyclotomicForms.Section9
open MidTable

variable {x y z : ℤ} {ε q : ℕ}

theorem remaining_base_gt (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|)
    (hq : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11) : 100000 < |z| := by
  have h : Clear q 1 10000 := by
    rcases hq with rfl|rfl|rfl|rfl
    · exact clear3
    · exact clear5
    · exact clear7
    · exact clear11
  have hl : 11 ≤ |z| := by simpa using hs.abs_z_lower_bound (by decide) hn
  by_contra! hle
  exact h.exclude hs hn hl (by norm_num; exact hle)

theorem remaining_base_interval (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|)
    (hq : q = 5 ∨ q = 7 ∨ q = 11) : 100000 < |z| ∧ |z| < twistCap q ε :=
  ⟨remaining_base_gt hs hn (.inr hq), below_twistCap hs hn hq⟩

end CyclotomicForms.Section9
