import CyclotomicForms.Squares.Global17
import CyclotomicForms.Squares.LocalMixed
import CyclotomicForms.Squares.UnitsMixed

namespace CyclotomicForms.SquareDescent
open NumberField SquareField

local notation "T" => (t 17 (by decide))
local notation "R" => 𝓞 (K 17)
local notation "ι" => algebraMap (𝓞 (K 17)) (K 17)
local notation "a₀" => (4*(alpha17 T)^2-1)
local notation "b₀" => (4*(beta17 T)^2-1)
local notation "X₀" => ((1+2*alpha17 T)*(1+2*beta17 T))
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

set_option maxHeartbeats 2400000
variable [DecidableEq (K 17)]
open Squares.Units

omit [DecidableEq (K 17)] in
private theorem diff17 : a₀*(a₀-b₀) = 4*(a₀*((alpha17 T)^2-(beta17 T)^2)) := by ring

theorem check_first : Check17 (qMinus T) (qPlus T) true := by
  intro k ik f v hk hr h2 hc ht L hA hB S hn u w z r h0 h1 hU hW hs
  obtain ⟨he,hκ⟩ := mixed_first (u := u) (v := w) hU hW hs
  exact L.mixed (t := T) (e := eFirst T) (κ := kFirst T)
    f hk hr h2 hc (.inl ⟨by simpa using ht,rfl,rfl⟩) hA hB hn h0 h1 hU he diff17 hκ

theorem check_second : Check17 (qPlus T) (qMinus T) false := by
  intro k ik f v hk hr h2 hc ht L hA hB S hn u w z r h0 h1 hU hW hs
  obtain ⟨he,hκ⟩ := mixed_second (u := u) (v := w) hU hW hs
  exact L.mixed (t := T) (e := eSecond T) (κ := kSecond T)
    f hk hr h2 hc (.inr ⟨by simpa using ht,rfl,rfl⟩) hA hB hn h0 h1 hU he diff17 hκ

omit [DecidableEq (K 17)] in
theorem combined17 [IsPrincipalIdealRing (𝓞 (K 17))] : ∀ ε, Ready 17 ε := by
  classical
  exact split17 check_first check_second

end CyclotomicForms.SquareDescent
