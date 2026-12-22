import CyclotomicForms.Section9.CheckBase

/-! All prime powers in the height range for q = 37. No external evaluator is trusted. -/
namespace CyclotomicForms.Section9

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan37 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 37) (hy : |y| < x)
    (hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71) : False := by
  rcases hz with hz | hz | hz | hz | hz
  · exact base_certificate (ℓ := 11) (k := 1) (u := 338281995327791072764149223269788215552) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 31) (k := 1) (u := 11663062387333979554030950981262315553478743579072100258) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 41) (k := 1) (u := 470674390544904032496285992717459547530439641259809034923155) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 61) (k := 1) (u := 627907047501711373660284467571262229603704494367871241113094399536) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 71) (k := 1) (u := 115155308482374432019878496793444778270651916690827257555670823877843) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end CyclotomicForms.Section9
