import CyclotomicForms.Section9.CheckBase

/-! All prime powers in the height range for q = 61. No external evaluator is trusted. -/
namespace CyclotomicForms.Section9

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan61 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 61) (hy : |y| < x)
    (hz : |z| = 11) : False := by
  · exact base_certificate (ℓ := 11) (k := 1) (u := 2144426210217840852957774918965698215662983405709611702042581062) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end CyclotomicForms.Section9
