import CyclotomicForms.Section9.CheckBase

/-! All prime powers in the height range for q = 41. No external evaluator is trusted. -/
namespace CyclotomicForms.Section9

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan41 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 41) (hy : |y| < x)
    (hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71) : False := by
  rcases hz with hz | hz | hz | hz | hz
  · exact base_certificate (ℓ := 11) (k := 1) (u := 1253723826881102083758775917402308472190658) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 31) (k := 1) (u := 7015947133231321633949078658837492019021834638375954920959688) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 41) (k := 1) (u := 1271292034601709710140989212573516159139465906721823581607711924081) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 61) (k := 1) (u := 13940373507737090598994774412747889269946001026517333344012729810204623116) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 71) (k := 1) (u := 2385157521360729499308375870078120133406637131607413827961779529118352235073) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end CyclotomicForms.Section9
