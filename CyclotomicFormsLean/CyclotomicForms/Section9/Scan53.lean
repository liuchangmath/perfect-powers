import CyclotomicForms.Section9.CheckBase

/-! All prime powers in the height range for q = 53. No external evaluator is trusted. -/
namespace CyclotomicForms.Section9

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan53 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 53) (hy : |y| < x)
    (hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71) : False := by
  rcases hz with hz | hz | hz | hz | hz
  · exact base_certificate (ℓ := 11) (k := 1) (u := 12143602183393147518789533719319213468592657332660053728) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 31) (k := 1) (u := 6411528739859077528048925789128947028935302202353347438479576594119929470262055) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 41) (k := 1) (u := 6731320771680325980533590000131705022903992949573908548128276665478233836987393515336) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 61) (k := 1) (u := 39692804132143818799085744448971819569507224922010229916516378048650013138823268359822808520483) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 71) (k := 1) (u := 62673444228057069221136003642732048069145832332996528112008981358457439022576975700364404396720031) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end CyclotomicForms.Section9
