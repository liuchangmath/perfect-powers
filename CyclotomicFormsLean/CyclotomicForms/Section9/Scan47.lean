import CyclotomicForms.Section9.CheckBase

/-! All prime powers in the height range for q = 47. No external evaluator is trusted. -/
namespace CyclotomicForms.Section9

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan47 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 47) (hy : |y| < x)
    (hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71) : False := by
  rcases hz with hz | hz | hz | hz | hz
  · exact base_certificate (ℓ := 11) (k := 1) (u := 7949031854335721550373318558485537307684687592384) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 31) (k := 1) (u := 8390335942749223757448945929030530512870003753514105430641931463544740) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 41) (k := 1) (u := 1676117582297724839175962763639957097882088976413128639183692431040120783575) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 61) (k := 1) (u := 519060724463771308408983703066385625793057535240989806821664613219054601667999657359) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 71) (k := 1) (u := 492510692599042219397212938203404985556859348021973288361965457872612050909206376813057) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end CyclotomicForms.Section9
