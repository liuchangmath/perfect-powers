import CyclotomicForms.Section9.CheckBase

/-! All prime powers in the height range for q = 43. No external evaluator is trusted. -/
namespace CyclotomicForms.Section9

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan43 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 43) (hy : |y| < x)
    (hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71) : False := by
  rcases hz with hz | hz | hz | hz | hz
  · exact base_certificate (ℓ := 11) (k := 1) (u := 354728509814335285687754646549947257310401839) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 31) (k := 1) (u := 3252783632215703143120313689238864192354221074625778021953901280) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 41) (k := 1) (u := 1136509910964305044612670541754307872515103064534610121740950386379854) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 61) (k := 1) (u := 3599435137581690289444353295297461219438658855461512108904408986006300405763) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 71) (k := 1) (u := 17637464587725572949494810659363121563987868863005530957825802888547669098561725) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end CyclotomicForms.Section9
