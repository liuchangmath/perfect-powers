import CyclotomicForms.Section9.CheckBase

/-! All prime powers in the height range for q = 29. No external evaluator is trusted. -/
namespace CyclotomicForms.Section9

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan29 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 29) (hy : |y| < x)
    (hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 ∨ |z| = 101 ∨ |z| = 121 ∨ |z| = 131 ∨ |z| = 151 ∨ |z| = 181 ∨ |z| = 191 ∨ |z| = 211 ∨ |z| = 241 ∨ |z| = 251 ∨ |z| = 271 ∨ |z| = 281) : False := by
  rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact base_certificate (ℓ := 11) (k := 1) (u := 572261535344934988362615426173) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 31) (k := 1) (u := 9969346592047592859360625028067879240881212) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 41) (k := 1) (u := 56972811211647982571899867802326880605750992026) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 61) (k := 1) (u := 3935479705609620169783003578834782145508263850657412) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 71) (k := 1) (u := 7711171051332087727779761331521299715309977782398911) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 101) (k := 1) (u := 12522081243896501208219992157404510862814678440704059881455) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 11) (k := 2) (u := 472847496450598102974921883404695064134400446580532572338450) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 131) (k := 1) (u := 7185397972160807280129803187983471692873806975690917560579295) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 151) (k := 1) (u := 361023045030237141868311175504663425810919489403008712338155570) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 181) (k := 1) (u := 218168823398755108858805924928116399700305426495963751349014834299) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 191) (k := 1) (u := 525893179094296684318298211306152776723769017684918858544658632743) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 211) (k := 1) (u := 1771288781922085242080581485205606924269408628233686733560138491774) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 241) (k := 1) (u := 186261491218061343958600565485735356652890480025873082315514479661705) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 251) (k := 1) (u := 1198608842865363798090519621189174795166520375959336525004252449023452) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 271) (k := 1) (u := 20938995701838022620435720976791034638005711227989354874118591837950497) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 281) (k := 1) (u := 15013460341487896931485017500545601337063359090860311030097592386195208) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end CyclotomicForms.Section9
