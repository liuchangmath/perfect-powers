import CyclotomicForms.Section3.PowerTest

/-! Integer witnesses for the consecutive-power test in §3.1. -/
namespace CyclotomicForms.Section3

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem gap_73_3 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 73 x y z ε 3)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [21137967, 0, 14656248]] (by decide +kernel)

end CyclotomicForms.Section3
