import CyclotomicForms.Section3.PowerTest

/-! Integer witnesses for the consecutive-power test in §3.1. -/
namespace CyclotomicForms.Section3

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem gap_59_3 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 59 x y z ε 3)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [832255, 0, 577053],
    [2417601275, 1918851404, 0, 1522993368, 1413821802]] (by decide +kernel)

theorem gap_59_4 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 59 x y z ε 4)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [27554, 0, 20936]] (by decide +kernel)

end CyclotomicForms.Section3
