import CyclotomicForms.Section3.PowerTest

/-! Integer witnesses for the consecutive-power test in §3.1. -/
namespace CyclotomicForms.Section3

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem gap_53_3 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 53 x y z ε 3)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [208063, 0, 144263],
    [268622363, 213205711, 0, 169221485, 157091311]] (by decide +kernel)

theorem gap_53_4 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 53 x y z ε 4)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [9741, 0, 7402]] (by decide +kernel)

theorem gap_53_5 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 53 x y z ε 5)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [1552, 0, 1245]] (by decide +kernel)

theorem gap_53_6 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 53 x y z ε 6)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [456, 0, 379]] (by decide +kernel)

theorem gap_53_7 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 53 x y z ε 7)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [190, 0, 162]] (by decide +kernel)

theorem gap_53_8 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 53 x y z ε 8)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [98, 0, 86]] (by decide +kernel)

theorem gap_53_9 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 53 x y z ε 9)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [59, 0, 52]] (by decide +kernel)

theorem gap_53_10 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 53 x y z ε 10)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [39, 0, 35]] (by decide +kernel)

theorem gap_53_11 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 53 x y z ε 11)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [28, 0, 25]] (by decide +kernel)

theorem gap_53_12 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 53 x y z ε 12)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [21, 0, 19]] (by decide +kernel)

theorem gap_53_13 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 53 x y z ε 13)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [16, 0, 15]] (by decide +kernel)

end CyclotomicForms.Section3
