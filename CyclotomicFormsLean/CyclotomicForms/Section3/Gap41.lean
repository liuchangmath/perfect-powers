import CyclotomicForms.Section3.PowerTest

/-! Integer witnesses for the consecutive-power test in §3.1. -/
namespace CyclotomicForms.Section3

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem gap_41_3 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 41 x y z ε 3)
    (hx : 2 ≤ x) (hb : x < 6) (hy : |y| < x) : False :=
  no_rectangle (B := 6) hs (by decide) hx hb hy [
    [13003, 0, 9016],
    [3316325, 2632169, 0, 2089154, 1939398],
    [169103315, 0, 117249985, 0, 98892467, 0, 88400548],
    [3569231066, 2833000996, 2474854327, 2248554381, 0, 1964293181, 1865910087, 1784678795, 1716028972]] (by decide +kernel)

theorem gap_41_4 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 41 x y z ε 4)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [1217, 0, 925],
    [77712, 65348, 0, 54951, 51969]] (by decide +kernel)

theorem gap_41_5 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 41 x y z ε 5)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [294, 0, 236]] (by decide +kernel)

theorem gap_41_6 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 41 x y z ε 6)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [114, 0, 94]] (by decide +kernel)

theorem gap_41_7 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 41 x y z ε 7)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [57, 0, 49]] (by decide +kernel)

theorem gap_41_8 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 41 x y z ε 8)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [34, 0, 30]] (by decide +kernel)

theorem gap_41_9 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 41 x y z ε 9)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [23, 0, 20]] (by decide +kernel)

theorem gap_41_10 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 41 x y z ε 10)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [17, 0, 15]] (by decide +kernel)

theorem gap_41_11 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 41 x y z ε 11)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [13, 0, 11]] (by decide +kernel)

theorem gap_41_12 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 41 x y z ε 12)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [10, 0, 9]] (by decide +kernel)

theorem gap_41_13 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 41 x y z ε 13)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [8, 0, 8]] (by decide +kernel)

end CyclotomicForms.Section3
