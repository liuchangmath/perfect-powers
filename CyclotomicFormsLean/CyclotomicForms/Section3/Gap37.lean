import CyclotomicForms.Section3.PowerTest

/-! Integer witnesses for the consecutive-power test in §3.1. -/
namespace CyclotomicForms.Section3

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem gap_37_3 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 37 x y z ε 3)
    (hx : 2 ≤ x) (hb : x < 7) (hy : |y| < x) : False :=
  no_rectangle (B := 7) hs (by decide) hx hb hy [
    [5160, 0, 3578],
    [766470, 608348, 0, 482846, 448234],
    [26631958, 0, 18465715, 0, 15574587, 0, 13922289],
    [417438465, 331349806, 289460718, 262992515, 0, 229745124, 218238167, 208737298, 200718219],
    [3953925259, 0, 0, 0, 2313176402, 0, 2067756563, 0, 0, 0, 1779254032]] (by decide +kernel)

theorem gap_37_4 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 37 x y z ε 4)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [608, 0, 462],
    [25904, 21782, 0, 18317, 17323]] (by decide +kernel)

theorem gap_37_5 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 37 x y z ε 5)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [168, 0, 135],
    [3393, 2954, 0, 2572, 2459]] (by decide +kernel)

theorem gap_37_6 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 37 x y z ε 6)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [71, 0, 59],
    [875, 779, 0, 694, 669]] (by decide +kernel)

theorem gap_37_7 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 37 x y z ε 7)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [39, 0, 33],
    [332, 301, 0, 272, 264]] (by decide +kernel)

theorem gap_37_8 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 37 x y z ε 8)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [24, 0, 21],
    [160, 147, 0, 135, 131]] (by decide +kernel)

theorem gap_37_9 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 37 x y z ε 9)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [17, 0, 15],
    [91, 84, 0, 78, 76]] (by decide +kernel)

theorem gap_37_10 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 37 x y z ε 10)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [12, 0, 11],
    [58, 54, 0, 50, 49]] (by decide +kernel)

theorem gap_37_11 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 37 x y z ε 11)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [10, 0, 9],
    [40, 37, 0, 35, 34]] (by decide +kernel)

theorem gap_37_12 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 37 x y z ε 12)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [8, 0, 7],
    [29, 27, 0, 26, 25]] (by decide +kernel)

theorem gap_37_13 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 37 x y z ε 13)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [7, 0, 6],
    [22, 21, 0, 20, 20]] (by decide +kernel)

end CyclotomicForms.Section3
