import CyclotomicForms.Section3.PowerTest

/-! Integer witnesses for the consecutive-power test in §3.1. -/
namespace CyclotomicForms.Section3

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem gap_43_3 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 43 x y z ε 3)
    (hx : 2 ≤ x) (hb : x < 6) (hy : |y| < x) : False :=
  no_rectangle (B := 6) hs (by decide) hx hb hy [
    [20642, 0, 14312],
    [6898234, 5475132, 0, 4345615, 4034112],
    [426114122, 0, 295451448, 0, 249193403, 0, 222755178],
    [10436628138, 8283745167, 7236517953, 6574812896, 0, 5743628105, 5455954193, 5218432454, 5017635132]] (by decide +kernel)

theorem gap_43_4 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 43 x y z ε 4)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [1722, 0, 1308]] (by decide +kernel)

theorem gap_43_5 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 43 x y z ε 5)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [388, 0, 311]] (by decide +kernel)

theorem gap_43_6 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 43 x y z ε 6)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [143, 0, 119]] (by decide +kernel)

theorem gap_43_7 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 43 x y z ε 7)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [70, 0, 60]] (by decide +kernel)

theorem gap_43_8 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 43 x y z ε 8)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [41, 0, 36]] (by decide +kernel)

theorem gap_43_9 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 43 x y z ε 9)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [27, 0, 24]] (by decide +kernel)

theorem gap_43_10 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 43 x y z ε 10)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [19, 0, 17]] (by decide +kernel)

theorem gap_43_11 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 43 x y z ε 11)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [15, 0, 13]] (by decide +kernel)

theorem gap_43_12 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 43 x y z ε 12)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [11, 0, 10]] (by decide +kernel)

theorem gap_43_13 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 43 x y z ε 13)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [9, 0, 9]] (by decide +kernel)

end CyclotomicForms.Section3
