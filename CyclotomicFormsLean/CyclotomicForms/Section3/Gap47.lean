import CyclotomicForms.Section3.PowerTest

/-! Integer witnesses for the consecutive-power test in §3.1. -/
namespace CyclotomicForms.Section3

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem gap_47_3 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 47 x y z ε 3)
    (hx : 2 ≤ x) (hb : x < 5) (hy : |y| < x) : False :=
  no_rectangle (B := 5) hs (by decide) hx hb hy [
    [52015, 0, 36065],
    [29846929, 23689523, 0, 18802387, 17454590],
    [2705658641, 0, 1875999763, 0, 1582279480, 0, 1414405853]] (by decide +kernel)

theorem gap_47_4 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 47 x y z ε 4)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [3444, 0, 2617]] (by decide +kernel)

theorem gap_47_5 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 47 x y z ε 5)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [675, 0, 542]] (by decide +kernel)

theorem gap_47_6 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 47 x y z ε 6)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [228, 0, 189]] (by decide +kernel)

theorem gap_47_7 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 47 x y z ε 7)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [105, 0, 89]] (by decide +kernel)

theorem gap_47_8 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 47 x y z ε 8)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [58, 0, 51]] (by decide +kernel)

theorem gap_47_9 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 47 x y z ε 9)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [37, 0, 33]] (by decide +kernel)

theorem gap_47_10 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 47 x y z ε 10)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [25, 0, 23]] (by decide +kernel)

theorem gap_47_11 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 47 x y z ε 11)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [19, 0, 17]] (by decide +kernel)

theorem gap_47_12 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 47 x y z ε 12)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [15, 0, 13]] (by decide +kernel)

theorem gap_47_13 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 47 x y z ε 13)
    (hx : 2 ≤ x) (hb : x < 3) (hy : |y| < x) : False :=
  no_rectangle (B := 3) hs (by decide) hx hb hy [
    [12, 0, 11]] (by decide +kernel)

end CyclotomicForms.Section3
