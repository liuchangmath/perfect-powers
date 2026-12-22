import CyclotomicForms.Section3.PowerTest

/-! Integer witnesses for the consecutive-power test in §3.1. -/
namespace CyclotomicForms.Section3

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem gap_29_3 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 29 x y z ε 3)
    (hx : 2 ≤ x) (hb : x < 14) (hy : |y| < x) : False :=
  no_rectangle (B := 14) hs (by decide) hx hb hy [
    [812, 0, 563],
    [40942, 32495, 0, 25792, 23943],
    [660509, 0, 458007, 0, 386298, 0, 345341],
    [5708024, 4532801, 3959766, 3597687, 0, 3142869, 2985456, 2855486, 2746964],
    [33219651, 0, 0, 0, 19459817, 0, 17395199, 0, 0, 0, 14987453],
    [147100770, 117200468, 102386010, 93023867, 86355708, 81263833, 0, 73833092, 70990497, 68540571, 66397262, 64500390, 63039644],
    [533121016, 0, 372245350, 0, 313964013, 0, 280653541, 0, 258100614, 0, 241400952, 0, 228326120, 0, 219190047],
    [1657709400, 1330154013, 0, 1055984609, 980289286, 0, 876284058, 838135550, 0, 778056122, 753725767, 0, 712901957, 695507127, 0, 665380179, 658982894],
    [4567538816, 0, 3218263406, 0, 0, 0, 2426427503, 0, 2231443166, 0, 2087064022, 0, 1974023033, 0, 0, 0, 1805184880, 0, 1766356513],
    [11412209390, 9247453242, 8086142973, 7346982390, 6820338846, 6418184633, 6096725052, 5831307733, 5606800714, 5413306571, 0, 5094116519, 4959998050, 4838973881, 4728958870, 4628312015, 4535720863, 4450123687, 4370779295, 4300792557, 4314256676],
    [26301736302, 0, 0, 0, 15815952553, 0, 14137936665, 0, 0, 0, 12160585439, 0, 11501935495, 0, 0, 0, 10518062278, 0, 10135243840, 0, 0, 0, 9757602056],
    [56645254146, 46412160619, 40644969897, 36934227947, 34286958336, 32265271201, 30649241106, 29314944522, 28186310760, 27213583830, 26362596182, 25608962859, 0, 24326318788, 23773255210, 23267286886, 22801815739, 22371489676, 21971913065, 21599435915, 21251002311, 20924169459, 20619665029, 20379036323, 20686795188]] (by decide +kernel)

theorem gap_29_4 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 29 x y z ε 4)
    (hx : 2 ≤ x) (hb : x < 6) (hy : |y| < x) : False :=
  no_rectangle (B := 6) hs (by decide) hx hb hy [
    [152, 0, 115],
    [2878, 2420, 0, 2035, 1924],
    [23169, 0, 17605, 0, 15495, 0, 14245],
    [116778, 98236, 88767, 82607, 0, 74643, 71822, 69464, 67474]] (by decide +kernel)

theorem gap_29_5 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 29 x y z ε 5)
    (hx : 2 ≤ x) (hb : x < 5) (hy : |y| < x) : False :=
  no_rectangle (B := 5) hs (by decide) hx hb hy [
    [55, 0, 44],
    [585, 509, 0, 443, 424],
    [3104, 0, 2491, 0, 2249, 0, 2103]] (by decide +kernel)

theorem gap_29_6 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 29 x y z ε 6)
    (hx : 2 ≤ x) (hb : x < 5) (hy : |y| < x) : False :=
  no_rectangle (B := 5) hs (by decide) hx hb hy [
    [28, 0, 23],
    [202, 180, 0, 160, 154],
    [812, 0, 676, 0, 621, 0, 587]] (by decide +kernel)

theorem gap_29_7 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 29 x y z ε 7)
    (hx : 2 ≤ x) (hb : x < 5) (hy : |y| < x) : False :=
  no_rectangle (B := 5) hs (by decide) hx hb hy [
    [17, 0, 15],
    [94, 85, 0, 77, 75],
    [312, 0, 266, 0, 247, 0, 236]] (by decide +kernel)

theorem gap_29_8 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 29 x y z ε 8)
    (hx : 2 ≤ x) (hb : x < 5) (hy : |y| < x) : False :=
  no_rectangle (B := 5) hs (by decide) hx hb hy [
    [12, 0, 10],
    [53, 49, 0, 45, 43],
    [152, 0, 132, 0, 124, 0, 119]] (by decide +kernel)

theorem gap_29_9 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 29 x y z ε 9)
    (hx : 2 ≤ x) (hb : x < 5) (hy : |y| < x) : False :=
  no_rectangle (B := 5) hs (by decide) hx hb hy [
    [9, 0, 8],
    [34, 31, 0, 29, 28],
    [87, 0, 77, 0, 72, 0, 70]] (by decide +kernel)

theorem gap_29_10 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 29 x y z ε 10)
    (hx : 2 ≤ x) (hb : x < 5) (hy : |y| < x) : False :=
  no_rectangle (B := 5) hs (by decide) hx hb hy [
    [7, 0, 6],
    [24, 22, 0, 21, 20],
    [55, 0, 49, 0, 47, 0, 45]] (by decide +kernel)

theorem gap_29_11 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 29 x y z ε 11)
    (hx : 2 ≤ x) (hb : x < 5) (hy : |y| < x) : False :=
  no_rectangle (B := 5) hs (by decide) hx hb hy [
    [6, 0, 5],
    [18, 17, 0, 15, 15],
    [38, 0, 34, 0, 33, 0, 32]] (by decide +kernel)

theorem gap_29_12 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 29 x y z ε 12)
    (hx : 2 ≤ x) (hb : x < 5) (hy : |y| < x) : False :=
  no_rectangle (B := 5) hs (by decide) hx hb hy [
    [5, 0, 4],
    [14, 13, 0, 12, 12],
    [28, 0, 26, 0, 24, 0, 24]] (by decide +kernel)

theorem gap_29_13 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 29 x y z ε 13)
    (hx : 2 ≤ x) (hb : x < 5) (hy : |y| < x) : False :=
  no_rectangle (B := 5) hs (by decide) hx hb hy [
    [4, 0, 4],
    [11, 10, 0, 10, 10],
    [22, 0, 20, 0, 19, 0, 18]] (by decide +kernel)

end CyclotomicForms.Section3
