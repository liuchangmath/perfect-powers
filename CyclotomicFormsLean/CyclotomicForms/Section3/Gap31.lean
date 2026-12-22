import CyclotomicForms.Section3.PowerTest

/-! Integer witnesses for the consecutive-power test in §3.1. -/
namespace CyclotomicForms.Section3

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem gap_31_3 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 31 x y z ε 3)
    (hx : 2 ≤ x) (hb : x < 12) (hy : |y| < x) : False :=
  no_rectangle (B := 12) hs (by decide) hx hb hy [
    [1290, 0, 894],
    [85163, 67594, 0, 53649, 49803],
    [1664436, 0, 1154107, 0, 973411, 0, 870175],
    [16693469, 13253991, 11578428, 10519700, 0, 9189804, 8729526, 8349492, 8030683],
    [109745607, 0, 0, 0, 64254900, 0, 57437682, 0, 0, 0, 49462114],
    [538837162, 428876393, 374661721, 340402768, 316001937, 297369208, 0, 270177856, 259775931, 250810903, 242967875, 236024419, 230450295],
    [2136018518, 0, 1488981765, 0, 1255856055, 0, 1122614167, 0, 1032402456, 0, 965603809, 0, 913304258, 0, 875361720],
    [7189496671, 5755760573, 0, 4568980087, 4241465408, 0, 3791460922, 3626401913, 0, 3366453325, 3261181994, 0, 3084547625, 3009284540, 0, 2878673815, 2844894436],
    [21266799781, 0, 14937937259, 0, 0, 0, 11262478804, 0, 10357441686, 0, 9687293061, 0, 9162603270, 0, 0, 0, 8378880120, 0, 8175276572],
    [56664638427, 45753717199, 39995382900, 36338831977, 33733992511, 31744902424, 30154935228, 28842157956, 27731726613, 26774687661, 0, 25195945751, 24532584074, 23933987951, 23389844090, 22892035940, 22434071886, 22010692030, 21617925479, 21265154417, 21265232773]] (by decide +kernel)

theorem gap_31_4 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 31 x y z ε 4)
    (hx : 2 ≤ x) (hb : x < 5) (hy : |y| < x) : False :=
  no_rectangle (B := 5) hs (by decide) hx hb hy [
    [215, 0, 163],
    [4985, 4192, 0, 3525, 3333],
    [46339, 0, 35211, 0, 30990, 0, 28490]] (by decide +kernel)

theorem gap_31_5 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 31 x y z ε 5)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [73, 0, 59],
    [908, 790, 0, 688, 658]] (by decide +kernel)

theorem gap_31_6 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 31 x y z ε 6)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [35, 0, 29],
    [291, 259, 0, 231, 223]] (by decide +kernel)

theorem gap_31_7 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 31 x y z ε 7)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [21, 0, 18],
    [129, 117, 0, 106, 103]] (by decide +kernel)

theorem gap_31_8 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 31 x y z ε 8)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [14, 0, 12],
    [70, 64, 0, 59, 57]] (by decide +kernel)

theorem gap_31_9 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 31 x y z ε 9)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [10, 0, 9],
    [43, 40, 0, 37, 36]] (by decide +kernel)

theorem gap_31_10 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 31 x y z ε 10)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [8, 0, 7],
    [30, 28, 0, 26, 25]] (by decide +kernel)

theorem gap_31_11 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 31 x y z ε 11)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [7, 0, 6],
    [22, 20, 0, 19, 19]] (by decide +kernel)

theorem gap_31_12 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 31 x y z ε 12)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [5, 0, 5],
    [17, 16, 0, 15, 14]] (by decide +kernel)

theorem gap_31_13 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 31 x y z ε 13)
    (hx : 2 ≤ x) (hb : x < 4) (hy : |y| < x) : False :=
  no_rectangle (B := 4) hs (by decide) hx hb hy [
    [5, 0, 4],
    [13, 13, 0, 12, 12]] (by decide +kernel)

end CyclotomicForms.Section3
