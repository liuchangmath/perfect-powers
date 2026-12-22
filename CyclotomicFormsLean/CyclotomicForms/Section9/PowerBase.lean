import CyclotomicForms.Section1.PowerSize
import CyclotomicForms.Section9.Logs
import CyclotomicForms.Section9.Table

/-!
# §9. From the logarithmic height table to bounds on q and |z|

The inequalities used below are exact rational certificates. The output extends
the rows to the intervening composite exponents whenever the same height holds.
-/
namespace CyclotomicForms.Section9
open Real

def zCap (q : ℕ) : ℤ :=
  if 61 ≤ q then 14 else if 37 ≤ q then 85 else if 31 ≤ q then 200 else
  if 29 ≤ q then 310 else if 23 ≤ q then 1400 else if 19 ≤ q then 8200 else
  if 17 ≤ q then 24000 else if 13 ≤ q then 1050000 else 32000000

variable {q ε : ℕ} {x y z : ℤ}

private theorem row {Q : ℕ} {Z : ℤ} {L H : ℝ}
    (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) (hq : Q ≤ q)
    (hx : log (max |x| |y| : ℤ) < H)
    (hz : 0 < Z) (hl : 0 ≤ L) (hb : L ≤ log Z)
    (hc : 1.6094379126 + 4 * H ≤ (Q : ℝ) * L) : |z| < Z := by
  by_contra! h
  have hlow := log_lower_at hq hz h hl hb
  have hu := hs.log_power_upper (by decide) hn
  rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, show (5 : ℝ) - 1 = 4 by norm_num] at hu
  linarith only [hu, hx, hc, hlow, log_five_lt_d9]

private theorem row67 (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) (hq : 67 ≤ q)
    (hx : log (max |x| |y| : ℤ) < 39.65) : |z| < 11 := by
  have hb : (2.397 : ℝ) ≤ log 11 ∧ log 11 ≤ 20 :=
    log_interval 0 2 1 2 0 0 (by norm_num) (by norm_num) (by norm_num)
  exact row (L := 2.397) hs hn hq hx (by norm_num) (by norm_num)
    (by simpa only [Int.cast_ofNat] using hb.1) (by norm_num)

private theorem row61 (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) (hq : 61 ≤ q)
    (hx : log (max |x| |y| : ℤ) < 39.65) : |z| < 15 := by
  have hb : (2.708 : ℝ) ≤ log 15 ∧ log 15 ≤ 20 :=
    log_interval 0 1 1 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  exact row (L := 2.708) hs hn hq hx (by norm_num) (by norm_num)
    (by simpa only [Int.cast_ofNat] using hb.1) (by norm_num)

private theorem row37 (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) (hq : 37 ≤ q)
    (hx : log (max |x| |y| : ℤ) < 40.26) : |z| < 86 := by
  have hb : (4.454 : ℝ) ≤ log 86 ∧ log 86 ≤ 20 :=
    log_interval 0 3 2 3 0 0 (by norm_num) (by norm_num) (by norm_num)
  exact row (L := 4.454) hs hn hq hx (by norm_num) (by norm_num)
    (by simpa only [Int.cast_ofNat] using hb.1) (by norm_num)

private theorem row31 (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) (hq : 31 ≤ q)
    (hx : log (max |x| |y| : ℤ) < 40.26) : |z| < 201 := by
  have hb : (5.303 : ℝ) ≤ log 201 ∧ log 201 ≤ 20 :=
    log_interval 3 0 2 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  exact row (L := 5.303) hs hn hq hx (by norm_num) (by norm_num)
    (by simpa only [Int.cast_ofNat] using hb.1) (by norm_num)

private theorem row29 (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) (hq : 29 ≤ q)
    (hx : log (max |x| |y| : ℤ) < 40.95) : |z| < 311 := by
  have hb : (5.739 : ℝ) ≤ log 311 ∧ log 311 ≤ 20 :=
    log_interval 0 0 4 1 0 0 (by norm_num) (by norm_num) (by norm_num)
  exact row (L := 5.739) hs hn hq hx (by norm_num) (by norm_num)
    (by simpa only [Int.cast_ofNat] using hb.1) (by norm_num)

private theorem row23 (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) (hq : 23 ≤ q)
    (hx : log (max |x| |y| : ℤ) < 40.95) : |z| < 1401 := by
  have hb : (7.244 : ℝ) ≤ log 1401 ∧ log 1401 ≤ 20 :=
    log_interval 1 3 2 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  exact row (L := 7.244) hs hn hq hx (by norm_num) (by norm_num)
    (by simpa only [Int.cast_ofNat] using hb.1) (by norm_num)

private theorem row19 (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) (hq : 19 ≤ q)
    (hx : log (max |x| |y| : ℤ) < 42.30) : |z| < 8201 := by
  have hb : (9.012 : ℝ) ≤ log 8201 ∧ log 8201 ≤ 20 :=
    log_interval 0 8 1 2 0 0 (by norm_num) (by norm_num) (by norm_num)
  exact row (L := 9.012) hs hn hq hx (by norm_num) (by norm_num)
    (by simpa only [Int.cast_ofNat] using hb.1) (by norm_num)

private theorem row17 (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) (hq : 17 ≤ q)
    (hx : log (max |x| |y| : ℤ) < 42.30) : |z| < 24001 := by
  have hb : (10.085 : ℝ) ≤ log 24001 ∧ log 24001 ≤ 20 :=
    log_interval 0 1 6 1 0 0 (by norm_num) (by norm_num) (by norm_num)
  exact row (L := 10.085) hs hn hq hx (by norm_num) (by norm_num)
    (by simpa only [Int.cast_ofNat] using hb.1) (by norm_num)

private theorem row13 (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) (hq : 13 ≤ q)
    (hx : log (max |x| |y| : ℤ) < 44.61) : |z| < 1050001 := by
  have hb : (13.864 : ℝ) ≤ log 1050001 ∧ log 1050001 ≤ 20 :=
    log_interval 0 3 7 1 0 0 (by norm_num) (by norm_num) (by norm_num)
  exact row (L := 13.864) hs hn hq hx (by norm_num) (by norm_num)
    (by simpa only [Int.cast_ofNat] using hb.1) (by norm_num)

private theorem row11 (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) (hq : 11 ≤ q)
    (hx : log (max |x| |y| : ℤ) < 47.04) : |z| < 32000001 := by
  have hb : (17.281 : ℝ) ≤ log 32000001 ∧ log 32000001 ≤ 20 :=
    log_interval 0 4 8 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  exact row (L := 17.281) hs hn hq hx (by norm_num) (by norm_num)
    (by simpa only [Int.cast_ofNat] using hb.1) (by norm_num)


/-- The two finite ranges in the final paragraph of the height estimate. -/
theorem power_base_bounds (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|) (hq : 11 ≤ q)
    (hx : log (max |x| |y| : ℤ) < logCap q) :
    q < 67 ∧ 11 ≤ |z| ∧ |z| ≤ zCap q := by
  have hl : 11 ≤ |z| := by simpa using hs.abs_z_lower_bound (by decide) hn
  refine ⟨?_, hl, ?_⟩
  · by_contra! h
    have hi := row67 hs hn h (by simpa [logCap, show 61 ≤ q by omega] using hx)
    omega
  by_cases h61 : 61 ≤ q
  · have hi := row61 hs hn h61 (by simpa [logCap, h61] using hx)
    simp only [zCap, h61, ↓reduceIte]
    omega
  by_cases h37 : 37 ≤ q
  · have hi := row37 hs hn h37 (by simpa [logCap, h61, h37, show 31 ≤ q by omega] using hx)
    simp only [zCap, h61, h37, ↓reduceIte]
    omega
  by_cases h31 : 31 ≤ q
  · have hi := row31 hs hn h31 (by simpa [logCap, h61, h37, h31] using hx)
    simp only [zCap, h61, h37, h31, ↓reduceIte]
    omega
  by_cases h29 : 29 ≤ q
  · have hi := row29 hs hn h29 (by simpa [logCap, h61, h37, h31, h29, show 23 ≤ q by omega] using hx)
    simp only [zCap, h61, h37, h31, h29, ↓reduceIte]
    omega
  by_cases h23 : 23 ≤ q
  · have hi := row23 hs hn h23 (by simpa [logCap, h61, h37, h31, h29, h23] using hx)
    simp only [zCap, h61, h37, h31, h29, h23, ↓reduceIte]
    omega
  by_cases h19 : 19 ≤ q
  · have hi := row19 hs hn h19 (by simpa [logCap, h61, h37, h31, h29, h23, h19, show 17 ≤ q by omega] using hx)
    simp only [zCap, h61, h37, h31, h29, h23, h19, ↓reduceIte]
    omega
  by_cases h17 : 17 ≤ q
  · have hi := row17 hs hn h17 (by simpa [logCap, h61, h37, h31, h29, h23, h19, h17] using hx)
    simp only [zCap, h61, h37, h31, h29, h23, h19, h17, ↓reduceIte]
    omega
  by_cases h13 : 13 ≤ q
  · have hi := row13 hs hn h13 (by simpa [logCap, h61, h37, h31, h29, h23, h19, h17, h13] using hx)
    simp only [zCap, h61, h37, h31, h29, h23, h19, h17, h13, ↓reduceIte]
    omega
  · have hi := row11 hs hn hq (by simpa [logCap, h61, h37, h31, h29, h23, h19, h17, h13, show 11 ≤ q by omega] using hx)
    simp only [zCap, h61, h37, h31, h29, h23, h19, h17, h13, ↓reduceIte]
    omega

end CyclotomicForms.Section9
