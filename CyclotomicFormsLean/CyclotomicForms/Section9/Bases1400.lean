import CyclotomicForms.Section1.Reductions

/-!
# The quintic bases with absolute value at most 1400 (§9)

The first disjunction contains the admissible prime powers, including
121, 961 and 1331. The second contains the six possibilities with more
than one prime factor. It suffices to test possible prime divisors up to
29 among the integers ending in 1 in the indicated range.
-/

namespace CyclotomicForms

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1600000 in
theorem bases1400 {q ε : ℕ} {x y z : ℤ} (hs : IsSolution 5 x y z ε q)
    (hl : 11 ≤ |z|) (hu : |z| ≤ 1400) :
    (|z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 ∨ |z| = 101 ∨
     |z| = 121 ∨ |z| = 131 ∨ |z| = 151 ∨ |z| = 181 ∨ |z| = 191 ∨ |z| = 211 ∨
     |z| = 241 ∨ |z| = 251 ∨ |z| = 271 ∨ |z| = 281 ∨ |z| = 311 ∨ |z| = 331 ∨
     |z| = 401 ∨ |z| = 421 ∨ |z| = 431 ∨ |z| = 461 ∨ |z| = 491 ∨ |z| = 521 ∨
     |z| = 541 ∨ |z| = 571 ∨ |z| = 601 ∨ |z| = 631 ∨ |z| = 641 ∨ |z| = 661 ∨
     |z| = 691 ∨ |z| = 701 ∨ |z| = 751 ∨ |z| = 761 ∨ |z| = 811 ∨ |z| = 821 ∨
     |z| = 881 ∨ |z| = 911 ∨ |z| = 941 ∨ |z| = 961 ∨ |z| = 971 ∨ |z| = 991 ∨
     |z| = 1021 ∨ |z| = 1031 ∨ |z| = 1051 ∨ |z| = 1061 ∨ |z| = 1091 ∨ |z| = 1151 ∨
     |z| = 1171 ∨ |z| = 1181 ∨ |z| = 1201 ∨ |z| = 1231 ∨ |z| = 1291 ∨ |z| = 1301 ∨
     |z| = 1321 ∨ |z| = 1331 ∨ |z| = 1361 ∨ |z| = 1381) ∨
    (|z| = 341 ∨ |z| = 451 ∨ |z| = 671 ∨ |z| = 781 ∨ |z| = 1111 ∨ |z| = 1271) := by
  have hnd (l : ℕ) (hp : l.Prime) (hn : ¬ l ≡ 1 [MOD 10]) : ¬ l ∣ z.natAbs := by
    intro hd
    apply hn
    apply hs.prime_factor_modEq_one hp
    rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have h3 := hnd 3 (by decide) (by decide)
  have h7 := hnd 7 (by decide) (by decide)
  have h13 := hnd 13 (by decide) (by decide)
  have h17 := hnd 17 (by decide) (by decide)
  have h19 := hnd 19 (by decide) (by decide)
  have h23 := hnd 23 (by decide) (by decide)
  have h29 := hnd 29 (by decide) (by decide)
  have hm : z.natAbs % 10 = 1 := hs.natAbs_modEq_one
  let i := z.natAbs / 10
  have hi : z.natAbs = 10 * i + 1 := by dsimp [i]; omega
  rw [← Int.natCast_natAbs] at hl hu ⊢
  have hlo : 1 ≤ i := by omega
  have hhi : i ≤ 139 := by omega
  rw [hi] at h3 h7 h13 h17 h19 h23 h29 ⊢
  revert h3 h7 h13 h17 h19 h23 h29
  interval_cases i <;> decide

end CyclotomicForms
