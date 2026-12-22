import CyclotomicForms.Section1.Reductions

/-! Candidate bases from prime divisors congruent to one modulo 14.
The only composite among the candidates is 841, the square of 29. -/
namespace CyclotomicForms.Section8

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2500000 in
theorem bases11 {q ε : ℕ} {x y z : ℤ} (hs : IsSolution 7 x y z ε q)
    (hl : 29 ≤ |z|) (hu : |z| ≤ 1221) :
    |z| = 29 ∨ |z| = 43 ∨ |z| = 71 ∨ |z| = 113 ∨ |z| = 127 ∨ |z| = 197 ∨ |z| = 211 ∨ |z| = 239 ∨ |z| = 281 ∨ |z| = 337 ∨ |z| = 379 ∨ |z| = 421 ∨ |z| = 449 ∨ |z| = 463 ∨ |z| = 491 ∨ |z| = 547 ∨ |z| = 617 ∨ |z| = 631 ∨ |z| = 659 ∨ |z| = 673 ∨ |z| = 701 ∨ |z| = 743 ∨ |z| = 757 ∨ |z| = 827 ∨ |z| = 841 ∨ |z| = 883 ∨ |z| = 911 ∨ |z| = 953 ∨ |z| = 967 ∨ |z| = 1009 ∨ |z| = 1051 ∨ |z| = 1093 ∨ |z| = 1163 := by
  have hnd (l : ℕ) (hp : l.Prime) (hn : ¬ l ≡ 1 [MOD 14]) : ¬ l ∣ z.natAbs := by
    intro hd
    apply hn
    apply hs.prime_factor_modEq_one hp
    rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have h3 := hnd 3 (by decide) (by decide)
  have h5 := hnd 5 (by decide) (by decide)
  have h11 := hnd 11 (by decide) (by decide)
  have h13 := hnd 13 (by decide) (by decide)
  have h17 := hnd 17 (by decide) (by decide)
  have h19 := hnd 19 (by decide) (by decide)
  have h23 := hnd 23 (by decide) (by decide)
  have h31 := hnd 31 (by decide) (by decide)
  have hm : z.natAbs % 14 = 1 := hs.natAbs_modEq_one
  let i := z.natAbs / 14
  have hi : z.natAbs = 14 * i + 1 := by dsimp [i]; omega
  rw [← Int.natCast_natAbs] at hl hu ⊢
  have hlo : 2 ≤ i := by omega
  have hhi : i ≤ 87 := by omega
  rw [hi] at h3 h5 h11 h13 h17 h19 h23 h31 ⊢
  revert h3 h5 h11 h13 h17 h19 h23 h31
  interval_cases i <;> decide

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2500000 in
theorem bases13 {q ε : ℕ} {x y z : ℤ} (hs : IsSolution 7 x y z ε q)
    (hl : 29 ≤ |z|) (hu : |z| ≤ 409) :
    |z| = 29 ∨ |z| = 43 ∨ |z| = 71 ∨ |z| = 113 ∨ |z| = 127 ∨ |z| = 197 ∨ |z| = 211 ∨ |z| = 239 ∨ |z| = 281 ∨ |z| = 337 ∨ |z| = 379 := by
  have hnd (l : ℕ) (hp : l.Prime) (hn : ¬ l ≡ 1 [MOD 14]) : ¬ l ∣ z.natAbs := by
    intro hd
    apply hn
    apply hs.prime_factor_modEq_one hp
    rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have h3 := hnd 3 (by decide) (by decide)
  have h5 := hnd 5 (by decide) (by decide)
  have h11 := hnd 11 (by decide) (by decide)
  have h13 := hnd 13 (by decide) (by decide)
  have h17 := hnd 17 (by decide) (by decide)
  have h19 := hnd 19 (by decide) (by decide)
  have h23 := hnd 23 (by decide) (by decide)
  have h31 := hnd 31 (by decide) (by decide)
  have hm : z.natAbs % 14 = 1 := hs.natAbs_modEq_one
  let i := z.natAbs / 14
  have hi : z.natAbs = 14 * i + 1 := by dsimp [i]; omega
  rw [← Int.natCast_natAbs] at hl hu ⊢
  have hlo : 2 ≤ i := by omega
  have hhi : i ≤ 29 := by omega
  rw [hi] at h3 h5 h11 h13 h17 h19 h23 h31 ⊢
  revert h3 h5 h11 h13 h17 h19 h23 h31
  interval_cases i <;> decide

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2500000 in
theorem bases17 {q ε : ℕ} {x y z : ℤ} (hs : IsSolution 7 x y z ε q)
    (hl : 29 ≤ |z|) (hu : |z| ≤ 99) :
    |z| = 29 ∨ |z| = 43 ∨ |z| = 71 := by
  have hnd (l : ℕ) (hp : l.Prime) (hn : ¬ l ≡ 1 [MOD 14]) : ¬ l ∣ z.natAbs := by
    intro hd
    apply hn
    apply hs.prime_factor_modEq_one hp
    rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have h3 := hnd 3 (by decide) (by decide)
  have h5 := hnd 5 (by decide) (by decide)
  have h11 := hnd 11 (by decide) (by decide)
  have h13 := hnd 13 (by decide) (by decide)
  have h17 := hnd 17 (by decide) (by decide)
  have h19 := hnd 19 (by decide) (by decide)
  have h23 := hnd 23 (by decide) (by decide)
  have h31 := hnd 31 (by decide) (by decide)
  have hm : z.natAbs % 14 = 1 := hs.natAbs_modEq_one
  let i := z.natAbs / 14
  have hi : z.natAbs = 14 * i + 1 := by dsimp [i]; omega
  rw [← Int.natCast_natAbs] at hl hu ⊢
  have hlo : 2 ≤ i := by omega
  have hhi : i ≤ 7 := by omega
  rw [hi] at h3 h5 h11 h13 h17 h19 h23 h31 ⊢
  revert h3 h5 h11 h13 h17 h19 h23 h31
  interval_cases i <;> decide

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2500000 in
theorem bases19 {q ε : ℕ} {x y z : ℤ} (hs : IsSolution 7 x y z ε q)
    (hl : 29 ≤ |z|) (hu : |z| ≤ 61) :
    |z| = 29 ∨ |z| = 43 := by
  have hnd (l : ℕ) (hp : l.Prime) (hn : ¬ l ≡ 1 [MOD 14]) : ¬ l ∣ z.natAbs := by
    intro hd
    apply hn
    apply hs.prime_factor_modEq_one hp
    rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have h3 := hnd 3 (by decide) (by decide)
  have h5 := hnd 5 (by decide) (by decide)
  have h11 := hnd 11 (by decide) (by decide)
  have h13 := hnd 13 (by decide) (by decide)
  have h17 := hnd 17 (by decide) (by decide)
  have h19 := hnd 19 (by decide) (by decide)
  have h23 := hnd 23 (by decide) (by decide)
  have h31 := hnd 31 (by decide) (by decide)
  have hm : z.natAbs % 14 = 1 := hs.natAbs_modEq_one
  let i := z.natAbs / 14
  have hi : z.natAbs = 14 * i + 1 := by dsimp [i]; omega
  rw [← Int.natCast_natAbs] at hl hu ⊢
  have hlo : 2 ≤ i := by omega
  have hhi : i ≤ 4 := by omega
  rw [hi] at h3 h5 h11 h13 h17 h19 h23 h31 ⊢
  revert h3 h5 h11 h13 h17 h19 h23 h31
  interval_cases i <;> decide

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2500000 in
theorem bases23 {q ε : ℕ} {x y z : ℤ} (hs : IsSolution 7 x y z ε q)
    (hl : 29 ≤ |z|) (hu : |z| ≤ 29) :
    |z| = 29 := by
  have hnd (l : ℕ) (hp : l.Prime) (hn : ¬ l ≡ 1 [MOD 14]) : ¬ l ∣ z.natAbs := by
    intro hd
    apply hn
    apply hs.prime_factor_modEq_one hp
    rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have h3 := hnd 3 (by decide) (by decide)
  have h5 := hnd 5 (by decide) (by decide)
  have h11 := hnd 11 (by decide) (by decide)
  have h13 := hnd 13 (by decide) (by decide)
  have h17 := hnd 17 (by decide) (by decide)
  have h19 := hnd 19 (by decide) (by decide)
  have h23 := hnd 23 (by decide) (by decide)
  have h31 := hnd 31 (by decide) (by decide)
  have hm : z.natAbs % 14 = 1 := hs.natAbs_modEq_one
  let i := z.natAbs / 14
  have hi : z.natAbs = 14 * i + 1 := by dsimp [i]; omega
  rw [← Int.natCast_natAbs] at hl hu ⊢
  have hlo : 2 ≤ i := by omega
  have hhi : i ≤ 2 := by omega
  rw [hi] at h3 h5 h11 h13 h17 h19 h23 h31 ⊢
  revert h3 h5 h11 h13 h17 h19 h23 h31
  interval_cases i <;> decide

end CyclotomicForms.Section8
