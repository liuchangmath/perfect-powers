import CyclotomicForms.Section1.Reductions

/-!
# The possible small bases for the quintic equation (§9)

A prime factor of the base must be 1 modulo 10. In this interval it
suffices to remove multiples of 3, 7 and 13 among numbers ending in 1.
The composite 121 is retained.
-/

namespace CyclotomicForms

theorem small_bases {q ε : ℕ} {x y z : ℤ} (hs : IsSolution 5 x y z ε q)
    (hl : 11 ≤ |z|) (hu : |z| ≤ 310) :
    |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 ∨ |z| = 101 ∨
    |z| = 121 ∨ |z| = 131 ∨ |z| = 151 ∨ |z| = 181 ∨ |z| = 191 ∨ |z| = 211 ∨
    |z| = 241 ∨ |z| = 251 ∨ |z| = 271 ∨ |z| = 281 := by
  have hnd (l : ℕ) (hp : l.Prime) (hn : ¬ l ≡ 1 [MOD 10]) : ¬ l ∣ z.natAbs := by
    intro hd
    apply hn
    apply hs.prime_factor_modEq_one hp
    rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have h3 := hnd 3 (by decide) (by decide)
  have h7 := hnd 7 (by decide) (by decide)
  have h13 := hnd 13 (by decide) (by decide)
  have hm : z.natAbs % 10 = 1 := hs.natAbs_modEq_one
  let i := z.natAbs / 10
  have hi : z.natAbs = 10 * i + 1 := by dsimp [i]; omega
  rw [← Int.natCast_natAbs] at hl hu ⊢
  have hlo : 1 ≤ i := by omega
  have hhi : i ≤ 30 := by omega
  rw [hi] at h3 h7 h13 ⊢
  revert h3 h7 h13
  interval_cases i <;> decide

end CyclotomicForms
