import CyclotomicForms.Section9.UpperRange
import CyclotomicForms.Section9.Scan23
import CyclotomicForms.Section9.Bases1400
import CyclotomicForms.Section9.Composite

/-! Verified subtraction of all rows starting at q = 23 from the §9 search. -/
namespace CyclotomicForms.Section9

variable {q ε : ℕ} {x y z : ℤ}

theorem exclude_large_bases (hs : IsSolution 5 x y z ε q) (hy : |y| < x)
    (hq : q.Prime) (hlo : 23 ≤ q) (hhi : q < 67) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap q) :
    False := by
  by_cases h29 : 29 ≤ q
  · exact exclude_upper hs hy hq h29 hhi hl hu
  have he : q = 23 := by
    interval_cases q <;> first | rfl | exact absurd hq (by decide)
  subst q
  rcases bases1400 hs hl (by simpa [zCap] using hu) with hp | hp
  · exact scan23 hs hy hp
  · exact exclude_two_primes_23 hs hy hp

/-- No height assumption for bases already in the table. -/
theorem trivial_in_table (hs : IsSolution 5 x y z ε q)
    (hq : q.Prime) (hlo : 23 ≤ q) (hhi : q < 67) (hu : |z| ≤ zCap q) :
    IsTrivialSolution x y z ε q := by
  by_cases hn : |x| = |y|
  · exact hs.trivial_of_abs_eq hn
  obtain ⟨X,Y,h,_,_,_,hy,_⟩ := hs.normalization hn
  have hl : 11 ≤ |z| := by simpa using hs.abs_z_lower_bound (by decide) hn
  exact (exclude_large_bases h hy hq hlo hhi hl hu).elim

/-- The §9 height bound suffices for *every* prime exponent at least 23. -/
theorem trivial_of_log_cap (hs : IsSolution 5 x y z ε q)
    (hq : q.Prime) (hlo : 23 ≤ q) (hb : Real.log (max |x| |y| : ℤ) < logCap q) :
    IsTrivialSolution x y z ε q := by
  by_cases hn : |x| = |y|
  · exact hs.trivial_of_abs_eq hn
  obtain ⟨hhi,_,hu⟩ := power_base_bounds hs hn (by omega) hb
  exact trivial_in_table hs hq hlo hhi hu

/-- Finite statement on the remaining four exponents. Only the explicit
reconstruction algorithm and divisibility conditions occur. -/
def RemainingReconstructions : Prop :=
  ∀ (q : ℕ), q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 →
  ∀ (b : ℤ), 11 ≤ b → b ≤ zCap q →
    (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ b → ℓ ≡ 1 [MOD 10]) →
  ∀ (t : ℤ), IsSlope b q t →
    let P := reconstruct (b^q) t (radius (b^q))
    |P.2| < P.1 → 0 < |P.2| → Int.gcd P.1 P.2 = 1 →
    F 5 P.1 P.2 ≠ b^q ∧ F 5 P.1 P.2 ≠ 5 * b^q

theorem RemainingReconstructions.exclude (h : RemainingReconstructions)
    (hs : IsSolution 5 x y z ε q) (hy : |y| < x)
    (hq : q.Prime) (hlo : 11 ≤ q) (hhi : q < 23) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap q) :
    False := by
  have he : q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 := by
    interval_cases q <;> first | exact absurd hq (by decide) | decide
  obtain ⟨t,ht,hr⟩ := exists_reconstruction hs hy
  have ht' : IsSlope |z| q t := by simpa only [IsSlope, abs_abs, dvd_abs] using ht
  have hbad := h q he |z| hl hu
    (fun ℓ hp hd ↦ hs.prime_factor_modEq_one hp (by rwa [dvd_abs] at hd)) t ht'
  rw [hr] at hbad
  have hh := hbad hy (abs_pos.mpr hs.y_ne_zero) hs.hcop
  have hp : 0 < F 5 x y := by
    have hv := hs.index_lt_F (by decide) (hy.trans_le (le_abs_self _)).ne'
    omega
  have hv : F 5 x y = (5:ℤ)^ε * |z|^q := by
    rw [← abs_of_pos hp, hs.heq, abs_mul, abs_pow, abs_pow]
    norm_num
  rcases hs.hε with hε | hε
  · exact hh.1 (by simpa only [hε, pow_zero, one_mul] using hv)
  · exact hh.2 (by simpa only [hε, pow_one] using hv)

end CyclotomicForms.Section9
