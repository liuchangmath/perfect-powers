import CyclotomicForms.Section7.RankOne
import CyclotomicForms.Section7.DescentTests

/-!
# Saturation of P, conditional on the height comparison

The height and the group of rational points are separated. A proof of the
rank and torsion statements need not identify a generator in advance.
-/
namespace CyclotomicForms.Fourth

variable {H : E0.Point → ℝ}

/-- P cannot be divisible by an integer m ≥ 2 modulo the indicated torsion. -/
theorem HeightComparison.primitive (h : HeightComparison H) (Q : E0.Point) {m : ℕ}
    (hm : 2 ≤ m) (hr : Related E0_P (m • Q)) : False := by
  obtain ⟨hp, hl, hsmall⟩ := h.small_height hm hr
  cases Q with
  | zero =>
    change 0 < H 0 at hp
    rw [h.height_zero] at hp
    exact (lt_irrefl _ hp)
  | some U V hs =>
    have hu : U ≠ 0 := by
      intro he
      subst U
      have hc := (E0_nonsingular_iff 0 V).mp hs
      have hv : V = 0 := by nlinarith
      subst V
      change 0 < H E0_T at hp
      have hz := h.add_T 0
      rw [zero_add, h.height_zero] at hz
      exact hp.ne hz.symm
    obtain ⟨k, hk, hk3, hh⟩ := Quintic.small_height_points hs hu hsmall
    have he := h.related (show Related _ (k • E0_P) from hh)
    rw [h.quadratic] at he
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have ht := h.generator.1
    have hsq : 1 ≤ (k:ℝ)^2 := by nlinarith
    nlinarith only [ht, he, hl, mul_le_mul_of_nonneg_right hsq (show 0 ≤ H E0_P by linarith)]

theorem HeightComparison.generated (h : HeightComparison H) (hR : RankOne) : Generated := by
  obtain ⟨R, hR⟩ := hR
  obtain ⟨m, hm⟩ := hR E0_P
  have h1 : m = 1 := by
    rcases Nat.eq_zero_or_pos m with e | e
    · rw [e, zero_nsmul] at hm
      have hz := h.related hm
      rw [h.height_zero] at hz
      linarith [h.generator.1]
    · by_contra hd
      exact h.primitive R (by omega : 2 ≤ m) hm
  rw [h1, one_nsmul] at hm
  intro Q
  obtain ⟨n, hn⟩ := hR Q
  exact ⟨n, hn.trans (hm.symm.smul n)⟩

end CyclotomicForms.Fourth
