import CyclotomicForms.Section11.SevenSplit
import CyclotomicForms.Section11.SevenSplitLiftTable

/-!
# Squared split-prime moduli for the non-axis rows

The congruence x ≡ ±y implies p² ∣ M₁ and M₀ ≡ 128 C y² modulo p.
Primitivity ensures the latter is nonzero and hence a is invertible.
-/
namespace CyclotomicForms.Section11.SevenNorm

variable {x y z a b C k : ℤ} {ε : ℕ} {v : Fin 4 → ℤ}

private theorem no_small {p : ℕ} (hp : p ∈ [71,211,281,421,491])
    (hc : C = 1 ∨ C = 125 ∨ C = 625) :
    ¬ (p : ℤ) ∣ 5 ∧ ¬ (p : ℤ) ∣ 128*C := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl <;> decide

private theorem coprime_a {p : ℕ} (hpp : Prime (p:ℤ)) (hC : ¬ (p : ℤ) ∣ 128*C)
    (hy : ¬ (p:ℤ) ∣ y) (hM : M₀ a b ≡ 128*C*y^2 [ZMOD (p:ℤ)]) :
    IsCoprime a (p:ℤ) := by
  apply IsCoprime.symm
  apply hpp.coprime_iff_not_dvd.mpr
  intro hpa
  have ha : a ∣ M₀ a b := by
    refine ⟨a^6 + 105*a^4*b^2 + 875*a^2*b^4 + 875*b^6, ?_⟩
    unfold M₀
    ring
  have hd := hM.dvd_iff.mp (dvd_trans hpa ha)
  exact hy (hpp.dvd_of_dvd_pow ((hpp.dvd_or_dvd hd).resolve_left hC))

theorem pass_pm (hs : IsSolution 5 x y z ε 7) (hf : SeventhFactor x y k ε v)
    (hc : C = 1 ∨ C = 125 ∨ C = 625)
    (he : (SevenSplit.plus ε k ∧ M₀ a b = 64*C*(3*x^2-4*x*y+3*y^2) ∧
        M₁ a b = -64*C*(x-y)^2) ∨
      (SevenSplit.minus ε k ∧ M₀ a b = 64*C*(x^2+y^2) ∧ 5*M₁ a b = 64*C*(x+y)^2))
    (p : ℕ) (hp : p ∈ [71,211,281,421,491]) : Pass a b (p^2) := by
  have hp' : p ∈ [71,211,281,421,491,701,911] := by simp at hp ⊢; omega
  have hpp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp
    (SevenSplit.prime_props (by simp [SevenSplit.primes] at hp ⊢; omega : p ∈ SevenSplit.primes)).1
  obtain ⟨h5,hC⟩ := no_small hp hc
  have hxy : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr hs.hcop
  rcases he with ⟨hr,h0,h1⟩|⟨hr,h0,h1⟩
  · have h := SevenSplit.dvd_sub hf hr hp'
    have hy : ¬ (p:ℤ) ∣ y := by
      intro hd
      have hx : (p:ℤ) ∣ x := by simpa using dvd_add h hd
      exact hpp.not_isUnit (hxy.isUnit_of_dvd' hx hd)
    have hM : M₀ a b ≡ 128*C*y^2 [ZMOD (p:ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      rw [h0, show 128*C*y^2-64*C*(3*x^2-4*x*y+3*y^2) = (x-y)*(-64*C*(3*x-y)) by ring]
      exact h.mul_right _
    apply pass_of_dvd_M₁ hp (coprime_a hpp hC hy hM)
    rw [h1]
    exact (pow_dvd_pow_of_dvd h 2).mul_left _
  · have h := SevenSplit.dvd_add hf hr hp'
    have hy : ¬ (p:ℤ) ∣ y := by
      intro hd
      have hx : (p:ℤ) ∣ x := by simpa using dvd_sub h hd
      exact hpp.not_isUnit (hxy.isUnit_of_dvd' hx hd)
    have hM : M₀ a b ≡ 128*C*y^2 [ZMOD (p:ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      rw [h0, show 128*C*y^2-64*C*(x^2+y^2) = (x+y)*(64*C*(y-x)) by ring]
      exact h.mul_right _
    apply pass_of_dvd_M₁ hp (coprime_a hpp hC hy hM)
    have hcop : IsCoprime ((p:ℤ)^2) 5 := (hpp.coprime_iff_not_dvd.mpr h5).pow_left
    apply hcop.dvd_of_dvd_mul_left
    rw [h1]
    exact (pow_dvd_pow_of_dvd h 2).mul_left _

end CyclotomicForms.Section11.SevenNorm

