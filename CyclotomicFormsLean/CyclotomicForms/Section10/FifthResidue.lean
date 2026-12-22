import CyclotomicForms.Section10.FifthResidueTable

/-!
# §10. Lifting the mod-25 table to a quintic factorization

The input is the identity in all four complex embeddings. Neither
a normalized choice of the signs nor a separate unit hypothesis on
the fifth root is required for this filter.
-/
namespace CyclotomicForms.Section10
open Section11.Residue

namespace FifthResidue

private def term (b t : V) (i j : ℕ) (n : ℤ) : V :=
  ((b.power i).prod (t.power j)).scale n

private def correction (b t : V) : V :=
  (term b t 4 1 1).plus <|
  (term b t 3 2 10).plus <|
  (term b t 2 3 50).plus <|
  (term b t 1 4 125).plus (term b t 0 5 125)

private theorem lift_at {w : ℂ} (hw : IsPrimitiveRoot w 5) (b t : V) :
    (b.atRoot w + 5 * t.atRoot w)^5 =
      (fifth b).atRoot w + 25 * (correction b t).atRoot w := by
  simp only [fifth, correction, term, plus_at, scale_at, prod_at hw, power_at hw]
  push_cast
  ring

private def rem5 (n : ℤ) : Fin 5 := ⟨(n % 5).toNat, by omega⟩

private def residues (a : Fin 4 → ℤ) : V :=
  ⟨rem5 (a 0), rem5 (a 1), rem5 (a 2), rem5 (a 3)⟩

private def quotient (a : Fin 4 → ℤ) : V :=
  ⟨a 0 / 5, a 1 / 5, a 2 / 5, a 3 / 5⟩

private theorem split_coeffs (a : Fin 4 → ℤ) :
    ofCoeffs a = (residues a).plus ((quotient a).scale 5) := by
  simp only [ofCoeffs, residues, rem5, V.plus, quotient, V.scale, V.mk.injEq]
  omega

private theorem lift25 {x y : ℤ} {ε j k : ℕ} {a : Fin 4 → ℤ}
    (rep : ∃ ζ : ℂ, IsPrimitiveRoot ζ 5 ∧ ∀ i : Fin 4, let w := ζ ^ (i.val + 1)
      (x : ℂ) + w * y = (1 - w) ^ ε * w^j * (1 + w) ^ k * Section11.evalBeta a w ^ 5) :
    ∃ t : V, V.mk x y 0 0 =
      ((prefactor ε j k).prod (fifth (residues a))).plus (t.scale 25) := by
  obtain ⟨ζ, hζ, he⟩ := rep
  refine ⟨(prefactor ε j k).prod (correction (residues a) (quotient a)), ext_at hζ ?_⟩
  intro i
  have hw := hζ.pow_of_coprime (i.val + 1) (by fin_cases i <;> decide)
  have hxy := he i
  dsimp only at hxy
  have ha : (V.mk x y 0 0).atRoot (ζ^(i.val+1)) =
      (x : ℂ) + ζ^(i.val+1) * y := by simp [V.atRoot, mul_comm]
  have hw' : (V.mk 0 1 0 0).atRoot (ζ^(i.val+1)) = ζ^(i.val+1) := by simp [V.atRoot]
  rw [ha, hxy, ← ofCoeffs_at, split_coeffs, plus_at, scale_at]
  simp only [Int.cast_ofNat, lift_at hw, plus_at, scale_at, prefactor, prod_at hw,
    power_at hw, factor_at hw, hw', zpow_natCast]
  ring

private theorem transfer {x y z : ℤ} {ε j k : ℕ} {v t : V}
    (hs : IsSolution 5 x y z ε 5) (he : V.mk x y 0 0 = v.plus (t.scale 25))
    (ht : 25 ∣ v.c → 25 ∣ v.d → (5 ∣ v.a ∧ 5 ∣ v.b) ∨ allowed ε j k v.a v.b) :
    allowed ε j k x y := by
  simp only [V.plus, V.scale, V.mk.injEq] at he
  rcases ht (by omega) (by omega) with h | h
  · have hu := (Int.isCoprime_iff_gcd_eq_one.mpr hs.hcop).isUnit_of_dvd'
      (x := 5) (by omega) (by omega)
    norm_num [Int.isUnit_iff] at hu
  · unfold allowed at h ⊢
    omega

end FifthResidue

open FifthResidue in
theorem fifth_filter {x y z : ℤ} {ε j k : ℕ} {a : Fin 4 → ℤ}
    (hs : IsSolution 5 x y z ε 5) (hj : j < 5) (hk : k < 5)
    (rep : ∃ ζ : ℂ, IsPrimitiveRoot ζ 5 ∧ ∀ i : Fin 4, let w := ζ ^ (i.val + 1)
      (x : ℂ) + w * y = (1 - w) ^ ε * w^j * (1 + w) ^ k * Section11.evalBeta a w ^ 5) :
    (ε = 0 ∧ k = 0 ∧ j = 0 ∧ 25 ∣ y) ∨
    (ε = 0 ∧ k = 0 ∧ j = 1 ∧ 25 ∣ x) ∨
    (ε = 0 ∧ k = 1 ∧ j = 0 ∧ 25 ∣ x - y) ∨
    (ε = 1 ∧ k = 0 ∧ j = 0 ∧ 25 ∣ x + y) := by
  obtain ⟨t, he⟩ := lift25 rep
  exact transfer hs he (test_all hs.hε hj hk
    (rem5 (a 0)) (rem5 (a 1)) (rem5 (a 2)) (rem5 (a 3)))

end CyclotomicForms.Section10
