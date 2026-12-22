import CyclotomicForms.Section11.DescentUnits
import CyclotomicForms.Section11.ResidueRing

/-!
# §6. Ninth-power descent in the fifth cyclotomic field

We reduce the exponent of the cyclotomic unit to the interval [−4,4].
The signed fifth root of unity is a ninth power since 4·9 ≡ 1 modulo 5.
The four complex embeddings then determine all four integral coordinates.
-/

namespace CyclotomicForms.Section6

open NumberField Section11 Section11.Residue

def NinthFactor (x y k : ℤ) (ε : ℕ) (v : Fin 4 → ℤ) : Prop :=
  ∃ ζ : ℂ, IsPrimitiveRoot ζ 5 ∧ ∀ i : Fin 4, let w := ζ ^ (i.val + 1)
    (x : ℂ) + w * y = (1 - w) ^ ε * (1 + w) ^ k * evalBeta v w ^ 9

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {5} ℚ K] {ξ : K}
  {x y z : ℤ} {ε : ℕ}

private theorem ninth_unit (hξ : IsPrimitiveRoot ξ 5) (U : (𝓞 K)ˣ)
    (hU : (U : 𝓞 K) = 1 + hξ.toInteger) (u : (𝓞 K)ˣ) :
    ∃ (k : ℤ) (γ : 𝓞 K), -4 ≤ k ∧ k ≤ 4 ∧ (u : 𝓞 K) = ↑(U ^ k) * γ ^ 9 := by
  obtain ⟨m,i,hi⟩ := fifth_unit_decomposition hξ U hU u
  let k := (m + 4) % 9 - 4
  let t := (m + 4) / 9
  have hm : U ^ m = U ^ k * (U ^ t) ^ 9 := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add, show m = k + t * (9 : ℕ) by
      dsimp [k,t]; omega]
  have hr : (hξ.toInteger ^ (i*4)) ^ 9 = hξ.toInteger ^ i := by
    rw [← pow_mul, show i*4*9 = i + 5 * (i*7) by omega, pow_add, pow_mul,
      hξ.toInteger_isPrimitiveRoot.pow_eq_one, one_pow, mul_one]
  rw [hm, Units.val_mul, Units.val_pow_eq_pow_val] at hi
  rcases hi with he | he
  · refine ⟨k, ↑(U ^ t) * hξ.toInteger ^ (i*4), by dsimp [k]; omega, by dsimp [k]; omega, ?_⟩
    rw [he, mul_pow, hr, mul_assoc]
  · refine ⟨k, ↑(U ^ t) * -(hξ.toInteger ^ (i*4)), by dsimp [k]; omega, by dsimp [k]; omega, ?_⟩
    rw [he, mul_pow, (show Odd 9 by decide).neg_pow, hr, mul_assoc]

private theorem ninth_integral (hξ : IsPrimitiveRoot ξ 5) (U : (𝓞 K)ˣ)
    (hU : (U : 𝓞 K) = 1 + hξ.toInteger) (hs : IsSolution 5 x y z ε 9) :
    ∃ (k : ℤ) (β : 𝓞 K), -4 ≤ k ∧ k ≤ 4 ∧
      (x : 𝓞 K) + y * hξ.toInteger = (1 - hξ.toInteger)^ε * ↑(U ^ k) * β^9 := by
  obtain ⟨u,β,hβ⟩ := hs.cyclotomic_factor_five hξ
  obtain ⟨k,γ,hl,hu,hγ⟩ := ninth_unit hξ U hU u
  refine ⟨k,γ * β,hl,hu,?_⟩
  rw [hβ,hγ,mul_pow]
  ring

/-- The algebraic part of the descent, without a normalization or height hypothesis. -/
theorem ninth_descent (hs : IsSolution 5 x y z ε 9) :
    ∃ (k : ℤ) (a : Fin 4 → ℤ), -4 ≤ k ∧ k ≤ 4 ∧ NinthFactor x y k ε a := by
  let L := CyclotomicField 5 ℚ
  have : IsCyclotomicExtension {5} ℚ L := CyclotomicField.isCyclotomicExtension 5 ℚ
  let ξ := IsCyclotomicExtension.zeta 5 ℚ L
  have hξ : IsPrimitiveRoot ξ 5 := IsCyclotomicExtension.zeta_spec 5 ℚ L
  obtain ⟨U,hU⟩ := fifth_unit_exists hξ.toInteger_isPrimitiveRoot
  obtain ⟨k,β,hl,hu,hβ⟩ := ninth_integral hξ U hU hs
  obtain ⟨a,ha⟩ := integral_coordinates hξ β
  let σ : L →ₐ[ℚ] ℂ := IsSepClosed.lift
  have hζ : IsPrimitiveRoot (σ ξ) 5 := hξ.map_of_injective σ.injective
  obtain ⟨e,he⟩ := fifth_embeddings hξ hζ
  refine ⟨k,a,hl,hu,σ ξ,hζ,?_⟩
  intro i
  dsimp only
  rw [← he, ← coordinates_eval hξ ha (e i)]
  have hξ' : algebraMap (𝓞 L) L hξ.toInteger = ξ := rfl
  have hb := congrArg (algebraMap (𝓞 L) L) hβ
  rw [map_add, map_mul, map_mul, map_mul, NumberField.Units.coe_zpow, hU] at hb
  simp only [map_intCast, map_pow, map_sub, map_add, map_one, hξ'] at hb
  have h := congrArg (e i) hb
  simp only [map_add, map_mul, map_pow, map_zpow₀, map_intCast, map_sub, map_one] at h
  rw [mul_comm (e i ξ)]
  exact h

theorem ninth_coordinates {k : ℤ} {v : Fin 4 → ℤ} (hf : NinthFactor x y k ε v) :
    V.mk x y 0 0 = (V.factor ε k).prod ((ofCoeffs v).power 9) := by
  obtain ⟨ζ,hζ,he⟩ := hf
  apply ext_at hζ
  intro i
  have hw := hζ.pow_of_coprime (i.val + 1) (by fin_cases i <;> decide)
  rw [prod_at hw, factor_at hw, power_at hw, ofCoeffs_at]
  have hi := he i
  dsimp only at hi
  rw [← hi]
  simp [V.atRoot, mul_comm]

end CyclotomicForms.Section6
