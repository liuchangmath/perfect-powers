import CyclotomicForms.Section11.DescentUnits

/-!
# Seventh-power descent in the fifth cyclotomic field

Absorb the signed root into a seventh power, reduce the exponent of 1 + ξ modulo
seven, and use the same integral coordinates at all four complex embeddings.
-/

namespace CyclotomicForms.Section11

open NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {5} ℚ K] {ξ : K}
  {x y z : ℤ} {ε : ℕ}

theorem seventh_unit (hξ : IsPrimitiveRoot ξ 5) (U : (𝓞 K)ˣ)
    (hU : (U : 𝓞 K) = 1 + hξ.toInteger) (u : (𝓞 K)ˣ) :
    ∃ (k : ℤ) (γ : 𝓞 K), -3 ≤ k ∧ k ≤ 3 ∧ (u : 𝓞 K) = ↑(U ^ k) * γ ^ 7 := by
  obtain ⟨m,i,hi⟩ := fifth_unit_decomposition hξ U hU u
  let k := (m + 3) % 7 - 3
  let t := (m + 3) / 7
  have hm : U ^ m = U ^ k * (U ^ t) ^ 7 := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add, show m = k + t * (7 : ℕ) by
      dsimp [k,t]; omega]
  have hr : (hξ.toInteger ^ (i*3)) ^ 7 = hξ.toInteger ^ i := by
    rw [← pow_mul, show i*3*7 = i + 5 * (i*4) by omega, pow_add, pow_mul,
      hξ.toInteger_isPrimitiveRoot.pow_eq_one, one_pow, mul_one]
  rw [hm, Units.val_mul, Units.val_pow_eq_pow_val] at hi
  rcases hi with he | he
  · refine ⟨k, ↑(U ^ t) * hξ.toInteger ^ (i*3), by dsimp [k]; omega, by dsimp [k]; omega, ?_⟩
    rw [he, mul_pow, hr, mul_assoc]
  · refine ⟨k, ↑(U ^ t) * -(hξ.toInteger ^ (i*3)), by dsimp [k]; omega, by dsimp [k]; omega, ?_⟩
    rw [he, mul_pow, (show Odd 7 by decide).neg_pow, hr, mul_assoc]

theorem seventh_integral (hξ : IsPrimitiveRoot ξ 5) (U : (𝓞 K)ˣ)
    (hU : (U : 𝓞 K) = 1 + hξ.toInteger) (hs : IsSolution 5 x y z ε 7) :
    ∃ (k : ℤ) (β : 𝓞 K), -3 ≤ k ∧ k ≤ 3 ∧
      (x : 𝓞 K) + y * hξ.toInteger = (1 - hξ.toInteger)^ε * ↑(U ^ k) * β^7 := by
  obtain ⟨u,β,hβ⟩ := hs.cyclotomic_factor_five hξ
  obtain ⟨k,γ,hl,hu,hγ⟩ := seventh_unit hξ U hU u
  refine ⟨k,γ * β,hl,hu,?_⟩
  rw [hβ,hγ,mul_pow]
  ring

/-- The algebraic part of the descent, without a normalization or height hypothesis. -/
theorem seventh_descent (hs : IsSolution 5 x y z ε 7) :
    ∃ (k : ℤ) (a : Fin 4 → ℤ), -3 ≤ k ∧ k ≤ 3 ∧ SeventhFactor x y k ε a := by
  let L := CyclotomicField 5 ℚ
  have : IsCyclotomicExtension {5} ℚ L := CyclotomicField.isCyclotomicExtension 5 ℚ
  let ξ := IsCyclotomicExtension.zeta 5 ℚ L
  have hξ : IsPrimitiveRoot ξ 5 := IsCyclotomicExtension.zeta_spec 5 ℚ L
  obtain ⟨U,hU⟩ := fifth_unit_exists hξ.toInteger_isPrimitiveRoot
  obtain ⟨k,β,hl,hu,hβ⟩ := seventh_integral hξ U hU hs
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

/-- After this descent the bounded sieve is the only input for the seventh power. -/
theorem seventh_exclusion_of_sieve
    (sieve : ∀ {x y z k : ℤ} {ε : ℕ} {a : Fin 4 → ℤ}, IsSolution 5 x y z ε 7 →
      |y| < x → -3 ≤ k → k ≤ 3 → (∀ j, |a j| < 18500) → SeventhFactor x y k ε a → False)
    (hs : IsSolution 5 x y z ε 7) (hy : |y| < x) (hh : Real.log x < 64.58) : False :=
  (SeventhInputs.mk (fun h _ ↦ seventh_descent h) sieve).exclude hs hy hh

end CyclotomicForms.Section11
