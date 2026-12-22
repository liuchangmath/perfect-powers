import CyclotomicForms.Section11.DescentUnits

/-!
# The fifth-power descent at index five

Only the sign can be absorbed into a fifth power among the tenth roots of unity.
Keep the two exponents of ξ and 1 + ξ separate, each in the range from 0 to 4.
-/

namespace CyclotomicForms.Section10

open NumberField Section11

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {5} ℚ K] {ξ : K}
  {x y z : ℤ} {ε : ℕ}

def FifthFactor (x y : ℤ) (j k ε : ℕ) (a : Fin 4 → ℤ) : Prop :=
  ∃ ζ : ℂ, IsPrimitiveRoot ζ 5 ∧ ∀ i : Fin 4, let w := ζ ^ (i.val + 1)
    (x : ℂ) + w * y = (1 - w) ^ ε * w^j * (1 + w) ^ k * Section11.evalBeta a w ^ 5

theorem fifth_unit (hξ : IsPrimitiveRoot ξ 5) (U : (𝓞 K)ˣ)
    (hU : (U : 𝓞 K) = 1 + hξ.toInteger) (u : (𝓞 K)ˣ) :
    ∃ (j k : ℕ) (γ : 𝓞 K), j < 5 ∧ k < 5 ∧
      (u : 𝓞 K) = hξ.toInteger^j * (1 + hξ.toInteger)^k * γ^5 := by
  obtain ⟨m,i,hi⟩ := fifth_unit_decomposition hξ U hU u
  let k := (m % 5).toNat
  let t := m / 5
  have hm : U ^ m = U ^ k * (U ^ t) ^ 5 := by
    rw [← zpow_natCast, ← zpow_natCast (U ^ t), ← zpow_mul, ← zpow_add,
      show m = ↑k + t * (5 : ℕ) by dsimp [k,t]; omega]
  have hr : hξ.toInteger ^ i = hξ.toInteger ^ (i % 5) := by
    have he := congrArg (fun n : ℕ ↦ hξ.toInteger ^ n) (Nat.mod_add_div i 5)
    rw [pow_add, pow_mul, hξ.toInteger_isPrimitiveRoot.pow_eq_one, one_pow, mul_one] at he
    exact he.symm
  rw [hm, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hU, hr] at hi
  rcases hi with he | he
  · refine ⟨i % 5,k,↑(U ^ t),by omega,by dsimp [k]; omega,?_⟩
    rw [he]
    ring
  · refine ⟨i % 5,k,-↑(U ^ t),by omega,by dsimp [k]; omega,?_⟩
    rw [he]
    ring

theorem fifth_integral (hξ : IsPrimitiveRoot ξ 5) (hs : IsSolution 5 x y z ε 5) :
    ∃ (j k : ℕ) (β : 𝓞 K), j < 5 ∧ k < 5 ∧
      (x : 𝓞 K) + y * hξ.toInteger =
        (1 - hξ.toInteger)^ε * hξ.toInteger^j * (1 + hξ.toInteger)^k * β^5 := by
  obtain ⟨U,hU⟩ := fifth_unit_exists hξ.toInteger_isPrimitiveRoot
  obtain ⟨u,β,hβ⟩ := hs.cyclotomic_factor_five hξ
  obtain ⟨j,k,γ,hj,hk,hγ⟩ := fifth_unit hξ U hU u
  refine ⟨j,k,γ * β,hj,hk,?_⟩
  rw [hβ,hγ,mul_pow]
  ring

/-- The same integral coefficients work at each of the four nontrivial roots. -/
theorem fifth_descent (hs : IsSolution 5 x y z ε 5) :
    ∃ (j k : ℕ) (a : Fin 4 → ℤ), j < 5 ∧ k < 5 ∧ FifthFactor x y j k ε a := by
  let L := CyclotomicField 5 ℚ
  have : IsCyclotomicExtension {5} ℚ L := CyclotomicField.isCyclotomicExtension 5 ℚ
  let ξ := IsCyclotomicExtension.zeta 5 ℚ L
  have hξ : IsPrimitiveRoot ξ 5 := IsCyclotomicExtension.zeta_spec 5 ℚ L
  obtain ⟨j,k,β,hj,hk,hβ⟩ := fifth_integral hξ hs
  obtain ⟨a,ha⟩ := integral_coordinates hξ β
  let σ : L →ₐ[ℚ] ℂ := IsSepClosed.lift
  have hζ : IsPrimitiveRoot (σ ξ) 5 := hξ.map_of_injective σ.injective
  obtain ⟨e,he⟩ := fifth_embeddings hξ hζ
  refine ⟨j,k,a,hj,hk,σ ξ,hζ,?_⟩
  intro i
  dsimp only
  rw [← he, ← coordinates_eval hξ ha (e i)]
  have hξ' : algebraMap (𝓞 L) L hξ.toInteger = ξ := rfl
  have hb := congrArg (algebraMap (𝓞 L) L) hβ
  simp only [map_mul, map_intCast, map_pow, map_sub, map_add, map_one, hξ'] at hb
  have h := congrArg (e i) hb
  simp only [map_add, map_mul, map_pow, map_intCast, map_sub, map_one] at h
  rw [mul_comm (e i ξ)]
  exact h

end CyclotomicForms.Section10
