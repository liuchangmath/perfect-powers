import CyclotomicForms.Section11.DescentUnits

/-!
# Cubic descent at the fifth cyclotomic form

Modulo cubes the exponent of 1 + ξ can be taken in {0,1,2}. Since
2·3 ≡ 1 modulo 5, the signed fifth root is itself a cube. One integral
element then supplies the coordinates for all four embeddings.
-/
namespace CyclotomicForms.Section6

open NumberField Section11

def CubeFactor (x y : ℤ) (k ε : ℕ) (a : Fin 4 → ℤ) : Prop :=
  ∃ ζ : ℂ, IsPrimitiveRoot ζ 5 ∧ ∀ i : Fin 4,
    let w := ζ ^ (i.val + 1)
    (x : ℂ) + w * y = (1 - w) ^ ε * (1 + w) ^ k * Section11.evalBeta a w ^ 3

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {5} ℚ K] {ξ : K}

private theorem cube_unit (hξ : IsPrimitiveRoot ξ 5) (u : (𝓞 K)ˣ) :
    ∃ (k : ℕ) (γ : 𝓞 K), k < 3 ∧ (u : 𝓞 K) = (1 + hξ.toInteger)^k * γ^3 := by
  obtain ⟨U,hU⟩ := fifth_unit_exists hξ.toInteger_isPrimitiveRoot
  obtain ⟨m,i,hi⟩ := fifth_unit_decomposition hξ U hU u
  let k := (m % 3).toNat
  let t := m / 3
  have hk : k < 3 := by dsimp [k]; omega
  have hm : U^m = U^k * (U^t)^3 := by
    calc
      _ = U ^ ((k : ℤ) + t * (↑(3 : ℕ) : ℤ)) := by
        congr 1
        dsimp [k,t]
        omega
      _ = _ := by rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast]
  have hr : (hξ.toInteger ^ (i*2)) ^ 3 = hξ.toInteger ^ i := by
    rw [← pow_mul, show i*2*3 = i + 5*i by omega, pow_add, pow_mul,
      hξ.toInteger_isPrimitiveRoot.pow_eq_one, one_pow, mul_one]
  rw [hm, Units.val_mul, Units.val_pow_eq_pow_val, hU, Units.val_pow_eq_pow_val] at hi
  rcases hi with he | he
  · refine ⟨k, ↑(U ^ t) * hξ.toInteger ^ (i*2), hk, ?_⟩
    rw [he, mul_pow, hr, mul_assoc]
  · refine ⟨k, ↑(U ^ t) * -(hξ.toInteger ^ (i*2)), hk, ?_⟩
    rw [he, mul_pow, (show Odd 3 by decide).neg_pow, hr, mul_assoc]

private theorem cube_integral {x y z : ℤ} {ε : ℕ} (hξ : IsPrimitiveRoot ξ 5)
    (hs : IsSolution 5 x y z ε 3) :
    ∃ (k : ℕ) (β : 𝓞 K), k < 3 ∧
      (x : 𝓞 K) + y * hξ.toInteger =
        (1 - hξ.toInteger)^ε * (1 + hξ.toInteger)^k * β^3 := by
  obtain ⟨u,β,hβ⟩ := hs.cyclotomic_factor_five hξ
  obtain ⟨k,γ,hk,hγ⟩ := cube_unit hξ u
  refine ⟨k,γ * β,hk,?_⟩
  rw [hβ,hγ,mul_pow]
  ring

theorem cube_descent {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 3) :
    ∃ (k : ℕ) (a : Fin 4 → ℤ), k < 3 ∧ CubeFactor x y k ε a := by
  let L := CyclotomicField 5 ℚ
  have : IsCyclotomicExtension {5} ℚ L := CyclotomicField.isCyclotomicExtension 5 ℚ
  let ξ := IsCyclotomicExtension.zeta 5 ℚ L
  have hξ : IsPrimitiveRoot ξ 5 := IsCyclotomicExtension.zeta_spec 5 ℚ L
  obtain ⟨k,β,hk,hβ⟩ := cube_integral hξ hs
  obtain ⟨a,ha⟩ := integral_coordinates hξ β
  let σ : L →ₐ[ℚ] ℂ := IsSepClosed.lift
  have hζ : IsPrimitiveRoot (σ ξ) 5 := hξ.map_of_injective σ.injective
  obtain ⟨e,he⟩ := fifth_embeddings hξ hζ
  refine ⟨k,a,hk,σ ξ,hζ,?_⟩
  intro i
  dsimp only
  rw [← he, ← coordinates_eval hξ ha (e i)]
  have hξ' : algebraMap (𝓞 L) L hξ.toInteger = ξ := rfl
  have hb := congrArg (algebraMap (𝓞 L) L) hβ
  simp only [map_add, map_mul, map_intCast, map_pow, map_sub, map_one, hξ'] at hb
  have h := congrArg (e i) hb
  simp only [map_add, map_mul, map_pow, map_intCast, map_sub, map_one] at h
  rw [mul_comm (e i ξ)]
  exact h

end CyclotomicForms.Section6
