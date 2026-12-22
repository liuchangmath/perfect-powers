import CyclotomicForms.Section11.Reduction
import CyclotomicForms.Section6.Classes
import Mathlib.NumberTheory.NumberField.Units.Basic

/-! # Integral coordinates and embeddings for the fifth cyclotomic field -/

namespace CyclotomicForms.Section11

open NumberField
open scoped ComplexConjugate

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {5} ℚ K]
  {ξ : K} {ζ : ℂ}

/-- The integral power basis has the four indicated powers of any primitive fifth root. -/
theorem integral_coordinates (hξ : IsPrimitiveRoot ξ 5) (x : 𝓞 K) :
    ∃ a : Fin 4 → ℤ, x = ∑ j, (a j : 𝓞 K) * hξ.toInteger ^ j.val := by
  let b := hξ.integralPowerBasis
  have hd : b.dim = 4 := by
    rw [show b = hξ.integralPowerBasis from rfl, hξ.integralPowerBasis_dim,
      Nat.totient_prime Nat.prime_five]
  let e := finCongr hd.symm
  refine ⟨fun i ↦ b.basis.repr x (e i), ?_⟩
  conv_lhs => rw [← b.basis.sum_repr x]
  symm
  apply Fintype.sum_equiv e
  intro i
  rw [b.basis_eq_pow, zsmul_eq_mul, show b.gen = hξ.toInteger from hξ.integralPowerBasis_gen]
  rfl

omit [IsCyclotomicExtension {5} ℚ K] in
theorem coordinates_eval (hξ : IsPrimitiveRoot ξ 5) {x : 𝓞 K} {a : Fin 4 → ℤ}
    (h : x = ∑ j, (a j : 𝓞 K) * hξ.toInteger ^ j.val) (σ : K →ₐ[ℚ] ℂ) :
    σ (x : K) = evalBeta a (σ ξ) := by
  rw [h]
  simp only [map_sum, map_mul, map_intCast, map_pow, evalBeta]
  rfl

/-- Number the embeddings by the nontrivial fifth roots in the desired order. -/
theorem fifth_embeddings (hξ : IsPrimitiveRoot ξ 5) (hζ : IsPrimitiveRoot ζ 5) :
    ∃ e : Fin 4 ≃ (K →ₐ[ℚ] ℂ), ∀ i : Fin 4, e i ξ = ζ ^ (i.val + 1) := by
  let r := hξ.embeddingsEquivPrimitiveRoots ℂ
    (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 5))
  let f (i : Fin 4) := r.symm ⟨ζ ^ (i.val + 1), (mem_primitiveRoots (by decide : 0 < 5)).mpr
    (hζ.pow_of_coprime _ (by fin_cases i <;> decide))⟩
  have h (i : Fin 4) : f i ξ = ζ ^ (i.val + 1) := by
    change (r (f i) : ℂ) = _
    unfold f
    rw [Equiv.apply_symm_apply]
  have hb : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, ?_⟩
    · intro i j he
      have ht := congrArg (fun σ : K →ₐ[ℚ] ℂ ↦ σ ξ) he
      change f i ξ = f j ξ at ht
      rw [h, h] at ht
      exact Fin.ext (Nat.succ.inj (hζ.pow_inj (by omega) (by omega) ht))
    · rw [Fintype.card_fin, AlgHom.card, IsCyclotomicExtension.Rat.finrank 5 K,
        Nat.totient_prime Nat.prime_five]
  exact ⟨Equiv.ofBijective f hb, h⟩

omit [IsCyclotomicExtension {5} ℚ K] in
theorem unit_norm_product (u : (𝓞 K)ˣ) (e : Fin 4 ≃ (K →ₐ[ℚ] ℂ)) :
    ∏ i, ‖e i (u : K)‖ = 1 := by
  classical
  rw [← norm_prod, Fintype.prod_equiv e _ (fun σ ↦ σ (u : K)) (fun _ ↦ rfl),
    ← Algebra.norm_eq_prod_embeddings, eq_ratCast, Complex.norm_ratCast]
  exact_mod_cast NumberField.Units.norm K u

theorem evalBeta_conj (a : Fin 4 → ℤ) (w : ℂ) :
    conj (evalBeta a w) = evalBeta a (conj w) := by simp [evalBeta]

theorem fifth_conj {u v : ℂ} (hu : ‖u‖ = 1) (h : u * v = 1) : conj u = v := by
  apply mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))
  rw [Complex.mul_conj', hu, Complex.ofReal_one, one_pow, h]

theorem fifth_conj_one (hζ : IsPrimitiveRoot ζ 5) : conj ζ = ζ ^ 4 :=
  fifth_conj (hζ.norm'_eq_one (by decide)) (by rw [← pow_succ']; exact hζ.pow_eq_one)

theorem fifth_conj_two (hζ : IsPrimitiveRoot ζ 5) : conj (ζ^2) = ζ ^ 3 :=
  fifth_conj (by rw [norm_pow, hζ.norm'_eq_one (by decide), one_pow])
    (by rw [← pow_add]; exact hζ.pow_eq_one)

/-- The two conjugate pairs of an integral unit have reciprocal magnitudes. -/
theorem paired_unit_norm (hξ : IsPrimitiveRoot ξ 5) (hζ : IsPrimitiveRoot ζ 5)
    (u : (𝓞 K)ˣ) {a : Fin 4 → ℤ}
    (h : (u : 𝓞 K) = ∑ j, (a j : 𝓞 K) * hξ.toInteger ^ j.val) :
    ‖evalBeta a ζ‖ ^ 2 * ‖evalBeta a (ζ ^ 2)‖ ^ 2 = 1 := by
  obtain ⟨e,he⟩ := fifth_embeddings hξ hζ
  have hp := unit_norm_product u e
  have ht (i : Fin 4) : e i (u : K) = evalBeta a (ζ ^ (i.val + 1)) := by
    rw [← he, ← coordinates_eval hξ h]
  simp_rw [ht] at hp
  rw [Fin.prod_univ_four] at hp
  norm_num at hp
  rw [← fifth_conj_one hζ, ← fifth_conj_two hζ, ← evalBeta_conj, ← evalBeta_conj,
    Complex.norm_conj, Complex.norm_conj] at hp
  linear_combination hp

end CyclotomicForms.Section11
