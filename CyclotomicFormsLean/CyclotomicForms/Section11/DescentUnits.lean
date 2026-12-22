import CyclotomicForms.Section11.DescentTrace

/-!
# The units of ℤ[ζ₅]

Scale one complex absolute value by an integral power of 1 + ζ₅. The paired norm
identity then puts the resulting unit among the short vectors of the trace form.
-/

namespace CyclotomicForms.Section11

open NumberField

theorem fifth_unit_exists {R : Type*} [CommRing R] [IsDomain R] {w : R}
    (hw : IsPrimitiveRoot w 5) : ∃ U : Rˣ, (U : R) = 1 + w := by
  have hg := hw.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ] at hg
  have hm : (1 + w) * (-(w + w^3)) = 1 := by linear_combination -hg
  exact ⟨⟨_, _, hm, (mul_comm _ _).trans hm⟩, rfl⟩

theorem fifth_unit_lengths {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    ‖1 + ζ‖ ^ 2 + ‖1 + ζ^2‖ ^ 2 = 3 ∧ ‖1 + ζ‖ ^ 2 * ‖1 + ζ^2‖ ^ 2 = 1 := by
  constructor
  · have ht := pair_energy hζ ![1, 1, 0, 0]
    norm_num [evalBeta, Fin.sum_univ_four, fifthEnergy] at ht
    linarith only [ht]
  · have hg := hζ.geom_sum_eq_zero (by decide)
    norm_num [Finset.sum_range_succ] at hg
    have hm : (1+ζ) * (1+ζ^2) = -(ζ^4) := by linear_combination hg
    rw [← mul_pow, ← norm_mul, hm, norm_neg, norm_pow, hζ.norm'_eq_one (by decide)]
    norm_num

private lemma short_sum {A B a b : ℝ} (hs : A + B = 3) (hp : A * B = 1)
    (hl : 1 ≤ a) (hu : a < A) (hm : a * b = 1) : a + b < 3 := by
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one hl
  have hB : B < 1 := by
    apply (mul_lt_mul_iff_right₀ (ha.trans hu)).mp
    rw [hp, mul_one]
    exact hl.trans_lt hu
  have ht := mul_pos (sub_pos.mpr hu) (sub_pos.mpr (hB.trans_le hl))
  apply (mul_lt_mul_iff_right₀ ha).mp
  linarith only [ht, hp, hm, congrArg (a * ·) hs]

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {5} ℚ K] {ξ : K}

/-- Choose the orientation in which 1 + ξ has absolute value greater than one. -/
theorem large_embedding (hξ : IsPrimitiveRoot ξ 5) :
    ∃ σ : K →ₐ[ℚ] ℂ, 1 < ‖1 + σ ξ‖ := by
  let σ : K →ₐ[ℚ] ℂ := IsSepClosed.lift
  have hζ : IsPrimitiveRoot (σ ξ) 5 := hξ.map_of_injective σ.injective
  have hs := (fifth_unit_lengths hζ).1
  by_cases h : 1 < ‖1 + σ ξ‖
  · exact ⟨σ, h⟩
  obtain ⟨e,he⟩ := fifth_embeddings hξ hζ
  refine ⟨e 1, ?_⟩
  rw [he]
  change 1 < ‖1 + σ ξ ^ 2‖
  by_contra! hh
  nlinarith only [hs, not_lt.mp h, hh, norm_nonneg (1 + σ ξ), norm_nonneg (1 + σ ξ ^ 2)]

/-- Reduction to the interval [1, ‖1 + σ ξ‖) forces the remaining unit to be a root. -/
theorem normalized_fifth_unit (hξ : IsPrimitiveRoot ξ 5) (σ : K →ₐ[ℚ] ℂ)
    (u : (𝓞 K)ˣ) (hl : 1 ≤ ‖σ (u : K)‖) (hu : ‖σ (u : K)‖ < ‖1 + σ ξ‖) :
    ∃ i : ℕ, (u : 𝓞 K) = hξ.toInteger ^ i ∨ (u : 𝓞 K) = -(hξ.toInteger ^ i) := by
  have hζ : IsPrimitiveRoot (σ ξ) 5 := hξ.map_of_injective σ.injective
  obtain ⟨a,ha⟩ := integral_coordinates hξ (u : 𝓞 K)
  refine short_fifth_root hξ.toInteger_isPrimitiveRoot ha u.ne_zero ?_
  have hs := fifth_unit_lengths hζ
  have hm := paired_unit_norm hξ hζ u ha
  rw [coordinates_eval hξ ha σ] at hl hu
  have ht := short_sum hs.1 hs.2 (one_le_pow₀ hl)
    (pow_lt_pow_left₀ hu (norm_nonneg _) (by decide)) hm
  have ht' : (fifthEnergy (a 0) (a 1) (a 2) (a 3) : ℝ) < 6 := by
    rw [← pair_energy hζ]
    linarith only [ht]
  exact_mod_cast ht'

/-- Every unit is a signed fifth root times an integer power of 1 + ξ. -/
theorem fifth_unit_decomposition (hξ : IsPrimitiveRoot ξ 5) (U : (𝓞 K)ˣ)
    (hU : (U : 𝓞 K) = 1 + hξ.toInteger) (u : (𝓞 K)ˣ) :
    ∃ (k : ℤ) (i : ℕ), (u : 𝓞 K) = ↑(U ^ k) * hξ.toInteger ^ i ∨
      (u : 𝓞 K) = ↑(U ^ k) * -(hξ.toInteger ^ i) := by
  obtain ⟨σ,hσ⟩ := large_embedding hξ
  have hξ' : algebraMap (𝓞 K) K hξ.toInteger = ξ := rfl
  have hU' : σ (U : K) = 1 + σ ξ := by rw [hU, map_add, map_one, hξ', map_add, map_one]
  have hu : 0 < ‖σ (u : K)‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr (NumberField.Units.coe_ne_zero u))
  obtain ⟨k,hl,hr⟩ := exists_mem_Ico_zpow hu hσ
  let v := u * U ^ (-k)
  have hv : ‖σ (v : K)‖ = ‖σ (u : K)‖ / ‖1 + σ ξ‖ ^ k := by
    dsimp only [v]
    rw [NumberField.Units.coe_mul, NumberField.Units.coe_zpow, map_mul, map_zpow₀,
      hU', norm_mul, norm_zpow, zpow_neg, div_eq_mul_inv]
  have hp : 0 < ‖1 + σ ξ‖ := zero_lt_one.trans hσ
  have hp' := zpow_pos hp k
  rw [zpow_add₀ hp.ne', zpow_one, mul_comm] at hr
  have hl' : 1 ≤ ‖σ (v : K)‖ := by rwa [hv, one_le_div hp']
  have hr' : ‖σ (v : K)‖ < ‖1 + σ ξ‖ := by rwa [hv, div_lt_iff₀ hp']
  obtain ⟨i,hi⟩ := normalized_fifth_unit hξ σ v hl' hr'
  have he : u = U ^ k * v := by
    dsimp only [v]
    rw [mul_left_comm, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  refine ⟨k,i,?_⟩
  rw [he, Units.val_mul]
  exact hi.imp (congrArg ((↑(U ^ k) : 𝓞 K) * ·)) (congrArg ((↑(U ^ k) : 𝓞 K) * ·))

end CyclotomicForms.Section11
