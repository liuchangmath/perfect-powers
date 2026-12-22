import CyclotomicForms.Section6.SevenSymmetry

/-! The simultaneous fixed field of ζ ↦ ζ² and ζ ↦ ζ⁻¹ in ℚ(ζ₇). -/

namespace CyclotomicForms.Sept
open Section6.SevenSymmetry

local instance : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ

/-- The possible nonzero exponents of a conjugate are 1, 2, 4 and their negatives. -/
private theorem fixed_all {b : K} (hs : sigma b = b) (hc : kappa b = b)
    (f : K ≃ₐ[ℚ] K) : f b = b := by
  have eq_on_root (g : K →ₐ[ℚ] K) (hg : g root = f root) (hb : g b = b) : f b = b := by
    have he : g = f.toAlgHom := by
      apply (primitive.powerBasis ℚ).algHom_ext
      rw [primitive.powerBasis_gen ℚ]
      exact hg
    exact (DFunLike.congr_fun he b).symm.trans hb
  obtain ⟨i,hi,hf⟩ := primitive.eq_pow_of_pow_eq_one
    (show (f root)^7 = 1 by rw [← map_pow,primitive.pow_eq_one,map_one])
  have hp : 0 < i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hf
    exact primitive.ne_one (by decide) (f.injective (hf.symm.trans (map_one f).symm))
  interval_cases i
  · exact eq_on_root (AlgHom.id ℚ K) (by rw [pow_one] at hf; exact hf) rfl
  · exact eq_on_root sigma.toAlgHom (sigma_apply.trans hf) hs
  · apply eq_on_root (kappa.toAlgHom.comp (sigma.toAlgHom.comp sigma.toAlgHom))
    · change kappa (sigma (sigma root)) = f root
      rw [sigma_apply,map_pow,sigma_apply,map_pow,map_pow,kappa_apply,← pow_mul,
        ← pow_mul,show 6*2*2 = 7*3+3 by decide,pow_add,pow_mul,primitive.pow_eq_one,
        one_pow,one_mul,hf]
    · change kappa (sigma (sigma b)) = b
      rw [hs,hs,hc]
  · apply eq_on_root (sigma.toAlgHom.comp sigma.toAlgHom)
    · change sigma (sigma root) = f root
      rw [sigma_apply,map_pow,sigma_apply,← pow_mul]
      exact hf
    · change sigma (sigma b) = b
      rw [hs,hs]
  · apply eq_on_root (kappa.toAlgHom.comp sigma.toAlgHom)
    · change kappa (sigma root) = f root
      rw [sigma_apply,map_pow,kappa_apply,← pow_mul,show 6*2 = 7+5 by decide,
        pow_add,primitive.pow_eq_one,one_mul,hf]
    · change kappa (sigma b) = b
      rw [hs,hc]
  · exact eq_on_root kappa.toAlgHom (kappa_apply.trans hf) hc

theorem fixed_rat {b : K} (hs : sigma b = b) (hc : kappa b = b) : ∃ q : ℚ, b = (q:K) := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {7} ℚ K
  have h : b ∈ Set.range (algebraMap ℚ K) :=
    (IsGalois.mem_range_algebraMap_iff_fixed b).mpr (fixed_all hs hc)
  obtain ⟨q,hq⟩ := h
  exact ⟨q,hq.symm⟩

end CyclotomicForms.Sept
