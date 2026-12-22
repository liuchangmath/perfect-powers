import CyclotomicForms.Section6.SevenSymmetry

/-! Sums of squares in the fixed field of complex conjugation. -/

namespace CyclotomicForms.Sept
open Section6.SevenSymmetry
open scoped ComplexConjugate

local instance : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ

private theorem embed_kappa (f : K →ₐ[ℚ] ℂ) (a : K) :
    f (kappa a) = conj (f a) := by
  have hf : f.comp kappa.toAlgHom = (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp f := by
    apply (primitive.powerBasis ℚ).algHom_ext
    rw [primitive.powerBasis_gen ℚ]
    change f (kappa root) = conj (f root)
    rw [kappa_apply,map_pow]
    have hw : IsPrimitiveRoot (f root) 7 := primitive.map_of_injective f.injective
    apply mul_left_cancel₀ (hw.ne_zero (by decide))
    rw [Complex.mul_conj',hw.norm'_eq_one (by decide),Complex.ofReal_one,one_pow,
      ← pow_succ',hw.pow_eq_one]
  exact DFunLike.congr_fun hf a

theorem positive {a b c : K} (ha : kappa a = a) (hb : kappa b = b) (hc : kappa c = c) :
    a^2+b^2+c^2 ≠ -343 := by
  let f : K →ₐ[ℚ] ℂ := IsSepClosed.lift
  have hsq (x : K) (hx : kappa x = x) : 0 ≤ (f (x^2)).re := by
    have h : conj (f x) = f x := (embed_kappa f x).symm.trans (congrArg f hx)
    rw [map_pow,sq]
    calc
      0 ≤ ‖f x‖^2 := sq_nonneg _
      _ = (f x * f x).re := by
        have hm := Complex.mul_conj' (f x)
        rw [h] at hm
        rw [hm,← Complex.ofReal_pow,Complex.ofReal_re]
  intro he
  have hn := congrArg (fun z : K => (f z).re) he
  simp only [map_add,map_neg,map_ofNat,Complex.add_re,Complex.neg_re] at hn
  rw [show (343:ℂ).re = 343 by norm_cast] at hn
  linarith [hsq a ha,hsq b hb,hsq c hc]

end CyclotomicForms.Sept
