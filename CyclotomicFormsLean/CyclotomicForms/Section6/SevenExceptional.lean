import CyclotomicForms.Section6.SevenDiagonalReal

/-! Two denominator checks for the cyclic cubic at p = 7. -/
namespace CyclotomicForms.Section6.SevenCyclic
variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K]
    {ξ u A B C Q : K}

theorem exceptional (hξ : IsPrimitiveRoot ξ 7) (hcu : ∀ a : K, a^3 ≠ u)
    (ha : A ≠ 0) (hb : B ≠ 0) (h : u*A^3+(1-u)*B^3 = C^3) (hd : A*C = B^2) :
    A = B ∧ C = B := by
  have hprod : (A^3-B^3)*(u*A^3+B^3) = 0 := by
    have h₀ := congrArg (fun t : K ↦ t^3) hd
    linear_combination A^3 * h + h₀
  rcases mul_eq_zero.mp hprod with h₀ | h₀
  · have h₁ := seven_cube_one hξ (a := A/B) (by
      rw [div_pow,sub_eq_zero.mp h₀,div_self (pow_ne_zero 3 hb)])
    have h₂ := (div_eq_one_iff_eq hb).mp h₁
    exact ⟨h₂,mul_left_cancel₀ ha (by rw [hd,h₂,sq])⟩
  · apply (hcu (-B/A) _).elim
    rw [div_pow,div_eq_iff (pow_ne_zero 3 ha)]
    linear_combination -h₀

theorem scale_action (hξ : IsPrimitiveRoot ξ 7) (σ : K ≃ₐ[ℚ] K)
    (hu : u ≠ 0) (hu' : u ≠ 1) (hs : σ u = (u-1)/u)
    (hq : Q^3*(u*(u-1))=49) :
    Q ≠ 0 ∧ σ Q = -u * Q := by
  have hn : Q ≠ 0 := by
    intro ho
    rw [ho] at hq
    norm_num at hq
  have h := congrArg σ hq
  simp only [map_mul,map_pow,map_sub,map_one,map_ofNat,hs] at h
  have hc : (σ Q)^3 = (-u*Q)^3 := by
    field_simp at h
    apply mul_right_cancel₀ (sub_ne_zero.mpr hu')
    linear_combination -h + u^2 * hq
  have hd : -u*Q ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hu) hn
  have ht := seven_cube_one hξ (a := σ Q/(-u*Q))
    (by rw [div_pow,hc,div_self (pow_ne_zero 3 hd)])
  exact ⟨hn,(div_eq_one_iff_eq hd).mp ht⟩

end CyclotomicForms.Section6.SevenCyclic
