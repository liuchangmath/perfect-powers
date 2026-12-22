import CyclotomicForms.Section6.SevenDiagonalReal

/-!
# §6. Substitution in the two seventh cyclotomic cubics with Jacobian E(7)

The two triples use different conjugates of β. The second real-ratio
condition gives a product identity without choosing an embedding into ℂ.
-/
namespace CyclotomicForms.Section6

variable {K : Type*} [Field K] [NumberField K] {ξ β : K} {x y : ℤ} {d : ℚ}

private theorem plus_ne (hξ : IsPrimitiveRoot ξ 7) : 1+ξ ≠ 0 := by
  intro hh
  have he := hξ.pow_eq_one
  rw [show ξ = -1 by linear_combination hh] at he
  norm_num at he

private theorem plus_conj (hξ : IsPrimitiveRoot ξ 7) (κ : K ≃ₐ[ℚ] K) (hκ : κ ξ = ξ^6)
    (he : (x:K)+ξ*y = (d:K)*(1+ξ)*β^3) :
    ξ*x+(y:K) = (d:K)*(1+ξ)*(κ β)^3 := by
  have hk := congrArg κ he
  simp only [map_add,map_mul,map_intCast,map_ratCast,map_one,map_pow,hκ] at hk
  linear_combination ξ*hk - ((y:K)-(d:K)*(κ β)^3)*hξ.pow_eq_one

private theorem minus_conj (κ : K ≃ₐ[ℚ] K) (hκ : ξ*κ ξ = 1)
    (he : (x:K)+ξ*y = (1-ξ)*(d:K)*β^3) :
    ξ*x+(y:K) = -(1-ξ)*(d:K)*(κ β)^3 := by
  have hk := congrArg κ he
  simp only [map_add,map_mul,map_intCast,map_ratCast,map_one,map_pow,map_sub] at hk
  linear_combination ξ*hk - ((y:K)+(d:K)*(κ β)^3)*hκ

/-- The triple [β : κβ : σβ] for ε = 0 and h = 1. -/
theorem seven_diagonal_plus (hξ : IsPrimitiveRoot ξ 7) (σ κ : K ≃ₐ[ℚ] K)
    (hσ : σ ξ = ξ^2) (hκ : κ ξ = ξ^6) (hd : d ≠ 0)
    (he : (x:K)+ξ*y = (d:K)*(1+ξ)*β^3) :
    let t := ξ+ξ⁻¹
    (t+1)*β^3 - (κ β)^3 = t*(σ β)^3 := by
  have hd' : (d:K) ≠ 0 := by exact_mod_cast hd
  have hk := plus_conj hξ κ hκ he
  have hs := congrArg σ he
  simp only [map_add,map_mul,map_intCast,map_ratCast,map_one,map_pow,hσ] at hs
  have hn := hξ.ne_zero (by decide)
  dsimp
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hn (plus_ne hξ)) hd')
  linear_combination -(ξ^2+ξ+1)*he + ξ*hk + (1+ξ)*hs +
    (1+ξ)*(d:K)*(β^3-(σ β)^3)*(mul_inv_cancel₀ hn)

/-- The triple [σβ : β : σ²β] for ε = 1 and h = 0. -/
theorem seven_diagonal_minus (hξ : IsPrimitiveRoot ξ 7) (σ : K ≃ₐ[ℚ] K)
    (hσ : σ ξ = ξ^2) (hd : d ≠ 0)
    (he : (x:K)+ξ*y = (1-ξ)*(d:K)*β^3) :
    let t := ξ+ξ⁻¹
    (t+1)*(σ β)^3 - β^3 = t*(σ (σ β))^3 := by
  have hd' : (d:K) ≠ 0 := by exact_mod_cast hd
  have hs := congrArg σ he
  simp only [map_add,map_mul,map_intCast,map_ratCast,map_one,map_pow,map_sub,hσ] at hs
  have hs' := congrArg σ hs
  simp only [map_add,map_mul,map_intCast,map_ratCast,map_one,map_pow,map_sub,hσ] at hs'
  have hn := hξ.ne_zero (by decide)
  have hu : 1-ξ^2 ≠ 0 := by
    rw [show 1-ξ^2 = (1-ξ)*(1+ξ) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr (hξ.ne_one (by decide)).symm) (plus_ne hξ)
  dsimp
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hn hu) hd')
  linear_combination -(ξ^2+ξ+1)*hs + ξ*(1+ξ)*he + hs' +
    (1-ξ^2)*(d:K)*((σ β)^3-(σ (σ β))^3)*(mul_inv_cancel₀ hn)

private theorem plus_real (hξ : IsPrimitiveRoot ξ 7) (κ : K ≃ₐ[ℚ] K)
    (hκ : κ ξ = ξ^6) (hκκ : ∀ t, κ (κ t) = t) (hb : β ≠ 0)
    (he : (x:K)+ξ*y = (d:K)*(1+ξ)*β^3)
    (hr : κ (β/κ β) = β/κ β) : |x| = |y| := by
  have hk := plus_conj hξ κ hκ he
  have hkb := (map_ne_zero_iff κ κ.injective).mpr hb
  rw [map_div₀,hκκ,div_eq_div_iff hb hkb] at hr
  have ht : (κ β)^2 = β^2 := by simpa only [pow_two] using hr
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with hp|hp
  · rw [hp] at hk
    have hx : (x:K) = y := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr (hξ.ne_one (by decide)).symm)
      linear_combination he - hk
    rw [show x = y by exact_mod_cast hx]
  · rw [hp] at hk
    have hx : (x:K) = -(y:K) := by
      apply mul_left_cancel₀ (plus_ne hξ)
      linear_combination he + hk
    rw [show x = -y by exact_mod_cast hx,abs_neg]

private theorem minus_real (hξ : IsPrimitiveRoot ξ 7) (σ κ : K ≃ₐ[ℚ] K)
    (hσ : σ ξ = ξ^2) (hκ : κ ξ = ξ^6) (hb : β ≠ 0)
    (he : (x:K)+ξ*y = (1-ξ)*(d:K)*β^3)
    (hr : κ (σ β/β) = σ β/β) : |x| = |y| := by
  have hi : ξ*κ ξ = 1 := by rw [hκ,← pow_succ',hξ.pow_eq_one]
  have hi' : ξ^2*κ (ξ^2) = 1 := by rw [map_pow,← mul_pow,hi,one_pow]
  have hs := congrArg σ he
  simp only [map_add,map_mul,map_intCast,map_ratCast,map_one,map_pow,map_sub,hσ] at hs
  have hk := minus_conj κ hi he
  have hk' := minus_conj κ hi' hs
  have hkb := (map_ne_zero_iff κ κ.injective).mpr hb
  rw [map_div₀,div_eq_div_iff hkb hb] at hr
  have hr' := congrArg (fun a : K ↦ a^3) hr
  simp only [mul_pow] at hr'
  have hp : (ξ^2*x+(y:K))*((x:K)+ξ*y) = ((x:K)+ξ^2*y)*(ξ*x+(y:K)) := by
    rw [hk',hk,hs,he]
    linear_combination -(1-ξ^2)*(1-ξ)*(d:K)^2*hr'
  have ht : (x:K)^2 = (y:K)^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (hξ.ne_zero (by decide))
      (sub_ne_zero.mpr (hξ.ne_one (by decide))))
    linear_combination hp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with hx|hx
  · rw [show x = y by exact_mod_cast hx]
  · rw [show x = -y by exact_mod_cast hx,abs_neg]

variable [IsCyclotomicExtension {7} ℚ K] {ε h : ℕ}

/-- Both unit classes follow from the first-coordinate reality on E(7). -/
theorem cube_seven_diagonal (hξ : IsPrimitiveRoot ξ 7) (σ κ : K ≃ₐ[ℚ] K)
    (hσ : σ ξ = ξ^2) (hκ : κ ξ = ξ^6) (hκκ : ∀ t, κ (κ t) = t)
    (hr : ∀ a b : K, a^3+b^3=7 → κ a=a) (hd : d ≠ 0) (hb : β ≠ 0)
    (hc : (ε=0 ∧ h=1) ∨ (ε=1 ∧ h=0))
    (he : (x:K)+ξ*y = (1-ξ)^ε*(d:K)*(1+ξ)^h*β^3) : |x| = |y| := by
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [pow_zero,pow_one,one_mul] at he
    have ht := seven_diagonal_plus hξ σ κ hσ hκ hd he
    exact plus_real hξ κ hκ hκκ hb he
      (seven_real_ratio hξ κ hκ hr ((map_ne_zero_iff κ κ.injective).mpr hb) ht)
  · rw [pow_zero,pow_one,mul_one] at he
    have ht := seven_diagonal_minus hξ σ hσ hd he
    exact minus_real hξ σ κ hσ hκ hb he (seven_real_ratio hξ κ hκ hr hb ht)

end CyclotomicForms.Section6
