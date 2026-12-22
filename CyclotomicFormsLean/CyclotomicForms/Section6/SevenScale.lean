import CyclotomicForms.Section6.SevenFixed

/-! Absorbing the product UV into a rational multiple of a cube.
This step goes from the two Dirichlet exponents to the one exponent h
used in the diagonal cubic equations of Section 6. -/
namespace CyclotomicForms.Section6
variable {K : Type*} [Field K] [CharZero K] {ξ : K}

omit [CharZero K] in
set_option maxHeartbeats 600000 in
theorem seven_unit_product (h : IsPrimitiveRoot ξ 7) :
    ∃ w : K, w^3 = 7*((1+ξ)*(1+ξ+ξ^2)) := by
  have hs : 1+ξ+ξ^2+ξ^3+ξ^4+ξ^5+ξ^6 = 0 := by
    simpa [Finset.sum_range_succ] using h.geom_sum_eq_zero (by decide)
  let U := (1+ξ)*(1+ξ+ξ^2)
  have hr : -ξ*(1-ξ)^6*U^2 = 7 := by
    unfold U
    linear_combination (-7+6*ξ+3*ξ^2-ξ^3-3*ξ^4-ξ^5+3*ξ^6-ξ^7) * hs
  refine ⟨-ξ^5*(1-ξ)^2*U,?_⟩
  have he : (ξ^5)^3 = ξ := by
    rw [← pow_mul,show 5*3=7*2+1 by decide,pow_succ,pow_mul,h.pow_eq_one,one_pow,one_mul]
  rw [mul_pow,mul_pow,(by decide : Odd 3).neg_pow,he]
  change _ = 7*U
  linear_combination U * hr

private theorem rescale {U V w : K} {a b r : ℕ} (hu : U ≠ 0) (hw : w^3 = 7*(U*V))
    (h : a = b + r ∨ a+3 = b+r) :
    ∃ t : K, U^a * V^b = ((7:K)^b)⁻¹ * U^r * t^3 := by
  have hp : ((7:K)^b) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h₀ : U^(b+r) * V^b = ((7:K)^b)⁻¹ * U^r * (w^b)^3 := by
    rw [← pow_mul,Nat.mul_comm b 3,pow_mul,hw,mul_pow,mul_pow,pow_add]
    field_simp
  rcases h with h|h
  · exact ⟨w^b,by rw [h,h₀]⟩
  · refine ⟨w^b/U,?_⟩
    rw [← h, pow_add] at h₀
    rw [div_pow,← mul_div_assoc,← h₀]
    field_simp

theorem seven_scale {x y z : ℤ} {ε a b : ℕ} {γ : K}
    (hs : IsSolution 7 x y z ε 3) (hξ : IsPrimitiveRoot ξ 7) (ha : a < 3) (hb : b < 3)
    (hrow : (a+3-b)%3 = 0 ∨ (ε=0 ∧ (a+3-b)%3 = 1))
    (he : (x:K)+ξ*y = (1-ξ)^ε * ((1+ξ)^a * (1+ξ+ξ^2)^b) * γ^3) :
    ∃ (h : ℕ) (d : ℚ) (β : K), (h=0 ∨ (ε=0 ∧ h=1)) ∧ d ≠ 0 ∧ β ≠ 0 ∧
      (x:K)+ξ*y = (1-ξ)^ε * (d:K) * (1+ξ)^h * β^3 := by
  have hz : (x:K)+ξ*y ≠ 0 := by
    intro h
    have hx : (x : K) = ξ * ((-y : ℤ) : K) := by
      rw [Int.cast_neg,mul_neg]
      exact eq_neg_of_add_eq_zero_left h
    have hp : (x:K)^7 = ((-y:ℤ):K)^7 := by rw [hx,mul_pow,hξ.pow_eq_one,one_mul]
    have hp' : x^7 = (-y)^7 := by exact_mod_cast hp
    exact hs.add_ne_zero (eq_neg_iff_add_eq_zero.mp ((by decide : Odd 7).pow_inj.mp hp'))
  have hu : 1+ξ ≠ 0 := by
    intro h
    have h' := hξ.pow_eq_one
    rw [eq_neg_of_add_eq_zero_right h] at h'
    norm_num at h'
  obtain ⟨w,hw⟩ := seven_unit_product hξ
  let r := (a+3-b)%3
  obtain ⟨t,ht⟩ := rescale (a := a) (b := b) (r := r) hu hw (by unfold r; omega)
  have hh : (x:K)+ξ*y = (1-ξ)^ε * (((7:K)^b)⁻¹) * (1+ξ)^r * (t*γ)^3 := by
    rw [he,ht,mul_pow]
    ring
  refine ⟨r,((7:ℚ)^b)⁻¹,t*γ,hrow,by positivity,?_,?_⟩
  · intro h
    exact hz (by simpa [h] using hh)
  · push_cast
    exact hh
end CyclotomicForms.Section6
