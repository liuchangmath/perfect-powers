import CyclotomicForms.Section8.AtRoots

/-!
# §6. The coefficient of the cyclic cubic at 7

In terms of the original primitive root, the coefficient is an algebraic
integer: u = -ξ³-ξ⁵. At the split place ξ ↦ 21 in characteristic 43 it is
23, which has no cube root in the residue field.
-/
namespace CyclotomicForms.Section6
open NumberField

variable {K : Type*} [Field K] {ξ : K}

namespace SevenCyclicCoeff

private theorem sum_zero (hξ : IsPrimitiveRoot ξ 7) :
    1+ξ+ξ^2+ξ^3+ξ^4+ξ^5+ξ^6 = 0 := by
  simpa [Finset.sum_range_succ] using hξ.geom_sum_eq_zero (by decide)

private theorem power (hξ : IsPrimitiveRoot ξ 7) : (ξ^3)^6 = ξ^4 := by
  rw [← pow_mul,show 3*6 = 7*2+4 by decide,pow_add,pow_mul,hξ.pow_eq_one,one_pow,one_mul]

private theorem first (hξ : IsPrimitiveRoot ξ 7) :
    (ξ^3+ξ^4+1) * (-(ξ^3+ξ^5)) = ξ^4 := by
  linear_combination -ξ^3 * sum_zero hξ

private theorem second (hξ : IsPrimitiveRoot ξ 7) :
    (ξ^3+ξ^4)*(1- (-(ξ^3+ξ^5)))*ξ^2 = -1 := by
  linear_combination (1-ξ+ξ^5) * sum_zero hξ

private theorem t_ne (hξ : IsPrimitiveRoot ξ 7) : ξ^3+ξ^4 ≠ 0 := by
  intro he
  have h := second hξ
  rw [he,zero_mul,zero_mul] at h
  exact neg_ne_zero.mpr one_ne_zero h.symm

private theorem t_add_ne (hξ : IsPrimitiveRoot ξ 7) : ξ^3+ξ^4+1 ≠ 0 := by
  intro he
  have h := first hξ
  rw [he,zero_mul] at h
  exact pow_ne_zero 4 (hξ.ne_zero (by decide)) h.symm

private theorem u_eq (hξ : IsPrimitiveRoot ξ 7) :
    ξ^4/(ξ^3+ξ^4+1) = -(ξ^3+ξ^5) := by
  rw [div_eq_iff (t_add_ne hξ),mul_comm]
  exact (first hξ).symm

private theorem noncube [NumberField K] [IsCyclotomicExtension {7} ℚ K]
    (hξ : IsPrimitiveRoot ξ 7) (a : K) : a^3 ≠ -(ξ^3+ξ^5) := by
  intro he
  let b : 𝓞 K := -(hξ.toInteger^3+hξ.toInteger^5)
  have hb : a^3 = (b : K) := by
    change a^3 = algebraMap (𝓞 K) K (-(hξ.toInteger^3+hξ.toInteger^5))
    rw [map_neg,map_add,map_pow,map_pow]
    exact he
  let c : 𝓞 K := ⟨a, IsIntegral.of_pow (by decide : 0 < 3) (by rw [hb]; exact b.property)⟩
  have hc : c^3 = b := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_pow]
    exact hb
  let : Fact (Nat.Prime 43) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ht : IsPrimitiveRoot (21 : ZMod 43) 7 := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    exact orderOf_eq_prime (by decide) (by decide)
  obtain ⟨f,hf⟩ := exists_split_evaluation hξ (by decide : 7 ∣ 43-1) ht
  have hm := congrArg f hc
  simp only [b,map_neg,map_add,map_pow,hf] at hm
  exact (show ∀ z : ZMod 43, z^3 ≠ -(21^3+21^5) by decide +kernel) _ hm

private theorem equivariance [CharZero K] (hξ : IsPrimitiveRoot ξ 7) (σ : K ≃ₐ[ℚ] K)
    (hσ : σ ξ = ξ^2) (hn : -(ξ^3+ξ^5) ≠ 0) :
    σ (-(ξ^3+ξ^5)) = (-(ξ^3+ξ^5)-1)/(-(ξ^3+ξ^5)) := by
  rw [eq_div_iff hn,map_neg,map_add,map_pow,map_pow,hσ]
  linear_combination (1-ξ+ξ^3-ξ^4+ξ^5-ξ^6+ξ^7-ξ^8+ξ^9) * sum_zero hξ

private theorem scaling [CharZero K] (hξ : IsPrimitiveRoot ξ 7) :
    let t := ξ^3+ξ^4
    let u := -(ξ^3+ξ^5)
    (7*ξ^4/(-3+t+2*t^2))^3 * (u*(u-1)) = 49 := by
  let t := ξ^3+ξ^4
  let u := -(ξ^3+ξ^5)
  let D := -3+t+2*t^2
  have ht : t^3+t^2-2*t-1 = 0 := by
    unfold t
    linear_combination (-1+ξ-2*ξ^3+2*ξ^5+ξ^6) * sum_zero hξ
  have hd : D^3 = 7*(D-1) := by
    unfold D
    linear_combination (-1-18*t+4*t^2+8*t^3)*ht
  have hn : D ≠ 0 := by
    intro he
    rw [he] at hd
    norm_num at hd
  have hξu : ξ^5*(u*(u-1)) = D-1 := by
    unfold D t u
    linear_combination (4-4*ξ-ξ^3+ξ^5-2*ξ^6+2*ξ^7-ξ^8+ξ^9) * sum_zero hξ
  change (7*ξ^4/D)^3 * (u*(u-1)) = 49
  rw [div_pow,mul_pow,← pow_mul,show 4*3 = 7+5 by rfl,pow_add,hξ.pow_eq_one,one_mul,
    div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 3 hn),mul_assoc,hξu,hd]
  ring

end SevenCyclicCoeff

open SevenCyclicCoeff

theorem seven_cyclic_coeff [NumberField K] [IsCyclotomicExtension {7} ℚ K]
    (hξ : IsPrimitiveRoot ξ 7) (σ : K ≃ₐ[ℚ] K) (hσ : σ ξ = ξ^2) :
    let ν := ξ^3
    let t := ν+ν^6
    let u := ν^6/(t+1)
    u ≠ 0 ∧ u ≠ 1 ∧ (∀ a : K, a^3 ≠ u) ∧ σ u = (u-1)/u ∧
      ∃ Q : K, Q^3*(u*(u-1)) = 49 := by
  dsimp only
  rw [power hξ,u_eq hξ]
  have h := noncube hξ
  have hn : -(ξ^3+ξ^5) ≠ 0 := by simpa using (h 0).symm
  refine ⟨hn,by simpa using (h 1).symm,h,equivariance hξ σ hσ hn,?_⟩
  exact ⟨_,scaling hξ⟩

theorem seven_cyclic_equation {X Y Z : K} (hξ : IsPrimitiveRoot ξ 7)
    (he : let ν := ξ^3; let t := ν+ν^6; t*X^3-(t+1)*Y^3=t*(t+1)*Z^3) :
    let ν := ξ^3
    let t := ν+ν^6
    let u := ν^6/(t+1)
    u*(X/ξ)^3+(1-u)*(Y*ξ)^3=(Z/ξ^2)^3 := by
  dsimp only at he ⊢
  rw [power hξ] at he ⊢
  rw [u_eq hξ]
  let t := ξ^3+ξ^4
  let u := -(ξ^3+ξ^5)
  have hn := hξ.ne_zero (by decide)
  have hA : (t+1)*(u*(X/ξ)^3) = ξ*X^3 := by
    rw [← mul_assoc,show (t+1)*u = ξ^4 from first hξ]
    field_simp
  have hB : t*((1-u)*(Y*ξ)^3) = -ξ*Y^3 := by
    unfold t u
    linear_combination ξ*Y^3 * second hξ
  have hC : (Z/ξ^2)^3 = ξ*Z^3 := by
    rw [div_pow,div_eq_iff (pow_ne_zero 3 (pow_ne_zero 2 hn))]
    linear_combination -Z^3 * hξ.pow_eq_one
  rw [hC]
  apply mul_left_cancel₀ (mul_ne_zero (t_ne hξ) (t_add_ne hξ))
  change t*X^3-(t+1)*Y^3=t*(t+1)*Z^3 at he
  change t*(t+1)*(u*(X/ξ)^3+(1-u)*(Y*ξ)^3) = t*(t+1)*(ξ*Z^3)
  linear_combination t*hA+(t+1)*hB+ξ*he

end CyclotomicForms.Section6
