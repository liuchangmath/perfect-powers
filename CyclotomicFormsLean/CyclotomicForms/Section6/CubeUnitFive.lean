import CyclotomicForms.Section6.FiveCube
import CyclotomicForms.Section6.FiveCubeFilter

/-! The p = 5 assertion of Lemma 6.3, in the paper's normalization by 5^ε.
The argument works for every primitive fifth root in the number field. -/
namespace CyclotomicForms.Section6
open Section11

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {5} ℚ K]
  {ξ : K} {x y z : ℤ} {ε : ℕ}

omit [IsCyclotomicExtension {5} ℚ K] in
private theorem linear_ne (hs : IsSolution 5 x y z ε 3) (hξ : IsPrimitiveRoot ξ 5) :
    (x : K) + ξ * y ≠ 0 := by
  intro h
  have hx : (x : K) = ξ * ((-y : ℤ) : K) := by
    rw [Int.cast_neg, mul_neg]
    exact eq_neg_of_add_eq_zero_left h
  have hp : (x : K) ^ 5 = ((-y : ℤ) : K) ^ 5 := by rw [hx,mul_pow,hξ.pow_eq_one,one_mul]
  have he : x^5 = (-y)^5 := by exact_mod_cast hp
  exact hs.add_ne_zero (eq_neg_iff_add_eq_zero.mp ((by decide : Odd 5).pow_inj.mp he))

omit [NumberField K] [IsCyclotomicExtension {5} ℚ K] in
private theorem fifth_identity (hξ : IsPrimitiveRoot ξ 5) :
    (1-ξ)^4 * (1+ξ)^2 = 5 * ξ^3 := by
  have h : 1+ξ+ξ^2+ξ^3+ξ^4 = 0 := by
    simpa [Finset.sum_range_succ] using hξ.geom_sum_eq_zero (by decide)
  linear_combination (ξ^2-3*ξ+1)*h

theorem cube_unit_five (hs : IsSolution 5 x y z ε 3) (hξ : IsPrimitiveRoot ξ 5) :
    ∃ (h : ℕ) (β : K), (h = 0 ∨ h = 1) ∧ β ≠ 0 ∧
      ((x : K) + ξ*y) / 5^ε = (1+ξ)^h * β^3 := by
  obtain ⟨k,a,hk,ha⟩ := cube_descent hs
  have hc := cube_filter hs hk ha
  obtain ⟨ζ,hζ,h⟩ := ha
  obtain ⟨e,he⟩ := fifth_embeddings hξ hζ
  let b : K := ∑ j, (a j : K) * ξ^j.val
  have hm : (x : K) + ξ*y = (1-ξ)^ε * (1+ξ)^k * b^3 := by
    have he0 : (e 0).toRingHom ξ = ζ ^ ((0 : Fin 4).val + 1) := he 0
    apply (e 0).injective
    simp only [b, map_add,map_intCast,map_mul,map_sub,map_one,map_pow,map_sum,he0]
    exact h 0
  have hl : 1-ξ ≠ 0 := sub_ne_zero.mpr (hξ.ne_one (by decide)).symm
  have hu : 1+ξ ≠ 0 := by
    intro hz
    have hn := fifth_identity hξ
    rw [hz,zero_pow (by decide : 2 ≠ 0),mul_zero] at hn
    exact (mul_ne_zero (by norm_num : (5 : K) ≠ 0) (pow_ne_zero 3 (hξ.ne_zero (by decide)))) hn.symm
  have solved (i : ℕ) (v : K) (hi : i = 0 ∨ i = 1)
      (hv : ((x : K)+ξ*y)/5^ε = (1+ξ)^i*v^3) :
      ∃ (h : ℕ) (β : K), (h = 0 ∨ h = 1) ∧ β ≠ 0 ∧
        ((x : K) + ξ*y) / 5^ε = (1+ξ)^h * β^3 := by
    refine ⟨i,v,hi,?_,hv⟩
    intro hz
    subst v
    exact linear_ne hs hξ (by simpa using hv)
  rcases hc with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · exact solved 0 b (.inl rfl) (by simpa using hm)
  · exact solved 1 b (.inr rfl) (by simpa using hm)
  · apply solved 1 (ξ*b / ((1-ξ)*(1+ξ))) (.inr rfl)
    rw [hm]
    field_simp
    linear_combination b^3 * (fifth_identity hξ)
  · apply solved 0 (ξ*b / (1-ξ)) (.inl rfl)
    rw [hm]
    field_simp
    linear_combination b^3 * (fifth_identity hξ)

end CyclotomicForms.Section6
