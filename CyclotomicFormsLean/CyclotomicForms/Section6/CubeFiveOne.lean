import CyclotomicForms.Section6.CubeUnitFive
import CyclotomicForms.Section8.AtRoots

/-!
# The second quintic unit class for the cubic exponent

Only the reality of the first coordinate ratio on the diagonal cubic is
needed. No rank or torsion assertion about its Jacobian is assumed here.
-/
namespace CyclotomicForms.Section6

variable {K : Type*} [Field K] [NumberField K]
  {ξ β : K} {x y : ℤ} {ε : ℕ}

/-- The part of projective reality used in the case h = 1. -/
def CubeRealOne (ξ : K) (κ : K ≃ₐ[ℚ] K) : Prop :=
  ∀ A B C : K, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    (1+ξ+ξ⁻¹)^2*A^3 - (1+ξ+ξ⁻¹)*B^3 = C^3 → κ (A/B) = A/B

private theorem unit_ne (hξ : IsPrimitiveRoot ξ 5) : 1+ξ ≠ 0 := by
  intro hh
  have he := hξ.pow_eq_one
  rw [show ξ = -1 by linear_combination hh] at he
  norm_num at he

private theorem conjugate_eq (hξ : IsPrimitiveRoot ξ 5) (κ : K ≃ₐ[ℚ] K)
    (hκ : κ ξ = ξ^4) (he : ((x : K) + ξ*y) / 5^ε = (1+ξ)^1 * β^3) :
    ξ*x + (y : K) = (1+ξ) * (κ β)^3 * 5^ε := by
  have hc := congrArg κ he
  simp only [map_div₀,map_add,map_intCast,map_mul,map_pow,map_ofNat,map_one,hκ,pow_one] at hc
  have hd : (5:K)^ε ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    _ = ξ * ((x : K) + ξ^4*y) := by
      rw [mul_add, ← mul_assoc, ← pow_succ', hξ.pow_eq_one, one_mul]
    _ = _ := by
      rw [(div_eq_iff hd).mp hc, ← mul_assoc, ← mul_assoc, mul_add, ← pow_succ',
        hξ.pow_eq_one, mul_one, add_comm ξ]

/-- Substitution in the three conjugate formulas gives the diagonal cubic. -/
theorem cube_five_one_diagonal (hξ : IsPrimitiveRoot ξ 5) (σ κ : K ≃ₐ[ℚ] K)
    (hσ : σ ξ = ξ^2) (hκ : κ ξ = ξ^4)
    (he : ((x : K) + ξ*y) / 5^ε = (1+ξ)^1 * β^3) :
    (1+ξ+ξ⁻¹)^2*β^3 - (1+ξ+ξ⁻¹)*(κ β)^3 = (σ β)^3 := by
  let φ := 1+ξ+ξ⁻¹
  have hz : ξ ≠ 0 := hξ.ne_zero (by decide)
  have hφ : (1+ξ^2)*φ = ξ := by
    have hg : 1+ξ+ξ^2+ξ^3+ξ^4 = 0 := by
      simpa [Finset.sum_range_succ] using hξ.geom_sum_eq_zero (by decide)
    unfold φ
    apply mul_left_cancel₀ hz
    linear_combination hg + (1+ξ^2)*(mul_inv_cancel₀ hz)
  have hφ' : φ^2 = φ+1 := by
    apply mul_left_cancel₀ hz
    calc
      _ = ξ*φ + (1+ξ^2)*φ := by
        unfold φ
        linear_combination (1+ξ+ξ⁻¹)*(mul_inv_cancel₀ hz)
      _ = _ := by rw [hφ]; ring
  have hb := conjugate_eq hξ κ hκ he
  have hc := congrArg σ he
  simp only [map_div₀,map_add,map_intCast,map_mul,map_pow,map_ofNat,map_one,hσ,pow_one] at hc
  have hd : (5:K)^ε ≠ 0 := pow_ne_zero _ (by norm_num)
  have ha := (div_eq_iff hd).mp he
  rw [pow_one] at ha
  replace hc := (div_eq_iff hd).mp hc
  have hu : 1+ξ^2 ≠ 0 := left_ne_zero_of_mul (hφ ▸ hz)
  change φ^2*β^3 - φ*(κ β)^3 = (σ β)^3
  rw [hφ']
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (unit_ne hξ) hu) hd)
  linear_combination -(1+ξ^2+ξ)*ha + ξ*hb + (1+ξ)*hc +
    ((1+ξ)*5^ε*(β^3-(κ β)^3))*hφ

theorem cube_five_one (hξ : IsPrimitiveRoot ξ 5) (σ κ : K ≃ₐ[ℚ] K)
    (hσ : σ ξ = ξ^2) (hκ : κ ξ = ξ^4) (hκκ : ∀ t, κ (κ t) = t)
    (hr : CubeRealOne ξ κ) (hb : β ≠ 0)
    (he : ((x : K) + ξ*y) / 5^ε = (1+ξ)^1 * β^3) : |x| = |y| := by
  have hkb := (map_ne_zero_iff κ κ.injective).mpr hb
  have hsb := (map_ne_zero_iff σ σ.injective).mpr hb
  have h := hr _ _ _ hb hkb hsb (cube_five_one_diagonal hξ σ κ hσ hκ he)
  rw [map_div₀, hκκ, div_eq_div_iff hb hkb] at h
  have ht : (κ β)^2 = β^2 := by simpa only [pow_two] using h
  have hk := conjugate_eq hξ κ hκ he
  have ha := (div_eq_iff (pow_ne_zero ε (by norm_num : (5:K) ≠ 0))).mp he
  rw [pow_one] at ha
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with hp|hp
  · rw [hp] at hk
    have hx : (x : K) = y := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr (hξ.ne_one (by decide)).symm)
      linear_combination ha - hk
    rw [show x = y by exact_mod_cast hx]
  · rw [hp] at hk
    have hx : (x : K) = -(y : K) := by
      apply mul_left_cancel₀ (unit_ne hξ)
      linear_combination ha + hk
    rw [show x = -y by exact_mod_cast hx, abs_neg]


section Fermat

open NumberField

variable [IsCyclotomicExtension {5} ℚ K]

/-- At the place ξ ↦ 2 modulo 31 the golden unit is 19, a noncube. -/
theorem golden_unit_noncube (hξ : IsPrimitiveRoot ξ 5) (a : K) : a^3 ≠ 1+ξ+ξ⁻¹ := by
  intro he
  have hi : ξ⁻¹ = ξ^4 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hξ.pow_eq_one])
  rw [hi] at he
  let b : 𝓞 K := 1+hξ.toInteger+hξ.toInteger^4
  have hb : a^3 = (b : K) := by
    change a^3 = algebraMap (𝓞 K) K (1+hξ.toInteger+hξ.toInteger^4)
    rw [map_add,map_add,map_one,map_pow]
    exact he
  let c : 𝓞 K := ⟨a, IsIntegral.of_pow (by decide : 0 < 3) (by rw [hb]; exact b.property)⟩
  have hc : c^3 = b := by
    apply RingOfIntegers.ext
    change algebraMap (𝓞 K) K (c^3) = algebraMap (𝓞 K) K b
    rw [map_pow]
    exact hb
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ht : IsPrimitiveRoot (2 : ZMod 31) 5 := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    exact orderOf_eq_prime (by decide) (by decide)
  obtain ⟨f,hf⟩ := exists_split_evaluation hξ (by decide : 5 ∣ 31-1) ht
  have he' := congrArg f hc
  simp only [b,map_add,map_pow,map_one,hf] at he'
  exact (show ∀ t : ZMod 31, t^3 ≠ 1+2+2^4 by decide +kernel) _ he'

omit [NumberField K] [IsCyclotomicExtension {5} ℚ K] in
private theorem diagonal_to_fermat {φ A B C : K} (hg : φ^2 = φ+1)
    (he : φ^2*A^3-φ*B^3 = C^3) :
    (-C^2-φ^2*A*B)^3 + (φ^2*A^2+B*C)^3 = (φ*(A*C-B^2))^3 := by
  linear_combination (φ^4*A^3-φ^2*B^3+C^3+3*φ^2*A*B*C)*he +
    (-3*φ^2*A^2*B^2*C^2-φ^4*A^3*B^3+φ^2*A^3*C^3-B^3*C^3)*hg

omit [IsCyclotomicExtension {5} ℚ K] in
private theorem diagonal_ratio {φ A B C : K} (κ : K ≃ₐ[ℚ] K)
    (hr : ∀ a b : K, a^3+b^3=1 → κ a=a)
    (hg : φ^2 = φ+1) (hn : ∀ a : K, a^3 ≠ φ) (hk : κ φ = φ)
    (hb : B ≠ 0) (he : φ^2*A^3 - φ*B^3 = C^3) : κ (A/B) = A/B := by
  have hφ : φ ≠ 0 := by intro h; exact hn 0 (by simp [h])
  let X := -C^2-φ^2*A*B
  let Y := φ^2*A^2+B*C
  let Z := φ*(A*C-B^2)
  by_cases hz : Z = 0
  · have hac := (mul_eq_zero.mp hz).resolve_left hφ
    have ht : (A^3-B^3)*(φ^2*A^3+B^3)=0 := by
      linear_combination A^3*he + ((A*C)^2+A*C*B^2+B^4)*hac - A^3*B^3*hg
    apply hr _ 0
    rw [div_pow, zero_pow (by decide : 3 ≠ 0), add_zero, div_eq_iff (pow_ne_zero 3 hb), one_mul]
    rcases mul_eq_zero.mp ht with h|h
    · exact sub_eq_zero.mp h
    · exfalso
      apply hn (-φ*A/B)
      rw [div_pow, div_eq_iff (pow_ne_zero 3 hb)]
      linear_combination -φ*h
  let U := X/Z
  let V := Y/Z
  have hf : U^3+V^3 = 1 := by
    unfold U V
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 3 hz), one_mul]
    exact diagonal_to_fermat hg he
  have hid : A*(φ*(U*V+1)) = B*(U-φ*V^2) := by
    unfold U V
    field_simp
    unfold X Y Z
    ring
  have hd : U*V+1 ≠ 0 := by
    intro h
    rw [h,mul_zero,mul_zero] at hid
    have ht := (mul_eq_zero.mp hid.symm).resolve_left hb
    apply hn U
    linear_combination U^2*ht + φ*(U*V-1)*h
  have ratio : A/B = (U-φ*V^2) / (φ*(U*V+1)) :=
    (div_eq_div_iff hb (mul_ne_zero hφ hd)).mpr (by rw [hid,mul_comm B])
  rw [ratio,map_div₀,map_sub,map_mul,map_pow,map_mul,map_add,map_mul,map_one,hk,
    hr _ _ hf,hr V U (by rw [add_comm]; exact hf)]

/-- The Fermat cubic's real-point property suffices. The rational map has
coordinates [-C²-φ²AB : φ²A²+BC : φ(AC-B²)]. Its exceptional cases are
handled using the noncube property, without invoking a Jacobian isomorphism. -/
theorem cube_real_one_of_fermat (hξ : IsPrimitiveRoot ξ 5) (κ : K ≃ₐ[ℚ] K)
    (hκ : κ ξ = ξ^4) (hr : ∀ a b : K, a^3+b^3=1 → κ a=a) : CubeRealOne ξ κ := by
  have hi : ξ⁻¹ = ξ^4 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hξ.pow_eq_one])
  have hf : κ (1+ξ+ξ⁻¹) = 1+ξ+ξ⁻¹ := by
    rw [map_add,map_add,map_one,map_inv₀,hκ,← hi,inv_inv]
    ring
  have hg : (1+ξ+ξ⁻¹)^2 = (1+ξ+ξ⁻¹)+1 := by
    have hz : 1+ξ+ξ^2+ξ^3+ξ^4 = 0 := by
      simpa [Finset.sum_range_succ] using hξ.geom_sum_eq_zero (by decide)
    apply mul_left_cancel₀ (pow_ne_zero 2 (hξ.ne_zero (by decide)))
    linear_combination hz + (2*ξ^2+ξ+1+ξ*ξ⁻¹)*(mul_inv_cancel₀ (hξ.ne_zero (by decide)))
  intro A B C _ hb _ he
  exact diagonal_ratio κ hr hg (golden_unit_noncube hξ) hf hb he

/-- The h = 1 implication assuming only reality of the first coordinate
for affine K-points on the Fermat cubic. -/
theorem cube_five_one_of_fermat (hξ : IsPrimitiveRoot ξ 5) (σ κ : K ≃ₐ[ℚ] K)
    (hσ : σ ξ = ξ^2) (hκ : κ ξ = ξ^4) (hκκ : ∀ t, κ (κ t) = t)
    (hr : ∀ a b : K, a^3+b^3=1 → κ a=a) (hb : β ≠ 0)
    (he : ((x : K) + ξ*y) / 5^ε = (1+ξ)^1 * β^3) : |x| = |y| :=
  cube_five_one hξ σ κ hσ hκ hκκ (cube_real_one_of_fermat hξ κ hκ hr) hb he

end Fermat
end CyclotomicForms.Section6
