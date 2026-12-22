import CyclotomicForms.Section8.AtRoots

/-!
# §6. The diagonal cubic with associated Fermat cubic E(7)

A direct rational map and the inverse formula for a coordinate ratio
suffice, including the exceptional cases. Reality on E(7) stays explicit.
-/
namespace CyclotomicForms.Section6

open NumberField

variable {K : Type*} [Field K] [NumberField K] {ξ : K}

omit [NumberField K] in
theorem seven_trace_eq (hξ : IsPrimitiveRoot ξ 7) :
    let t := ξ + ξ⁻¹
    t^3+t^2-2*t-1 = 0 := by
  have hg : 1+ξ+ξ^2+ξ^3+ξ^4+ξ^5+ξ^6 = 0 := by
    simpa [Finset.sum_range_succ] using hξ.geom_sum_eq_zero (by decide)
  have hn := hξ.ne_zero (by decide)
  dsimp
  field_simp
  linear_combination hg

omit [NumberField K] in
private theorem parameter_eq {t : K} (ht : t^3+t^2-2*t-1 = 0) :
    let u := t^2+t-1
    let q := 2+t-t^2
    u*(u-1)*q^3 = 7 := by
  dsimp
  linear_combination (-9+18*t+19*t^2-17*t^3-12*t^4+7*t^5+2*t^6-t^7)*ht

omit [NumberField K] in
private theorem diagonal_seven_map {u A B C : K}
    (he : u*A^3 + (1-u)*B^3 = C^3) :
    (-C^2-u*A*B)^3 + (u*A^2+B*C)^3 = u*(u-1)*(A*C-B^2)^3 := by
  linear_combination (u^2*A^3-u*B^3+C^3+3*u*A*B*C)*he

variable [IsCyclotomicExtension {7} ℚ K]

/-- At the split prime 43 with ξ ↦ 4 the first coefficient is 24,
which is not a cube. -/
theorem seven_diagonal_noncube (hξ : IsPrimitiveRoot ξ 7) (a : K) :
    a^3 ≠ (ξ+ξ⁻¹)^2+(ξ+ξ⁻¹)-1 := by
  intro he
  have hi : ξ⁻¹ = ξ^6 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ',hξ.pow_eq_one])
  rw [hi] at he
  let t : 𝓞 K := hξ.toInteger + hξ.toInteger^6
  let b : 𝓞 K := t^2+t-1
  have hb : a^3 = (b : K) := by
    change a^3 = algebraMap (𝓞 K) K ((hξ.toInteger+hξ.toInteger^6)^2+
      (hξ.toInteger+hξ.toInteger^6)-1)
    rw [map_sub,map_add,map_one,map_pow,map_add,map_pow]
    exact he
  let c : 𝓞 K := ⟨a, IsIntegral.of_pow (by decide : 0 < 3) (by rw [hb]; exact b.property)⟩
  have hc : c^3 = b := by
    apply RingOfIntegers.ext
    change algebraMap (𝓞 K) K (c^3) = algebraMap (𝓞 K) K b
    rw [map_pow]
    exact hb
  let : Fact (Nat.Prime 43) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ht : IsPrimitiveRoot (4 : ZMod 43) 7 := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    exact orderOf_eq_prime (by decide) (by decide)
  obtain ⟨f,hf⟩ := exists_split_evaluation hξ (by decide : 7 ∣ 43-1) ht
  have hm := congrArg f hc
  simp only [b,t,map_sub,map_add,map_pow,map_one,hf] at hm
  exact (show ∀ z : ZMod 43, z^3 ≠ (4+4^6)^2+(4+4^6)-1 by decide +kernel) _ hm

/-- No nontrivial cube root of unity, by reduction at the split prime 29. -/
theorem seven_cube_one (hξ : IsPrimitiveRoot ξ 7) {a : K} (ha : a^3 = 1) : a = 1 := by
  by_contra hn
  have he : a^2+a+1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination ha
  let c : 𝓞 K := ⟨a, IsIntegral.of_pow (by decide : 0 < 3) (by rw [ha]; exact isIntegral_one)⟩
  have hc : c^2+c+1 = 0 := by
    apply RingOfIntegers.ext
    change algebraMap (𝓞 K) K (c^2+c+1) = algebraMap (𝓞 K) K 0
    rw [map_zero,map_add,map_add,map_one,map_pow]
    exact he
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ht : IsPrimitiveRoot (7 : ZMod 29) 7 := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    exact orderOf_eq_prime (by decide) (by decide)
  obtain ⟨f,_⟩ := exists_split_evaluation hξ (by decide : 7 ∣ 29-1) ht
  have hm := congrArg f hc
  simp only [map_zero,map_add,map_pow,map_one] at hm
  exact (show ∀ z : ZMod 29, z^2+z+1 ≠ 0 by decide +kernel) _ hm

omit [IsCyclotomicExtension {7} ℚ K] in
private theorem diagonal_ratio {u q A B C : K} (κ : K ≃ₐ[ℚ] K)
    (hr : ∀ a b : K, a^3+b^3=7 → κ a=a)
    (hg : u*(u-1)*q^3 = 7) (hn : ∀ a : K, a^3 ≠ u)
    (hr₃ : ∀ {a : K}, a^3 = 1 → a = 1)
    (hk : κ u = u) (hl : κ q = q) (hb : B ≠ 0)
    (he : u*A^3 + (1-u)*B^3 = C^3) : κ (A/B) = A/B := by
  have hq : q ≠ 0 := by intro h; rw [h] at hg; norm_num at hg
  let X := -C^2-u*A*B
  let Y := u*A^2+B*C
  let Z := A*C-B^2
  by_cases hz : Z = 0
  · have ht : (A^3-B^3)*(u*A^3+B^3)=0 := by
      unfold Z at hz
      linear_combination A^3*he + ((A*C)^2+A*C*B^2+B^4)*hz
    rcases mul_eq_zero.mp ht with h|h
    · have h1 : A/B = 1 := by
        apply hr₃
        rw [div_pow, div_eq_iff (pow_ne_zero 3 hb), one_mul]
        exact sub_eq_zero.mp h
      rw [h1,map_one]
    · have ha : A ≠ 0 := by
        intro ha
        rw [ha,zero_pow (by decide : 3 ≠ 0),mul_zero,zero_add] at h
        exact pow_ne_zero 3 hb h
      exfalso
      apply hn (-B/A)
      rw [div_pow, div_eq_iff (pow_ne_zero 3 ha)]
      linear_combination -h
  let U := X/Z
  let V := Y/Z
  have hf : U^3+V^3 = u*(u-1) := by
    unfold U V
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 3 hz)]
    exact diagonal_seven_map he
  have hUV : (U*q)^3+(V*q)^3=7 := by
    rw [mul_pow,mul_pow,← add_mul,hf,hg]
  have hU : κ U = U := by
    apply mul_right_cancel₀ hq
    simpa only [map_mul,hl] using hr _ _ hUV
  have hV : κ V = V := by
    apply mul_right_cancel₀ hq
    simpa only [map_mul,hl] using hr (V*q) (U*q) (by rw [add_comm]; exact hUV)
  have hid : A*(U*V+u) = B*(U-V^2) := by
    unfold U V
    field_simp
    unfold X Y Z
    ring
  have hd : U*V+u ≠ 0 := by
    intro h
    rw [h,mul_zero] at hid
    have ht := (mul_eq_zero.mp hid.symm).resolve_left hb
    apply hn (-V)
    linear_combination V*ht - h
  have ratio : A/B = (U-V^2) / (U*V+u) :=
    (div_eq_div_iff hb hd).mpr (by rw [hid,mul_comm B])
  rw [ratio,map_div₀,map_sub,map_pow,map_add,map_mul,hk,hU,hV]

theorem seven_real_ratio {A B C : K} (hξ : IsPrimitiveRoot ξ 7) (κ : K ≃ₐ[ℚ] K)
    (hκ : κ ξ = ξ^6) (hr : ∀ a b : K, a^3+b^3=7 → κ a=a) (hb : B ≠ 0)
    (he : let t := ξ+ξ⁻¹; (t+1)*A^3 - B^3 = t*C^3) : κ (A/B) = A/B := by
  let t := ξ+ξ⁻¹
  let u := t^2+t-1
  have hi : ξ⁻¹ = ξ^6 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hξ.pow_eq_one])
  have hf : κ t = t := by
    unfold t
    rw [map_add,map_inv₀,hκ,← hi,inv_inv,add_comm]
  have ht : t^3+t^2-2*t-1 = 0 := seven_trace_eq hξ
  have hn : t ≠ 0 := by intro hn; rw [hn] at ht; norm_num at ht
  have hd : u*A^3+(1-u)*B^3=C^3 := by
    apply mul_left_cancel₀ hn
    change (t+1)*A^3-B^3 = t*C^3 at he
    unfold u
    linear_combination he + (A^3-B^3)*ht
  refine diagonal_ratio κ hr (parameter_eq ht) (seven_diagonal_noncube hξ)
    (seven_cube_one hξ) ?_ ?_ hb hd
  · rw [map_sub,map_add,map_pow,hf,map_one]
  · rw [map_sub,map_add,map_pow,hf,map_ofNat]

end CyclotomicForms.Section6
