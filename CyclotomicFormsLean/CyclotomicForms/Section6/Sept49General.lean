import CyclotomicForms.Section6.SevenSymmetry
import CyclotomicForms.Section8.AtRoots

/-!
# From the two conjugation eigenspaces to all points of the cubic of value 49

The map to the Mordell curve sends swapping the two coordinates to negation.
For any point P, the sum and difference with its conjugate belong to the two
eigenspaces. Together they recover 2P. Reduction at 43 rules out nonzero
two-torsion, so the two eigenspaces suffice to prove invariance of P.
-/
namespace CyclotomicForms.Section6.Sept49General

open NumberField SevenSymmetry WeierstrassCurve.Affine
noncomputable section
open scoped Classical

local instance : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ

/-- Reduction is possible for a putative cube root since it is integral. -/
private theorem no_cube (x : K) : x^3 ≠ 1037232 := by
  intro he
  let z : 𝓞 K := ⟨x, IsIntegral.of_pow (by decide : 0 < 3)
    (by rw [he]; simpa using! (isIntegral_natCast (R := ℤ) (B := K) 1037232))⟩
  have hz : z^3 = 1037232 := by
    apply RingOfIntegers.coe_injective
    rw [map_pow,map_ofNat]
    exact he
  let : Fact (Nat.Prime 43) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ht : IsPrimitiveRoot (4 : ZMod 43) 7 :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide) (by decide))
  obtain ⟨f,_⟩ := exists_split_evaluation primitive (by decide : 7 ∣ 43-1) ht
  have hh := congrArg f hz
  rw [map_pow,map_ofNat] at hh
  exact (show ∀ a : ZMod 43, a^3 ≠ 1037232 by decide +kernel) _ hh

private def W : WeierstrassCurve.Affine ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := -1037232 }

private abbrev E := W.baseChange K

private theorem y_ne {x y : K} (h : y^2 = x^3 - 1037232) : y ≠ 0 := by
  rintro rfl
  apply no_cube x
  linear_combination -h

private theorem ns (x y : K) : E.Nonsingular x y ↔ y^2 = x^3 - 1037232 := by
  rw [nonsingular_iff',equation_iff]
  norm_num [E,W,sub_eq_add_neg]
  intro h
  exact .inr (y_ne (x := x) (by simpa [sub_eq_add_neg] using h))

private theorem neg_y (x y : K) : E.negY x y = -y := by
  simp [E,W,negY]

private theorem no_two (P : E.Point) (h : P = -P) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y hxy =>
    rw [Point.neg_some,Point.some.injEq,neg_y] at h
    exact (y_ne ((ns x y).mp hxy) (by linear_combination h.2 / 2)).elim

private abbrev S : E.Point →+ E.Point := Point.map (W' := W) sigma.toAlgHom
private abbrev C : E.Point →+ E.Point := Point.map (W' := W) kappa.toAlgHom

private theorem C_involution (P : E.Point) : C (C P) = P := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [C,Point.map_some,Point.map_some,Point.some.injEq]
    exact ⟨kappa_kappa x,kappa_kappa y⟩

private theorem sigma_cube (a : K) : sigma (sigma (sigma a)) = a := by
  have hh : sigma.toAlgHom.comp (sigma.toAlgHom.comp sigma.toAlgHom) = AlgHom.id ℚ K := by
    apply (primitive.powerBasis ℚ).algHom_ext
    rw [primitive.powerBasis_gen ℚ]
    change sigma (sigma (sigma root)) = root
    rw [sigma_apply,map_pow,sigma_apply,map_pow,map_pow,sigma_apply,
      ← pow_mul,← pow_mul,show 2*(2*2) = 7+1 by decide,pow_succ,primitive.pow_eq_one,one_mul]
  exact DFunLike.congr_fun hh a

private theorem fixed_square {a : K} (h : sigma (a^2) = a^2) : sigma a = a := by
  rw [map_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact h
  have he := sigma_cube a
  rwa [h,map_neg,h,neg_neg] at he

private theorem back {x y : K} (he : y^2 = x^3-1037232) (hx : x ≠ 0) :
    ((1764+y)/(6*x))^3 + ((1764-y)/(6*x))^3 = 49 := by
  rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero _ (mul_ne_zero (by norm_num) hx))]
  linear_combination 10584*he

private theorem fixed_coords
    (hr : ∀ a b : K, a^3+b^3=49 → kappa a=a → kappa b=b → sigma a=a)
    (ha : ∀ a b : K, a^3+b^3=49 → kappa a=b → sigma a=a)
    {x y : K} (he : y^2 = x^3-1037232) (hkx : kappa x = x)
    (hky : kappa y = y ∨ kappa y = -y) : sigma x = x ∧ sigma y = y := by
  suffices h : sigma x = x by
    exact ⟨h,fixed_square (by rw [he,map_sub,map_pow,h,map_ofNat])⟩
  by_cases hx : x = 0
  · rw [hx,map_zero]
  let a := (1764+y)/(6*x)
  let b := (1764-y)/(6*x)
  have hab : a^3+b^3 = 49 := back he hx
  have hba : b^3+a^3 = 49 := by rw [add_comm]; exact hab
  have hf : sigma a = a ∧ sigma b = b := by
    rcases hky with hy|hy
    · have hA : kappa a = a := by simp [a,map_div₀,map_ofNat,hkx,hy]
      have hB : kappa b = b := by simp [b,map_div₀,map_ofNat,hkx,hy]
      exact ⟨hr a b hab hA hB,hr b a hba hB hA⟩
    · have hA : kappa a = b := by simp [a,b,map_div₀,map_ofNat,hkx,hy,sub_eq_add_neg]
      have hB : kappa b = a := by rw [← hA,kappa_kappa]
      exact ⟨ha a b hab hA,ha b a hba hB⟩
  have hsum : a+b = 588/x := by unfold a b; field_simp; ring
  have hf' := congrArg sigma hsum
  rw [map_add,hf.1,hf.2,hsum,map_div₀,map_ofNat,
    div_eq_div_iff hx ((map_ne_zero_iff sigma sigma.injective).mpr hx)] at hf'
  exact mul_left_cancel₀ (by norm_num : (588:K) ≠ 0) hf'

private theorem fixed_eigen
    (hr : ∀ a b : K, a^3+b^3=49 → kappa a=a → kappa b=b → sigma a=a)
    (ha : ∀ a b : K, a^3+b^3=49 → kappa a=b → sigma a=a)
    (P : E.Point) (h : C P = P ∨ C P = -P) : S P = P := by
  cases P with
  | zero => rfl
  | some x y he =>
    rw [C,Point.map_some,Point.neg_some,Point.some.injEq,Point.some.injEq,neg_y] at h
    rw [S,Point.map_some,Point.some.injEq]
    exact fixed_coords hr ha ((ns x y).mp he) (h.elim And.left And.left)
      (h.elim (fun q ↦ .inl q.2) (fun q ↦ .inr q.2))

private theorem fixed_all
    (hr : ∀ a b : K, a^3+b^3=49 → kappa a=a → kappa b=b → sigma a=a)
    (ha : ∀ a b : K, a^3+b^3=49 → kappa a=b → sigma a=a)
    (P : E.Point) : S P = P := by
  have hp := fixed_eigen hr ha (P+C P) (.inl (by rw [map_add,C_involution,add_comm]))
  have hm := fixed_eigen hr ha (P-C P) (.inr (by rw [map_sub,C_involution,neg_sub]))
  have h := congrArg₂ (·+·) hp hm
  rw [← map_add,add_add_sub_cancel,map_add] at h
  apply sub_eq_zero.mp
  apply no_two
  rw [neg_sub,sub_eq_sub_iff_add_eq_add]
  exact h

/-- It suffices to fix the real points and the points exchanged by conjugation. -/
theorem of_two
    (hr : ∀ a b : K, a^3+b^3=49 → kappa a=a → kappa b=b → sigma a=a)
    (ha : ∀ a b : K, a^3+b^3=49 → kappa a=b → sigma a=a) :
    ∀ a b : K, a^3+b^3=49 → sigma a=a := by
  intro a b he
  have hs : a+b ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h] at he
    ring_nf at he
    norm_num at he
  let x := 588 / (a+b)
  let y := 1764*(a-b)/(a+b)
  have hxy : E.Nonsingular x y := by
    apply (ns x y).mpr
    unfold x y
    field_simp
    linear_combination 4148928*he
  have hf := fixed_all hr ha (Point.some x y hxy)
  rw [S,Point.map_some,Point.some.injEq] at hf
  change sigma x = x ∧ sigma y = y at hf
  have hA : a = (1764+y)/(6*x) := by
    unfold x y
    field_simp
    ring
  rw [hA,map_div₀,map_add,map_mul,map_ofNat,map_ofNat,hf.1,hf.2]

end
end CyclotomicForms.Section6.Sept49General
