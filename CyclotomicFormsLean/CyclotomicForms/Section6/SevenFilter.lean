import CyclotomicForms.Section6.SevenFilterRing

/-! # §6. The cubic residue filter at 3 in the seventh cyclotomic field

The six integral coordinates of γ modulo 3 determine γ³ modulo 9.
A primitive pair (x,y) therefore satisfies one of three congruence conditions.
-/

namespace CyclotomicForms.Section6
open NumberField

namespace SevenFilter

private def correction (b t : V) : V :=
  ((b.power 2).prod t).plus (((b.prod (t.power 2)).plus (t.power 3)).scale 3)

private theorem lift_at {R : Type*} [CommRing R] [IsDomain R] {w : R}
    (hw : IsPrimitiveRoot w 7) (b t : V) :
    (b.atRoot w + 3 * t.atRoot w)^3 =
      b.cube.atRoot w + 9 * (correction b t).atRoot w := by
  simp only [V.cube, correction, plus_at, scale_at, prod_at hw, power_at hw]
  push_cast
  ring

private def rem3 (n : ℤ) : Fin 3 := ⟨(n % 3).toNat, by omega⟩
private def residues (v : V) : V :=
  ⟨rem3 v.a, rem3 v.b, rem3 v.c, rem3 v.d, rem3 v.e, rem3 v.f⟩
private def quotient (v : V) : V :=
  ⟨v.a / 3, v.b / 3, v.c / 3, v.d / 3, v.e / 3, v.f / 3⟩

private theorem split_coeffs (v : V) :
    v = (residues v).plus ((quotient v).scale 3) := by
  cases v
  simp only [residues, rem3, V.plus, quotient, V.scale, V.mk.injEq]
  omega

private theorem lift9 {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K]
    {ξ : K} {x y : ℤ} {ε a b : ℕ} {γ : 𝓞 K} (hξ : IsPrimitiveRoot ξ 7)
    (he : (x:K) + ξ*y = (1-ξ)^ε * ((1+ξ)^a * (1+ξ+ξ^2)^b) * (γ:K)^3) :
    ∃ u t : V, V.mk x y 0 0 0 0 =
      ((factor ε a b).prod (residues u).cube).plus (t.scale 9) := by
  obtain ⟨u,hu⟩ := represent hξ γ
  refine ⟨u,(factor ε a b).prod (correction (residues u) (quotient u)),ext_at hξ ?_⟩
  have hw := hξ.toInteger_isPrimitiveRoot
  have he' : (x:𝓞 K) + hξ.toInteger*y = (1-hξ.toInteger)^ε *
      ((1+hξ.toInteger)^a * (1+hξ.toInteger+hξ.toInteger^2)^b) * γ^3 := by
    apply (IsFractionRing.injective (𝓞 K) K)
    simp only [map_add,map_sub,map_mul,map_pow,map_one,map_intCast]
    exact he
  have hxy : (V.mk x y 0 0 0 0).atRoot hξ.toInteger =
      (x:𝓞 K) + hξ.toInteger * y := by simp [V.atRoot,mul_comm]
  rw [split_coeffs u, plus_at, scale_at, Int.cast_ofNat] at hu
  rw [hxy, he', hu]
  simp only [lift_at hw, plus_at, scale_at, prod_at hw, factor_at hw, Int.cast_ofNat]
  ring

private theorem transfer {x y z : ℤ} {ε a b : ℕ} {v t : V}
    (hs : IsSolution 7 x y z ε 3) (he : V.mk x y 0 0 0 0 = v.plus (t.scale 9))
    (ht : 9 ∣ v.c → 9 ∣ v.d → 9 ∣ v.e → 9 ∣ v.f →
      (3 ∣ v.a ∧ 3 ∣ v.b) ∨ rows ε a b v.a v.b) :
    rows ε a b x y := by
  simp only [V.plus, V.scale, V.mk.injEq] at he
  rcases ht (by omega) (by omega) (by omega) (by omega) with h | h
  · have hu := (Int.isCoprime_iff_gcd_eq_one.mpr hs.hcop).isUnit_of_dvd'
      (x := 3) (by omega) (by omega)
    norm_num [Int.isUnit_iff] at hu
  · unfold rows at h ⊢
    omega

end SevenFilter

open SevenFilter

theorem seven_cube_filter_exact {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K]
    {ξ : K} {x y z : ℤ} {ε a b : ℕ} {γ : 𝓞 K}
    (hs : IsSolution 7 x y z ε 3) (hξ : IsPrimitiveRoot ξ 7) (ha : a < 3) (hb : b < 3)
    (he : (x:K) + ξ*y = (1-ξ)^ε * ((1+ξ)^a * (1+ξ+ξ^2)^b) * (γ:K)^3) :
    (ε = 0 ∧ (a+3-b)%3 = 0 ∧ (9 ∣ x ∨ 9 ∣ y)) ∨
    (ε = 0 ∧ (a+3-b)%3 = 1 ∧ 9 ∣ x-y) ∨
    (ε = 1 ∧ (a+3-b)%3 = 0 ∧ 9 ∣ x+y) := by
  obtain ⟨u,t,ht⟩ := lift9 hξ he
  have hε := hs.hε
  exact transfer hs ht (table ⟨ε, by omega⟩ ⟨a, ha⟩ ⟨b, hb⟩
    (rem3 u.a) (rem3 u.b) (rem3 u.c) (rem3 u.d) (rem3 u.e) (rem3 u.f))

theorem seven_cube_filter {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K]
    {ξ : K} {x y z : ℤ} {ε a b : ℕ} {γ : 𝓞 K}
    (hs : IsSolution 7 x y z ε 3) (hξ : IsPrimitiveRoot ξ 7) (ha : a < 3) (hb : b < 3)
    (he : (x:K) + ξ*y = (1-ξ)^ε * ((1+ξ)^a * (1+ξ+ξ^2)^b) * (γ:K)^3) :
    (a+3-b)%3 = 0 ∨ (ε=0 ∧ (a+3-b)%3 = 1) := by
  rcases seven_cube_filter_exact hs hξ ha hb he with ⟨_,h,_⟩ | ⟨hε,h,_⟩ | ⟨_,h,_⟩
  · exact Or.inl h
  · exact Or.inr ⟨hε,h⟩
  · exact Or.inl h

end CyclotomicForms.Section6
