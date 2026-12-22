import CyclotomicForms.Section6.CubeSevenCurves
import CyclotomicForms.Section8.AtRoots

/-! Integral form of the seventh cyclotomic cubic descent. The power
of 7 clearing the rational scalar is common to every split evaluation. -/
namespace CyclotomicForms.Section8.CubeSplit
open NumberField Section6 Section6.SevenSymmetry
local instance : IsCyclotomicExtension {7} ℚ SevenSymmetry.K :=
  CyclotomicField.isCyclotomicExtension 7 ℚ

variable {x y z : ℤ} {ε h p : ℕ}

def Factor (x y : ℤ) (ε h : ℕ) : Prop :=
  ∃ (b : ℕ) (γ : 𝓞 K),
    ((x : 𝓞 K)+primitive.toInteger*y)*7^b =
      (1-primitive.toInteger)^ε*(1+primitive.toInteger)^h*γ^3

private theorem integral_product : ∃ w : 𝓞 K,
    w^3 = 7*((1+primitive.toInteger)*(1+primitive.toInteger+primitive.toInteger^2)) := by
  obtain ⟨w,hw⟩ := seven_unit_product primitive
  let v : 𝓞 K := 7*((1+primitive.toInteger)*(1+primitive.toInteger+primitive.toInteger^2))
  have hc : w^3 = (v : K) := by
    change w^3 = algebraMap (𝓞 K) K (7*((1+primitive.toInteger)*
      (1+primitive.toInteger+primitive.toInteger^2)))
    rw [map_mul,map_ofNat,map_mul,map_add,map_one,map_add,map_add,map_one,map_pow]
    exact hw
  let β : 𝓞 K := ⟨w, IsIntegral.of_pow (by decide : 0 < 3)
    (by rw [hc]; exact v.property)⟩
  refine ⟨β, RingOfIntegers.ext ?_⟩
  change algebraMap (𝓞 K) K (β^3) = (v : K)
  rw [map_pow]
  exact hc

private theorem rescale {R : Type*} [CommRing R] {U V w : R} {a b r : ℕ}
    (hu : IsUnit U) (hw : w^3 = 7*(U*V)) (h : a = b+r ∨ a+3 = b+r) :
    ∃ t : R, U^a * V^b * 7^b = U^r * t^3 := by
  have h₀ : U^(b+r) * V^b * 7^b = U^r * (w^b)^3 := by
    rw [← pow_mul,Nat.mul_comm b 3,pow_mul,hw,mul_pow,mul_pow,pow_add]
    ring
  rcases h with h|h
  · exact ⟨w^b,by rw [h,h₀]⟩
  · obtain ⟨d,hd⟩ := hu.exists_right_inv
    refine ⟨w^b*d,?_⟩
    rw [← h, pow_add] at h₀
    rw [mul_pow, ← mul_assoc, ← h₀]
    calc
      _ = U^a * V^b * 7^b * (U*d)^3 := by rw [hd,one_pow,mul_one]
      _ = _ := by ring

theorem cube_factor (hs : IsSolution 7 x y z ε 3) :
    ∃ h : ℕ, (h=0 ∨ (ε=0 ∧ h=1)) ∧ Factor x y ε h ∧
      (ε=1 → 7 ∣ x+y ∧ 9 ∣ x+y) ∧ (ε=0 → h=1 → 9 ∣ x-y) ∧
      (ε=0 → h=0 → 9 ∣ x ∨ 9 ∣ y) := by
  obtain ⟨u,c,hc⟩ := hs.cyclotomic_factor_seven primitive
  obtain ⟨a,b,g,ha,hb,hg⟩ := seven_cube_units primitive u
  rw [hg] at hc
  have he : (x:K)+root*y = (1-root)^ε * ((1+root)^a * (1+root+root^2)^b) *
      ((g*c:𝓞 K):K)^3 := by
    have ht := congrArg (algebraMap (𝓞 K) K) hc
    simp only [map_add,map_sub,map_mul,map_intCast,map_one,map_pow] at ht
    rw [mul_comm root]
    change (x:K)+(y:K)*((primitive.toInteger:𝓞 K):K) = _
    rw [show ((primitive.toInteger:𝓞 K):K) = algebraMap (𝓞 K) K primitive.toInteger from rfl,ht]
    change ((1+root)^a * (1+root+root^2)^b * (g:K)^3 * (c:K)^3) * (1-root)^ε = _
    rw [show ((g*c:𝓞 K):K) = (g:K)*(c:K) from rfl,mul_pow]
    ring
  have rows := seven_cube_filter_exact hs primitive ha hb he
  obtain ⟨U,_,hU,_⟩ := SevenUnit.explicit_units primitive.toInteger_isPrimitiveRoot
  obtain ⟨w,hw⟩ := integral_product
  let r := (a+3-b)%3
  obtain ⟨t,ht⟩ := rescale (a := a) (b := b) (r := r) ⟨U,hU⟩ hw (by unfold r; omega)
  refine ⟨r,by unfold r; omega,⟨b,t*(g*c),?_⟩,?_,?_,?_⟩
  · rw [mul_comm primitive.toInteger (y : 𝓞 K),hc,mul_pow,mul_pow]
    linear_combination (1-primitive.toInteger)^ε * g^3 * c^3 * ht
  · intro h
    refine ⟨by simpa using hs.epsilon_eq_one_iff.mp h,by omega⟩
  · unfold r
    omega
  · unfold r
    omega

variable [Fact p.Prime] {t s : ZMod p}

private theorem character_eq (hd : 21 ∣ p-1) {X Y T S G H : ZMod p} {b : ℕ}
    (hx : X * 7^b = T * G^3) (hy : Y * 7^b = S * H^3) :
    X = 0 ∨ Y = 0 ∨ (X*S)^((p-1)/3) = (Y*T)^((p-1)/3) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h₂ := Nat.le_of_dvd (by omega : 0 < p-1) hd
  have h₇ : (7:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (n := 7)]
    exact fun h ↦ (Nat.not_le_of_gt (by omega : 7 < p))
      (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have h₇b := pow_ne_zero b h₇
  by_cases hX : X = 0
  · exact .inl hX
  by_cases hY : Y = 0
  · exact .inr (.inl hY)
  right
  right
  have hG : G ≠ 0 := by
    intro h
    exact mul_ne_zero hX h₇b (by simpa [h] using hx)
  have hH : H ≠ 0 := by
    intro h
    exact mul_ne_zero hY h₇b (by simpa [h] using hy)
  have cube {w : ZMod p} (hw : w ≠ 0) : (w^3)^((p-1)/3) = 1 := by
    rw [← pow_mul,show 3*((p-1)/3)=p-1 by omega,ZMod.pow_card_sub_one_eq_one hw]
  apply mul_right_cancel₀ (pow_ne_zero ((p-1)/3) h₇b)
  rw [← mul_pow,← mul_pow,mul_right_comm X,mul_right_comm Y,hx,hy]
  simp only [mul_pow,cube hG,cube hH,mul_one]
  ring

/-- All nonzero normalized evaluations have the same cubic character.
A vanishing linear form must be allowed and has its own disjunct. -/
theorem cubic_character (hf : Factor x y ε h) (hd : 21 ∣ p-1)
    (ht : IsPrimitiveRoot t 7) (hs : IsPrimitiveRoot s 7) :
    (x:ZMod p)+t*y=0 ∨ (x:ZMod p)+s*y=0 ∨
    (((x:ZMod p)+t*y)*((1-s)^ε*(1+s)^h))^((p-1)/3) =
      (((x:ZMod p)+s*y)*((1-t)^ε*(1+t)^h))^((p-1)/3) := by
  obtain ⟨b,γ,hγ⟩ := hf
  obtain ⟨f,hf⟩ := exists_split_evaluation primitive (by omega : 7 ∣ p-1) ht
  obtain ⟨g,hg⟩ := exists_split_evaluation primitive (by omega : 7 ∣ p-1) hs
  have hx := congrArg f hγ
  have hy := congrArg g hγ
  simp only [map_add,map_sub,map_intCast,map_mul,map_pow,map_ofNat,map_one,hf,hg] at hx hy
  exact character_eq hd hx hy

end CyclotomicForms.Section8.CubeSplit
