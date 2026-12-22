import CyclotomicForms.Section4.SeptDefs
import CyclotomicForms.Section4.SeptLocalData
import CyclotomicForms.Section6.SevenFilterRing

/-! The mod-four test for square classes at index seven. An integral power-basis
representative of b modulo two already determines b² modulo four. -/

namespace CyclotomicForms.Sept

open NumberField Section6.SevenSymmetry Section6.SevenFilter LocalData

local instance : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ

private theorem tv_at : tv.atRoot w = t := by
  have h : 1+w+w^2+w^3+w^4+w^5+w^6 = 0 := by
    simpa [Finset.sum_range_succ] using w_prim.geom_sum_eq_zero (by decide)
  simp [tv,V.atRoot,t]
  linear_combination -h

private theorem sv_at : sv.atRoot w = t^2 - 2 := by
  have h : w^12 = w^5 := by
    rw [show 12 = 7+5 by decide, pow_add, w_prim.pow_eq_one, one_mul]
  simp [sv,V.atRoot,t]
  linear_combination -h - 2 * w_prim.pow_eq_one

private theorem unit_at (i j k : ℕ) :
    (unitV i j k).atRoot w = (-1)^i * t^j * (t^2-2)^k := by
  rw [unitV,scale_at,prod_at w_prim,power_at w_prim,power_at w_prim,tv_at,sv_at]
  push_cast
  ring

private theorem target_at (A C : ℤ) :
    (target A C).atRoot w = (A : 𝓞 K) - alpha t * C := by
  rw [alpha,show t^2 = sv.atRoot w + 2 by rw [sv_at]; ring,← tv_at]
  simp [target,tv,sv,V.atRoot]
  ring

private def bit (n : ℤ) : Fin 2 := ⟨(n % 2).toNat, by omega⟩

private def parity (v : V) : V :=
  ⟨bit v.a, bit v.b, bit v.c, bit v.d, bit v.e, bit v.f⟩

private def half (v : V) : V :=
  ⟨v.a / 2, v.b / 2, v.c / 2, v.d / 2, v.e / 2, v.f / 2⟩

private theorem split_coeffs (v : V) : v = (parity v).plus ((half v).scale 2) := by
  cases v
  simp only [parity, bit, V.plus, half, V.scale, V.mk.injEq]
  omega

private theorem transfer {A C : ℤ} {i j k : ℕ} {u r : V}
    (hi : i < 2) (hj : j < 2) (hk : k < 2)
    (hm : (A % 4 = 1 ∧ C % 4 = 0) ∨ (A % 4 = 2 ∧ C % 4 = 1))
    (hv : target A C = ((unitV i j k).prod ((parity u).prod (parity u))).plus (r.scale 4)) :
    i = 0 ∧ j = 0 ∧ (k:ℤ) = C % 4 := by
  have ht := LocalData.table ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
    (bit u.a) (bit u.b) (bit u.c) (bit u.d) (bit u.e) (bit u.f)
  let v := (unitV i j k).prod ((parity u).prod (parity u))
  change target A C = v.plus (r.scale 4) at hv
  change (v.a % 4 = 1 ∧ v.b % 4 = 0 ∧ v.c % 4 = 0 ∧
      v.d % 4 = 0 ∧ v.e % 4 = 0 ∧ v.f % 4 = 0 → i = 0 ∧ j = 0 ∧ k = 0) ∧
    (v.a % 4 = 3 ∧ v.b % 4 = 0 ∧ v.c % 4 = 2 ∧
      v.d % 4 = 3 ∧ v.e % 4 = 3 ∧ v.f % 4 = 2 → i = 0 ∧ j = 0 ∧ k = 1) at ht
  simp only [target, V.plus, V.scale, V.mk.injEq] at hv
  rcases hm with h|h
  · obtain ⟨rfl,rfl,rfl⟩ := ht.1 (by omega)
    exact ⟨rfl,rfl,by omega⟩
  · obtain ⟨rfl,rfl,rfl⟩ := ht.2 (by omega)
    exact ⟨rfl,rfl,by omega⟩

/-- The two choices of denominator parity determine all three unit exponents. -/
theorem local_filter_exact {A B : ℤ} {i j k : ℕ} {b : 𝓞 K}
    (hi : i < 2) (hj : j < 2) (hk : k < 2)
    (hm : (A % 4 = 1 ∧ B^2 % 4 = 0) ∨ (A % 4 = 2 ∧ B^2 % 4 = 1))
    (he : (A:𝓞 K) - alpha t * (B:𝓞 K)^2 = (-1)^i * t^j * (t^2-2)^k * b^2) :
    i = 0 ∧ j = 0 ∧ (k:ℤ) = B^2 % 4 := by
  obtain ⟨u,hu⟩ := represent primitive b
  change b = u.atRoot w at hu
  rw [split_coeffs u,plus_at,scale_at,Int.cast_ofNat] at hu
  let r := (unitV i j k).prod (((parity u).plus (half u)).prod (half u))
  apply transfer (u := u) (r := r) hi hj hk hm
  apply ext_at primitive
  change (target A (B^2)).atRoot w = V.atRoot _ w
  rw [target_at,Int.cast_pow,he,hu]
  simp only [r,plus_at,scale_at,prod_at w_prim,unit_at,Int.cast_ofNat]
  ring

theorem local_filter {A B : ℤ} {i j k : ℕ} {b : 𝓞 K}
    (hi : i < 2) (hj : j < 2) (hk : k < 2)
    (hm : (A % 4 = 1 ∧ B^2 % 4 = 0) ∨ (A % 4 = 2 ∧ B^2 % 4 = 1))
    (he : (A:𝓞 K) - alpha t * (B:𝓞 K)^2 = (-1)^i * t^j * (t^2-2)^k * b^2) :
    i = 0 ∧ j = 0 := by
  obtain ⟨hi',hj',_⟩ := local_filter_exact hi hj hk hm he
  exact ⟨hi',hj'⟩

end CyclotomicForms.Sept
