import CyclotomicForms.Section6.SevenFilterData
import CyclotomicForms.Section6.Classes

/-! The six integral power-basis coordinates in the seventh cyclotomic field. -/

namespace CyclotomicForms.Section6.SevenFilter
open NumberField

variable {R : Type*} [CommRing R] {w : R}

def V.atRoot (x : V) (w : R) : R :=
  x.a + x.b*w + x.c*w^2 + x.d*w^3 + x.e*w^4 + x.f*w^5

def V.coeffs (x : V) : Fin 6 → ℤ := ![x.a,x.b,x.c,x.d,x.e,x.f]
def ofCoeffs (x : Fin 6 → ℤ) : V := ⟨x 0,x 1,x 2,x 3,x 4,x 5⟩

theorem scale_at (x : V) (n : ℤ) : (x.scale n).atRoot w = n * x.atRoot w := by
  simp [V.scale,V.atRoot]
  ring

theorem plus_at (x y : V) : (x.plus y).atRoot w = x.atRoot w + y.atRoot w := by
  simp [V.plus,V.atRoot]
  ring

set_option maxHeartbeats 1500000 in
theorem prod_at [IsDomain R] (hw : IsPrimitiveRoot w 7) (x y : V) :
    (x.prod y).atRoot w = x.atRoot w * y.atRoot w := by
  have h : 1+w+w^2+w^3+w^4+w^5+w^6 = 0 := by
    simpa [Finset.sum_range_succ] using hw.geom_sum_eq_zero (by decide)
  simp only [V.prod,V.atRoot]
  push_cast
  linear_combination
    -((x.b:R)*y.f+(x.c:R)*y.e+(x.d:R)*y.d+(x.e:R)*y.c+(x.f:R)*y.b) * h -
    (((x.c:R)*y.f+(x.d:R)*y.e+(x.e:R)*y.d+(x.f:R)*y.c) +
      ((x.d:R)*y.f+(x.e:R)*y.e+(x.f:R)*y.d)*w +
      ((x.e:R)*y.f+(x.f:R)*y.e)*w^2 + ((x.f:R)*y.f)*w^3) * hw.pow_eq_one

theorem power_at [IsDomain R] (hw : IsPrimitiveRoot w 7) (x : V) (n : ℕ) :
    (x.power n).atRoot w = x.atRoot w ^ n := by
  induction n with
  | zero => simp [V.power,V.atRoot]
  | succ n ih => rw [V.power,prod_at hw,ih,pow_succ]

theorem factor_at [IsDomain R] (hw : IsPrimitiveRoot w 7) (ε i j : ℕ) :
    (factor ε i j).atRoot w = (1-w)^ε * ((1+w)^i * (1+w+w^2)^j) := by
  simp only [factor,prod_at hw,power_at hw]
  simp [V.atRoot,sub_eq_add_neg]

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K]
  {ξ : K}

private theorem dim (hξ : IsPrimitiveRoot ξ 7) : hξ.integralPowerBasis.dim = 6 := by
  rw [hξ.integralPowerBasis_dim,Nat.totient_prime (by decide : Nat.Prime 7)]

private noncomputable def basis (hξ : IsPrimitiveRoot ξ 7) : Module.Basis (Fin 6) ℤ (𝓞 K) :=
  hξ.integralPowerBasis.basis.reindex (finCongr (dim hξ))

private theorem apply_basis (hξ : IsPrimitiveRoot ξ 7) (i : Fin 6) :
    basis hξ i = hξ.toInteger ^ i.val := by
  rw [basis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow,hξ.integralPowerBasis_gen]
  rfl

private theorem as_sum (hξ : IsPrimitiveRoot ξ 7) (x : V) :
    x.atRoot hξ.toInteger = ∑ i : Fin 6, x.coeffs i • basis hξ i := by
  simp only [apply_basis,zsmul_eq_mul]
  simp [Fin.sum_univ_succ,V.atRoot,V.coeffs]
  ring

theorem represent (hξ : IsPrimitiveRoot ξ 7) (γ : 𝓞 K) :
    ∃ u : V, γ = u.atRoot hξ.toInteger := by
  refine ⟨ofCoeffs ((basis hξ).repr γ),?_⟩
  rw [as_sum]
  symm
  refine Eq.trans ?_ ((basis hξ).sum_repr γ)
  exact Finset.sum_congr rfl fun i _ ↦ by fin_cases i <;> rfl

theorem ext_at (hξ : IsPrimitiveRoot ξ 7) {x y : V}
    (h : x.atRoot hξ.toInteger = y.atRoot hξ.toInteger) : x = y := by
  rw [as_sum,as_sum] at h
  have he := Fintype.linearIndependent_iffₛ.mp (basis hξ).linearIndependent x.coeffs y.coeffs h
  cases x
  cases y
  rw [V.mk.injEq]
  exact ⟨he 0,he 1,he 2,he 3,he 4,he 5⟩

end CyclotomicForms.Section6.SevenFilter
