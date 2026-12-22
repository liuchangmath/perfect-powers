import CyclotomicForms.Section6.Classes
import CyclotomicForms.Section1.Exponent

/-! §6. In the untwisted class h = 0, only one projective minor of the
semilinear fixed-point statement is needed. The statement itself is
deliberately left as a hypothesis. -/
namespace CyclotomicForms.Section6
variable {K : Type*} [Field K] [CharZero K] {ξ v : K}

def SevenFixedMinor (ξ : K) (σ : K ≃ₐ[ℚ] K) : Prop :=
  let ν := ξ^3
  let t := ν+ν^6
  ∀ X Y Z : K, X ≠ 0 → Y ≠ 0 → Z ≠ 0 →
    t*X^3-(t+1)*Y^3 = t*(t+1)*Z^3 → σ X * Z = Y * σ Y

omit [CharZero K] in
private theorem seventh_sum (h : IsPrimitiveRoot v 7) :
    1+v+v^2+v^3+v^4+v^5+v^6 = 0 := by
  simpa [Finset.sum_range_succ] using h.geom_sum_eq_zero (by decide)

set_option maxHeartbeats 800000 in
omit [CharZero K] in
private theorem on_seven (h : IsPrimitiveRoot v 7) (x y : K) :
    (v+v^6)*(x*v+y*v^6)-(v+v^6+1)*(x*v^6+y*v) =
      (v+v^6)*(v+v^6+1)*(x*v^2+y*(v^6)^2) := by
  linear_combination
    (x*(v^2 - 2*v^3 + v^5 - v^6 + v^7 - v^8) +
     y*(-v + v^3 - v^8 + v^10 + v^12 - 2*v^13 + v^17 - v^18)) * seventh_sum h

set_option maxHeartbeats 800000 in
omit [CharZero K] in
private theorem minor_seven (h : IsPrimitiveRoot v 7) (x y : K) :
    (x*v^2+y*(v^6)^2)^2 - (x*v^6+y*v)*(x*(v^6)^2+y*v^2) = x*y*(2-(v+v^6)) := by
  linear_combination
    (x^2*(v^4 - v^5 + v^11 - v^12) +
     y^2*(-v^3 + v^4 - v^10 + v^11 - v^17 + v^18) +
     x*y*(-2 + 3*v - v^2 + v^6 - 3*v^7 + 2*v^8)) * seventh_sum h

omit [CharZero K] in
private theorem nonzero_seven (h : IsPrimitiveRoot v 7) : 2-(v+v^6) ≠ 0 := by
  intro he
  have hz : (v-1)^2 = 0 := by
    linear_combination -v * he - h.pow_eq_one
  exact h.ne_one (by decide) (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz))

theorem cube_seven_zero {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hξ : IsPrimitiveRoot ξ 7) (σ κ : K ≃ₐ[ℚ] K) (hσ : σ ξ = ξ^2) (hκ : κ ξ = ξ^6)
    (hf : SevenFixedMinor ξ σ) {d : ℚ} {β : K} (hd : d ≠ 0) (hb : β ≠ 0)
    (he : (x:K)+ξ*y = (d:K)*β^3) : False := by
  let v := ξ^3
  let B := ξ*β
  have hv : IsPrimitiveRoot v 7 := hξ.pow_of_coprime 3 (by decide)
  have hB : B ≠ 0 := mul_ne_zero (hξ.ne_zero (by decide)) hb
  have hκv : κ v = v^6 := by dsimp [v]; rw [map_pow,hκ,← pow_mul,← pow_mul]
  have hσv : σ v = v^2 := by dsimp [v]; rw [map_pow,hσ,← pow_mul,← pow_mul]
  have hκv' : κ (v^6) = v := by
    rw [map_pow,hκv,← pow_mul,show 6*6 = 7*5+1 by decide,pow_succ,pow_mul,hv.pow_eq_one,
      one_pow,one_mul]
  have he₀ : (d:K)*B^3 = x*v+y*v^6 := by
    have hv6 : v^6 = ξ^4 := by
      dsimp [v]
      rw [← pow_mul,show 3*6 = 7*2+4 by decide,pow_add,pow_mul,hξ.pow_eq_one,one_pow,one_mul]
    rw [hv6,show B = ξ*β from rfl,mul_pow,← mul_assoc,mul_right_comm (d:K),← he]
    dsimp [v]
    ring
  have he₁ := congrArg κ he₀
  have he₂ := congrArg σ he₀
  simp only [map_mul,map_pow,map_add,map_intCast,map_ratCast,hκv,hκv'] at he₁
  simp only [map_mul,map_pow,map_add,map_intCast,map_ratCast,hσv] at he₂
  have hv26 : (v^2)^6 = (v^6)^2 := by ring
  rw [hv26] at he₂
  have he₃ := congrArg σ he₁
  simp only [map_mul,map_pow,map_add,map_intCast,map_ratCast,hσv,hv26] at he₃
  have hd' : (d:K) ≠ 0 := by exact_mod_cast hd
  have h₁ := (map_ne_zero_iff κ κ.injective).mpr hB
  have h₂ := (map_ne_zero_iff σ σ.injective).mpr hB
  have hh := hf B (κ B) (σ B) hB h₁ h₂ (by
    apply mul_left_cancel₀ hd'
    change (d:K)*((v+v^6)*B^3-(v+v^6+1)*(κ B)^3) =
      (d:K)*((v+v^6)*(v+v^6+1)*(σ B)^3)
    rw [mul_sub, mul_left_comm (d:K) (v+v^6),mul_left_comm (d:K) (v+v^6+1),
      mul_left_comm (d:K) ((v+v^6)*(v+v^6+1)),he₀,he₁,he₂]
    exact on_seven hv _ _)
  have hc := minor_seven hv (x:K) (y:K)
  rw [← he₂,← he₁,← he₃] at hc
  apply mul_ne_zero (mul_ne_zero (by exact_mod_cast hx : (x:K) ≠ 0)
    (by exact_mod_cast hy : (y:K) ≠ 0)) (nonzero_seven hv)
  rw [← hc]
  linear_combination (d:K)^2 * congrArg (fun t : K ↦ t^3) hh

end CyclotomicForms.Section6
