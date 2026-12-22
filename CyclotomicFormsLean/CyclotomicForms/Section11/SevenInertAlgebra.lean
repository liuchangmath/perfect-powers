import CyclotomicForms.Section11.SevenInertDefs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.CharP.Frobenius

namespace CyclotomicForms.Section11.SevenInert

open Residue

variable {R : Type*} [CommRing R] {w : R} {ℓ m ε : ℕ} {x y k : ℤ} {a : Fin 4 → ℤ}

def eval (v : V) (z : R) : R := v.a + v.b*z + v.c*z^2 + v.d*z^3

theorem eval_prod (h : 1 + w + w^2 + w^3 + w^4 = 0) (h5 : w^5 = 1) (v u : V) :
    eval (v.prod u) w = eval v w * eval u w := by
  simp only [eval,V.prod]
  push_cast
  linear_combination
    - ((v.b:R)*u.d+v.c*u.c+v.d*u.b) * h -
    ((v.c:R)*u.d+v.d*u.c+v.d*u.d*w) * h5

theorem eval_factor (h : 1 + w + w^2 + w^3 + w^4 = 0) (h5 : w^5 = 1)
    (hf : SeventhFactor x y k ε a) :
    (x : R) + y*w = eval (V.factor ε k) w * eval (ofCoeffs a) w ^ 7 := by
  have he := congrArg (fun v ↦ eval v w) (CRTBox.coordinates hf)
  dsimp only [CRTBox.value,V.seven] at he
  simp only [eval_prod h h5] at he
  rw [show (x:R) + y*w = eval ⟨x,y,0,0⟩ w by simp [eval], ← he]
  ring

private theorem eval_map (f : R →+* R) (v : V) : f (eval v w) = eval v (f w) := by
  simp [eval]

theorem factor_fixed (axis : SevenSplit.axis ε k) (f : R →+* R) (hf : f w = w^4)
    (h5 : w^5 = 1) (hm : 10 ∣ m) :
    f (eval (V.factor ε k) w ^ m) = eval (V.factor ε k) w ^ m := by
  rcases axis with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have h : V.factor 0 0 = ⟨1,0,0,0⟩ := by rfl
    simp [h,eval]
  · have h : V.factor 1 (-3) = ⟨-2,3,-3,2⟩ := by rfl
    have hg : f (eval (V.factor 1 (-3)) w) = (-w^2) * eval (V.factor 1 (-3)) w := by
      rw [eval_map, hf, h]
      have he : (w^4)^2 = w^3 := by rw [← pow_mul, show 4*2=5+3 by rfl, pow_add,h5,one_mul]
      have he' : (w^4)^3 = w^2 := by
        rw [← pow_mul, show 4*3=5*2+2 by rfl,pow_add,pow_mul,h5,one_pow,one_mul]
      simp only [eval, he, he']
      push_cast
      linear_combination 2 * h5
    obtain ⟨d,rfl⟩ := hm
    have hu : (-w^2)^10 = 1 := by
      rw [(show Even 10 by decide).neg_pow, ← pow_mul, show 2*10=5*4 by rfl,pow_mul,h5,one_pow]
    rw [map_pow, hg, mul_pow, pow_mul, hu, one_pow, one_mul]

theorem fixed_power [Fact ℓ.Prime] [CharP R ℓ] (h : 1 + w + w^2 + w^3 + w^4 = 0)
    (h5 : w^5 = 1) (hp : ℓ+1 = 7*m) (hm : 10 ∣ m)
    (axis : SevenSplit.axis ε k) (hf : SeventhFactor x y k ε a) :
    frobenius R ℓ (((x : R) + y*w)^m) = ((x : R) + y*w)^m := by
  let f := frobenius R ℓ
  have hw : f w = w^4 := by
    have hw' : f w * w = 1 := by
      change w^ℓ * w = 1
      obtain ⟨d,rfl⟩ := hm
      rw [← pow_succ,hp,show 7*(10*d)=5*(14*d) by omega,pow_mul,h5,one_pow]
    calc
      f w = f w * (w * w^4) := by rw [← pow_succ',h5,mul_one]
      _ = w^4 := by rw [← mul_assoc, hw', one_mul]
  have hw' : f (f w) = w := by
    rw [hw, map_pow, hw, ← pow_mul, show 4*4=5*3+1 by rfl,pow_add,pow_mul,h5,one_pow,
      one_mul,pow_one]
  have hb (v : V) : f (eval v w ^ (ℓ+1)) = eval v w ^ (ℓ+1) := by
    rw [pow_succ]
    change f (f (eval v w) * eval v w) = f (eval v w) * eval v w
    have he : f (f (eval v w)) = eval v w := by rw [eval_map, eval_map, hw']
    rw [map_mul, he, mul_comm]
  rw [eval_factor h h5 hf, mul_pow, ← pow_mul, ← hp, map_mul,
    factor_fixed axis f hw h5 hm, hb]

end CyclotomicForms.Section11.SevenInert

