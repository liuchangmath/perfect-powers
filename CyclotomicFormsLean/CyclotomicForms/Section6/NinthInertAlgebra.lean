import CyclotomicForms.Section6.NinthDescent
import CyclotomicForms.Section11.SevenInertAlgebra

/-! On both quadratic components the exponent (p+1)/9 absorbs the units
in all nine classes. -/

namespace CyclotomicForms.Section6.NinthInert

open Section11.Residue
open Section11.SevenInert (eval eval_prod)

variable {R : Type*} [CommRing R] {w : R} {ℓ m ε : ℕ} {x y k : ℤ} {a : Fin 4 → ℤ}

private theorem eval_power (h : 1+w+w^2+w^3+w^4 = 0) (h5 : w^5 = 1) (v : V) (n : ℕ) :
    eval (v.power n) w = eval v w ^ n := by
  induction n with
  | zero => simp [V.power,eval]
  | succ n ih => rw [V.power,eval_prod h h5,ih,pow_succ]

private theorem eval_factor (h : 1+w+w^2+w^3+w^4 = 0) (h5 : w^5 = 1)
    (hf : NinthFactor x y k ε a) :
    (x : R)+y*w = eval (V.factor ε k) w * eval (ofCoeffs a) w ^ 9 := by
  rw [show (x:R) + y*w = eval ⟨x,y,0,0⟩ w by simp [eval],ninth_coordinates hf,
    eval_prod h h5,eval_power h h5]

private theorem factor_fixed (f : R →+* R) (hw : f w = w^4)
    (h : 1+w+w^2+w^3+w^4 = 0) (h5 : w^5 = 1) (hm : 10 ∣ m) :
    f (eval (V.factor ε k) w ^ m) = eval (V.factor ε k) w ^ m := by
  have hp : w^m = 1 := by
    obtain ⟨d,rfl⟩ := hm
    rw [show 10*d=5*(2*d) by omega,pow_mul,h5,one_pow]
  have hp4 : (w^4)^m = 1 := by rw [pow_right_comm,hp,one_pow]
  have hp4' : (-w^4)^m = 1 := by
    have hev : Even m := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 10) hm)
    rw [hev.neg_pow,hp4]
  have hl : f (1-w) = -w^4*(1-w) := by
    rw [map_sub,map_one,hw]
    linear_combination -h5
  have hu : f (1+w) = w^4*(1+w) := by
    rw [map_add,map_one,hw]
    linear_combination -h5
  have hinv : f (-w-w^3) = w*(-w-w^3) := by
    rw [map_sub,map_neg,map_pow,hw,←pow_mul,show 4*3=5*2+2 by omega,
      pow_add,pow_mul,h5,one_pow,one_mul]
    ring
  have hl' : eval ⟨1,-1,0,0⟩ w = 1-w := by simp [eval]; ring
  have hu' : eval ⟨1,1,0,0⟩ w = 1+w := by simp [eval]
  have hi' : eval ⟨0,-1,0,-1⟩ w = -w-w^3 := by simp [eval]; ring
  rw [V.factor,eval_prod h h5,eval_power h h5,eval_power h h5,hl',mul_pow,
    pow_right_comm (1-w),pow_right_comm _ k.natAbs m,map_mul,map_pow,map_pow,hl,mul_pow,hp4',one_mul]
  split
  · rw [hi',map_pow,map_pow,hinv,mul_pow,hp,one_mul]
  · rw [hu',map_pow,map_pow,hu,mul_pow,hp4,one_mul]

theorem fixed_power [Fact ℓ.Prime] [CharP R ℓ] (h : 1 + w + w^2 + w^3 + w^4 = 0)
    (h5 : w^5 = 1) (hp : ℓ+1 = 9*m) (hm : 10 ∣ m) (hf : NinthFactor x y k ε a) :
    frobenius R ℓ (((x : R) + y*w)^m) = ((x : R) + y*w)^m := by
  let f := frobenius R ℓ
  have hw : f w = w^4 := by
    have hw' : f w * w = 1 := by
      change w^ℓ * w = 1
      obtain ⟨d,rfl⟩ := hm
      rw [← pow_succ,hp,show 9*(10*d)=5*(18*d) by omega,pow_mul,h5,one_pow]
    calc
      f w = f w * (w * w^4) := by rw [← pow_succ',h5,mul_one]
      _ = w^4 := by rw [← mul_assoc, hw', one_mul]
  have hw' : f (f w) = w := by
    rw [hw, map_pow, hw, ← pow_mul, show 4*4=5*3+1 by rfl,pow_add,pow_mul,h5,one_pow,
      one_mul,pow_one]
  have hb (v : V) : f (eval v w ^ (ℓ+1)) = eval v w ^ (ℓ+1) := by
    rw [pow_succ]
    change f (f (eval v w) * eval v w) = f (eval v w) * eval v w
    have he : f (f (eval v w)) = eval v w := by simp [eval,hw']
    rw [map_mul,he,mul_comm]
  rw [eval_factor h h5 hf,mul_pow,←pow_mul,←hp,map_mul,factor_fixed f hw h h5 hm,hb]

end CyclotomicForms.Section6.NinthInert
