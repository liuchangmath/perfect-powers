import Mathlib.Data.Int.ModEq

/-! The residue computation for cubes in ℤ[ζ₇]. The product uses ζ₇⁷=1
followed by the elimination of ζ₇⁶. -/

namespace CyclotomicForms.Section6.SevenFilter

structure V where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

def V.prod (x y : V) : V :=
  let m := x.b*y.f+x.c*y.e+x.d*y.d+x.e*y.c+x.f*y.b
  ⟨x.a*y.a+x.c*y.f+x.d*y.e+x.e*y.d+x.f*y.c-m,
   x.a*y.b+x.b*y.a+x.d*y.f+x.e*y.e+x.f*y.d-m,
   x.a*y.c+x.b*y.b+x.c*y.a+x.e*y.f+x.f*y.e-m,
   x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a+x.f*y.f-m,
   x.a*y.e+x.b*y.d+x.c*y.c+x.d*y.b+x.e*y.a-m,
   x.a*y.f+x.b*y.e+x.c*y.d+x.d*y.c+x.e*y.b+x.f*y.a-m⟩

def V.scale (x : V) (n : ℤ) : V := ⟨n*x.a,n*x.b,n*x.c,n*x.d,n*x.e,n*x.f⟩
def V.plus (x y : V) : V := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f⟩

def V.power (x : V) : ℕ → V
  | 0 => ⟨1,0,0,0,0,0⟩
  | n+1 => (x.power n).prod x

def V.cube (v : V) := (v.prod v).prod v

def factor (ε i j : ℕ) : V :=
  ((V.mk 1 (-1) 0 0 0 0).power ε).prod
    (((V.mk 1 1 0 0 0 0).power i).prod ((V.mk 1 1 1 0 0 0).power j))

def rows (ε i j : ℕ) (x y : ℤ) : Prop :=
  (ε = 0 ∧ (i+3-j)%3 = 0 ∧ (9 ∣ x ∨ 9 ∣ y)) ∨
  (ε = 0 ∧ (i+3-j)%3 = 1 ∧ 9 ∣ x-y) ∨
  (ε = 1 ∧ (i+3-j)%3 = 0 ∧ 9 ∣ x+y)

private instance (ε i j : ℕ) (x y : ℤ) : Decidable (rows ε i j x y) := by
  unfold rows
  infer_instance

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem table : ∀ (ε : Fin 2) (i j a b c d e f : Fin 3),
    let u : V := ⟨a,b,c,d,e,f⟩
    let v := (factor ε i j).prod u.cube
    9 ∣ v.c → 9 ∣ v.d → 9 ∣ v.e → 9 ∣ v.f →
      (3 ∣ v.a ∧ 3 ∣ v.b) ∨ rows ε i j v.a v.b := by
  decide +kernel

end CyclotomicForms.Section6.SevenFilter
