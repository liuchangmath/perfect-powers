import CyclotomicForms.Section11.Reduction

/-! Exact arithmetic in the power basis of the fifth cyclotomic field.
The four embeddings in SeventhFactor determine all four integer coefficients. -/
namespace CyclotomicForms.Section11.Residue

structure V where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def V.atRoot (x : V) (w : ℂ) : ℂ := x.a + x.b*w + x.c*w^2 + x.d*w^3

def ofCoeffs (a : Fin 4 → ℤ) : V := ⟨a 0,a 1,a 2,a 3⟩
def V.coeffs (x : V) : Fin 4 → ℤ := ![x.a,x.b,x.c,x.d]

theorem ofCoeffs_at (a : Fin 4 → ℤ) (w : ℂ) :
    (ofCoeffs a).atRoot w = evalBeta a w := by
  simp [V.atRoot,ofCoeffs,evalBeta,Fin.sum_univ_four]

theorem ext_at {ζ : ℂ} (hz : IsPrimitiveRoot ζ 5) {v w : V}
    (h : ∀ i : Fin 4, v.atRoot (ζ^(i.val+1)) = w.atRoot (ζ^(i.val+1))) : v = w := by
  have he (i : Fin 4) :
      evalBeta v.coeffs (ζ^(i.val+1)) = evalBeta w.coeffs (ζ^(i.val+1)) := by
    rw [← ofCoeffs_at, ← ofCoeffs_at]
    exact h i
  have ha (j : Fin 4) : v.coeffs j = w.coeffs j := by
    have hj := coefficient_trace hz v.coeffs j
    simp_rw [he] at hj
    rw [← coefficient_trace hz] at hj
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (5:ℂ) ≠ 0) hj)
  cases v; cases w
  congr
  · exact ha 0
  · exact ha 1
  · exact ha 2
  · exact ha 3

def V.prod (x y : V) : V :=
  let m := x.b*y.d+x.c*y.c+x.d*y.b
  ⟨x.a*y.a+x.c*y.d+x.d*y.c-m, x.a*y.b+x.b*y.a+x.d*y.d-m,
   x.a*y.c+x.b*y.b+x.c*y.a-m, x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a-m⟩

def V.scale (x : V) (n : ℤ) : V := ⟨n*x.a,n*x.b,n*x.c,n*x.d⟩
def V.plus (x y : V) : V := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def V.power (x : V) : ℕ → V
  | 0 => ⟨1,0,0,0⟩
  | n+1 => (x.power n).prod x
def V.seven (x : V) : V :=
  let t := x.prod x
  let s := t.prod x
  (s.prod s).prod x

def V.factor (ε : ℕ) (k : ℤ) : V :=
  let u : V := if k < 0 then ⟨0,-1,0,-1⟩ else ⟨1,1,0,0⟩
  ((V.mk 1 (-1) 0 0).power ε).prod (u.power k.natAbs)

variable {w : ℂ}

theorem fifth_relation (h : IsPrimitiveRoot w 5) : 1+w+w^2+w^3+w^4 = 0 := by
  simpa [Finset.sum_range_succ] using h.geom_sum_eq_zero (by decide)

theorem prod_at (h : IsPrimitiveRoot w 5) (x y : V) :
    (x.prod y).atRoot w = x.atRoot w * y.atRoot w := by
  simp only [V.prod,V.atRoot]
  push_cast
  linear_combination
    - ((x.b:ℂ)*y.d+x.c*y.c+x.d*y.b) * fifth_relation h -
    ((x.c:ℂ)*y.d+x.d*y.c+x.d*y.d*w) * h.pow_eq_one

theorem scale_at (x : V) (n : ℤ) : (x.scale n).atRoot w = n*x.atRoot w := by
  simp [V.scale,V.atRoot]; ring
theorem plus_at (x y : V) : (x.plus y).atRoot w = x.atRoot w + y.atRoot w := by
  simp [V.plus,V.atRoot]; ring
theorem power_at (h : IsPrimitiveRoot w 5) (x : V) (n : ℕ) :
    (x.power n).atRoot w = (x.atRoot w)^n := by
  induction n with
  | zero => simp [V.power,V.atRoot]
  | succ n ih => rw [V.power,prod_at h,ih,pow_succ]
theorem seven_at (h : IsPrimitiveRoot w 5) (x : V) :
    x.seven.atRoot w = (x.atRoot w)^7 := by
  simp only [V.seven,prod_at h]
  ring

theorem factor_at (h : IsPrimitiveRoot w 5) (ε : ℕ) (k : ℤ) :
    (V.factor ε k).atRoot w = (1-w)^ε * (1+w)^k := by
  simp only [V.factor, prod_at h,power_at h]
  have h1 : (V.mk 1 (-1) 0 0).atRoot w = 1-w := by simp [V.atRoot]; ring
  rw [h1]
  apply congrArg (fun t : ℂ => (1-w)^ε*t)
  have hu : (V.mk 0 (-1) 0 (-1)).atRoot w = (1+w)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simp only [V.atRoot]
    push_cast
    linear_combination -fifth_relation h
  split
  next hk =>
    rw [hu,inv_pow, ← zpow_natCast, ← zpow_neg, show -(k.natAbs:ℤ) = k by omega]
  next hk =>
    rw [← zpow_natCast,show (k.natAbs:ℤ) = k by omega]
    simp [V.atRoot]

end CyclotomicForms.Section11.Residue
