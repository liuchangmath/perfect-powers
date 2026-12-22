module

public import CyclotomicForms.Squares.SevenSquareHalf
public import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The two maps to the doubled subgroup in §2 of UNIFIED.md

The field-level maps work in every characteristic other than two.
The final two specializations keep the rational abscissas explicit for integer
input. The square extraction in the real cyclotomic field remains a hypothesis.
-/

public section
namespace CyclotomicForms.UnifiedInput
open WeierstrassCurve.Affine SevenSquareHalf

variable {K : Type*} [Field K] {a b t s m n x : K}

def Q (t m n : K) : K := m^2 + t*m*n + n^2
def X (m n : K) : K := ((m+n)/(m-n))^2
def U (m n : K) : K := ((m-n)/(m+n))^2

/-- A nonzero square with an explicit nonvanishing condition. -/
def Sq (x : K) : Prop := x ≠ 0 ∧ IsSquare x

theorem Sq.mul {x y : K} (hx : Sq x) (hy : Sq y) : Sq (x*y) :=
  ⟨mul_ne_zero hx.1 hy.1,hx.2.mul hy.2⟩

theorem Sq.div {x y : K} (hx : Sq x) (hy : Sq y) : Sq (x/y) :=
  ⟨div_ne_zero hx.1 hy.1,hx.2.div hy.2⟩

theorem square {x : K} (hx : x ≠ 0) : Sq (x^2) :=
  ⟨pow_ne_zero 2 hx,IsSquare.sq x⟩

private theorem denom_ne (h2 : (2:K) ≠ 0) (hat : a*(2+t)=2-t) : 2+t ≠ 0 := by
  intro h
  apply mul_ne_zero h2 h2
  linear_combination (a+1)*h - hat

theorem shift (h2 : (2:K) ≠ 0) (hat : a*(2+t)=2-t) (hd : m-n ≠ 0) :
    X m n+a = 2^2 * (Q t m n / (2+t)) / (m-n)^2 := by
  have hx : X m n*(m-n)^2 = (m+n)^2 := by
    rw [X,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hd)]
  rw [eq_div_iff (pow_ne_zero _ hd),← mul_div_assoc,eq_div_iff (denom_ne h2 hat)]
  unfold Q
  linear_combination (2+t)*hx + (m-n)^2*hat

theorem shift_inv (h2 : (2:K) ≠ 0) (ha : a ≠ 0)
    (hat : a*(2+t)=2-t) (hsum : m+n ≠ 0) :
    U m n+a⁻¹ = 2^2 * (Q t m n / (2-t)) / (m+n)^2 := by
  have hi : a⁻¹*(2+ -t)=2- -t := by
    rw [← sub_eq_add_neg,← hat,inv_mul_cancel_left₀ ha,sub_neg_eq_add]
  have he := shift h2 hi (by rwa [sub_neg_eq_add] : m - -n ≠ 0)
  rw [show Q (-t) m (-n) = Q t m n by unfold Q; ring,
    show X m (-n)=U m n by rw [X,U,sub_neg_eq_add,sub_eq_add_neg],sub_neg_eq_add,
    ← sub_eq_add_neg] at he
  exact he

theorem untwisted_squares (h2 : (2:K) ≠ 0)
    (hat : a*(2+t)=2-t) (hbs : b*(2+s)=2-s)
    (hsum : m+n ≠ 0) (hd : m-n ≠ 0)
    (ht : IsSquare (2+t)) (hs : IsSquare (2+s))
    (htq : Sq (Q t m n)) (hsq : Sq (Q s m n)) :
    Sq (X m n) ∧ Sq (X m n+a) ∧ Sq (X m n+b) := by
  rw [shift h2 hat hd,shift h2 hbs hd]
  exact ⟨square (div_ne_zero hsum hd),
    ((square h2).mul (htq.div ⟨denom_ne h2 hat,ht⟩)).div (square hd),
    ((square h2).mul (hsq.div ⟨denom_ne h2 hbs,hs⟩)).div (square hd)⟩

theorem twisted_squares (h2 : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hat : a*(2+t)=2-t) (hbs : b*(2+s)=2-s)
    (hsum : m+n ≠ 0) (hd : m-n ≠ 0) (hp : IsSquare (a*b))
    (htq : Sq (Q t m n / (2-t))) (hsq : Sq (Q s m n / (2-s))) :
    Sq (a*b*U m n) ∧ Sq (a*b*U m n+a) ∧ Sq (a*b*U m n+b) := by
  have hab : Sq (a*b) := ⟨mul_ne_zero ha hb,hp⟩
  have h₁ : a*b*U m n+a = a*b*(U m n+b⁻¹) := by
    rw [mul_add,mul_assoc a b (b⁻¹),mul_inv_cancel₀ hb,mul_one]
  have h₂ : a*b*U m n+b = a*b*(U m n+a⁻¹) := by
    rw [mul_add,mul_comm a b,mul_assoc b a (a⁻¹),mul_inv_cancel₀ ha,mul_one]
  rw [h₁,h₂,shift_inv h2 hb hbs hsum,shift_inv h2 ha hat hsum]
  exact ⟨hab.mul (square (div_ne_zero hd hsum)),
    hab.mul (((square h2).mul hsq).div (square hsum)),
    hab.mul (((square h2).mul htq).div (square hsum))⟩

section Points
variable [DecidableEq K]

/-- The ordinate is nonzero, the point is affine, and its half is a mathlib point. -/
def InTwice (a b x : K) : Prop :=
  ∃ y : K, y ≠ 0 ∧ ∃ h : (E a b).Nonsingular x y,
    ∃ S : (E a b).Point, (2:ℕ) • S = Point.some x y h

theorem in_twice (h2 : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h : Sq x ∧ Sq (x+a) ∧ Sq (x+b)) : InTwice a b x := by
  obtain ⟨h₀,h₁,h₂⟩ := h
  obtain ⟨hn,y,hy⟩ := (h₀.mul h₁).mul h₂
  have hy' : y ≠ 0 := fun hz ↦ hn (by rw [hy,hz,zero_mul])
  have hQ := (nonsingular_iff h2 ha hb hab).mpr (show y^2=x*(x+a)*(x+b) by rw [sq,hy])
  obtain ⟨u,v,_,huv,hp⟩ := of_three_squares h2 ha hb hab hQ h₀.2 h₁.2 h₂.2
  exact ⟨y,hy',hQ,Point.some u v huv,hp⟩

theorem untwisted (h2 : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hat : a*(2+t)=2-t) (hbs : b*(2+s)=2-s)
    (hsum : m+n ≠ 0) (hd : m-n ≠ 0)
    (ht : IsSquare (2+t)) (hs : IsSquare (2+s))
    (htq : Sq (Q t m n)) (hsq : Sq (Q s m n)) :
    InTwice a b (X m n) :=
  in_twice h2 ha hb hab (untwisted_squares h2 hat hbs hsum hd ht hs htq hsq)

theorem twisted (h2 : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hat : a*(2+t)=2-t) (hbs : b*(2+s)=2-s)
    (hsum : m+n ≠ 0) (hd : m-n ≠ 0) (hp : IsSquare (a*b))
    (htq : Sq (Q t m n / (2-t))) (hsq : Sq (Q s m n / (2-s))) :
    InTwice a b (a*b*U m n) :=
  in_twice h2 ha hb hab (twisted_squares h2 ha hb hat hbs hsum hd hp htq hsq)

section Integer
variable [CharZero K] {M N : ℤ}

theorem untwisted_int (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hat : a*(2+t)=2-t) (hbs : b*(2+s)=2-s)
    (hsum : M+N ≠ 0) (hd : M ≠ N)
    (ht : IsSquare (2+t)) (hs : IsSquare (2+s))
    (htq : Sq (Q t M N)) (hsq : Sq (Q s M N)) :
    InTwice a b ((X (M:ℚ) N : ℚ) : K) := by
  have h := untwisted (by norm_num : (2:K) ≠ 0) ha hb hab hat hbs
    (by exact_mod_cast hsum : (M:K)+N ≠ 0) (sub_ne_zero.mpr (by exact_mod_cast hd)) ht hs htq hsq
  simpa [X] using h

theorem twisted_int (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hat : a*(2+t)=2-t) (hbs : b*(2+s)=2-s)
    (hsum : M+N ≠ 0) (hd : M ≠ N) (hp : IsSquare (a*b))
    (htq : Sq (Q t M N / (2-t))) (hsq : Sq (Q s M N / (2-s))) :
    InTwice a b (a*b*((U (M:ℚ) N : ℚ) : K)) := by
  have h := twisted (by norm_num : (2:K) ≠ 0) ha hb hab hat hbs
    (by exact_mod_cast hsum : (M:K)+N ≠ 0) (sub_ne_zero.mpr (by exact_mod_cast hd)) hp htq hsq
  simpa [U] using h

end Integer
end Points

end CyclotomicForms.UnifiedInput
