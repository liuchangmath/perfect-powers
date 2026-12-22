module

public import CyclotomicForms.Squares.SevenSquareHalf
import all CyclotomicForms.Squares.SevenSquareHalf
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Kummer components for the split cubic

Use the chord polynomial already present in the affine group law. Its
value at a root gives a square. When the chord passes through that root,
its derivative gives the product of the remaining two factors. The same
coefficient argument applies to nonvertical tangents.
-/

@[expose] public section
namespace CyclotomicForms.SevenSquareKummer
open SevenSquareHalf WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K]
variable {a b r : K}

def deriv (a b r : K) : K := 3*r^2+2*(a+b)*r+a*b

def component (D t : K) : K := if t = 0 then D else t

def delta (r : K) : (E a b).Point → K
  | .zero => 1
  | .some x _ _ => component (deriv a b r) (x-r)

def d0 (P : (E a b).Point) := delta 0 P
def d1 (P : (E a b).Point) := delta (-a) P
def d2 (P : (E a b).Point) := delta (-b) P

@[simp] theorem d0_zero : d0 (0 : (E a b).Point) = 1 := rfl
@[simp] theorem d1_zero : d1 (0 : (E a b).Point) = 1 := rfl
@[simp] theorem d2_zero : d2 (0 : (E a b).Point) = 1 := rfl

theorem d0_some {x y : K} (h : (E a b).Nonsingular x y) :
    d0 (Point.some x y h) = if x = 0 then a*b else x := by
  simp [d0,delta,component,deriv]

theorem d1_some {x y : K} (h : (E a b).Nonsingular x y) :
    d1 (Point.some x y h) = if x = -a then a*(a-b) else x+a := by
  change component (deriv a b (-a)) (x- -a) = _
  simp only [component,sub_eq_zero,show deriv a b (-a)=a*(a-b) by unfold deriv; ring]
  simp only [sub_neg_eq_add]

theorem d2_some {x y : K} (h : (E a b).Nonsingular x y) :
    d2 (Point.some x y h) = if x = -b then b*(b-a) else x+b := by
  change component (deriv a b (-b)) (x- -b) = _
  simp only [component,sub_eq_zero,show deriv a b (-b)=b*(b-a) by unfold deriv; ring]
  simp only [sub_neg_eq_add]

private theorem product_square {u v w m L D : K}
    (he : u*v*w=L^2) (hd : D=u*v+u*w+v*w+2*m*L) :
    IsSquare (component D u * component D v * component D w) := by
  by_cases hz : u*v*w=0
  · have hL : L=0 := eq_zero_of_pow_eq_zero (he.symm.trans hz)
    refine ⟨D,?_⟩
    rw [hd,hL,mul_zero,add_zero]
    unfold component
    split_ifs <;> subst_vars
    all_goals first
      | exact absurd hz (mul_ne_zero (mul_ne_zero (by assumption) (by assumption)) (by assumption))
      | ring
  · have hu : u ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
    have hv : v ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
    have hw : w ≠ 0 := right_ne_zero_of_mul hz
    exact ⟨L,by simp only [component,hu,hv,hw,ite_false,he,sq]⟩

private theorem chord {x y X Y : K} (hr : r*(r+a)*(r+b)=0)
    (hP : (E a b).Equation x y) (hQ : (E a b).Equation X Y)
    (hn : ¬(x=X ∧ y=(E a b).negY X Y)) :
    let m := (E a b).slope x X y Y
    let z := (E a b).addX x X m
    IsSquare (component (deriv a b r) (x-r) * component (deriv a b r) (X-r) *
      component (deriv a b r) (z-r)) := by
  intro m z
  have h := addPolynomial_slope hP hQ hn
  rw [addPolynomial_eq,neg_inj,Cubic.prod_X_sub_C_eq,Cubic.toPoly_injective] at h
  have h2 := congrArg Cubic.b h
  have h1 := congrArg Cubic.c h
  have h0 := congrArg Cubic.d h
  change -m^2-0*m+(a+b)= -(x+X+z) at h2
  change 2*x*m^2+(0*x-2*y-0)*m+(-0*y+a*b)=x*X+x*z+X*z at h1
  change -x^2*m^2+(2*x*y+0*x)*m-(y^2+0*y-0)= -(x*X*z) at h0
  apply product_square (m := m) (L := m*(r-x)+y)
  · linear_combination r^2*h2 + r*h1 + h0 - hr
  · unfold deriv
    linear_combination 2*r*h2 + h1

/-- The product formula, with all affine and infinite cases included. -/
theorem delta_add (hr : r*(r+a)*(r+b)=0) (P Q : (E a b).Point) :
    IsSquare (delta r P * delta r Q * delta r (P+Q)) := by
  cases P with
  | zero =>
    rw [show (Point.zero : (E a b).Point)=0 from rfl,zero_add]
    exact ⟨delta r Q,by rw [show delta r (0:(E a b).Point)=1 from rfl,one_mul]⟩
  | some x y hP =>
    cases Q with
    | zero =>
      rw [show (Point.zero : (E a b).Point)=0 from rfl,add_zero]
      exact ⟨_,by rw [show delta r (0:(E a b).Point)=1 from rfl,mul_one]⟩
    | some X Y hQ =>
      by_cases hn : x=X ∧ y=(E a b).negY X Y
      · rw [Point.add_of_Y_eq hn.1 hn.2]
        obtain ⟨rfl,_⟩ := hn
        refine ⟨component (deriv a b r) (x-r),?_⟩
        rw [show delta r (0:(E a b).Point)=1 from rfl,mul_one]
        rfl
      · rw [Point.add_some hn]
        exact chord hr hP.1 hQ.1 hn

theorem d0_add (P Q : (E a b).Point) : IsSquare (d0 P * d0 Q * d0 (P+Q)) :=
  delta_add (by simp) P Q

theorem d1_add (P Q : (E a b).Point) : IsSquare (d1 P * d1 Q * d1 (P+Q)) :=
  delta_add (by simp) P Q

theorem d2_add (P Q : (E a b).Point) : IsSquare (d2 P * d2 Q * d2 (P+Q)) :=
  delta_add (by simp) P Q

theorem delta_ne_zero (hd : deriv a b r ≠ 0) (P : (E a b).Point) : delta r P ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y h =>
    change component (deriv a b r) (x-r) ≠ 0
    unfold component
    split <;> assumption

theorem delta_double (hr : r*(r+a)*(r+b)=0) (hd : deriv a b r ≠ 0) (P : (E a b).Point) :
    IsSquare (delta r ((2:ℕ) • P)) := by
  have hh : IsSquare (delta r P * delta r P) := ⟨_,rfl⟩
  have h := (delta_add hr P P).div hh
  have hn := delta_ne_zero hd P
  rw [mul_div_cancel_left₀ _ (mul_ne_zero hn hn)] at h
  rwa [two_nsmul]

/-- Recover all three ordinary square conditions, including when a
component was evaluated using the derivative instead of the abscissa. -/
theorem three_squares {x y : K} (h2 : (2:K) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : (E a b).Nonsingular x y)
    (h0 : IsSquare (d0 (Point.some x y h))) (h1 : IsSquare (d1 (Point.some x y h))) :
    IsSquare x ∧ IsSquare (x+a) ∧ IsSquare (x+b) := by
  rw [d0_some] at h0
  rw [d1_some] at h1
  by_cases hx : x=0
  · subst x
    rw [ite_eq_left rfl] at h0
    rw [ite_eq_right (Ne.symm (neg_ne_zero.mpr ha)),zero_add] at h1
    have hB := h0.div h1
    rw [mul_div_cancel_left₀ _ ha] at hB
    rw [zero_add,zero_add]
    exact ⟨⟨0,(zero_mul _).symm⟩,h1,hB⟩
  rw [ite_eq_right hx] at h0
  by_cases hx' : x= -a
  · subst x
    rw [ite_eq_left rfl] at h1
    have hB := h1.div h0
    rw [div_neg,mul_div_cancel_left₀ _ ha,neg_sub] at hB
    rw [neg_add_cancel,neg_add_eq_sub]
    exact ⟨h0,⟨0,(zero_mul _).symm⟩,hB⟩
  rw [ite_eq_right hx'] at h1
  have he := (SevenSquareHalf.nonsingular_iff h2 ha hb hab).mp h
  have hm : x*(x+a) ≠ 0 := mul_ne_zero hx (fun hz => hx' (eq_neg_of_add_eq_zero_left hz))
  refine ⟨h0,h1,?_⟩
  rw [← mul_div_cancel_left₀ (x+b) hm,← he]
  exact (IsSquare.sq y).div (h0.mul h1)

/-- The two-component kernel is the image of doubling, including the
point at infinity and all affine two-torsion points. -/
theorem two_components_iff_double (h2 : (2:K) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (P : (E a b).Point) :
    IsSquare (d0 P) ∧ IsSquare (d1 P) ↔ ∃ Q : (E a b).Point, (2:ℕ) • Q = P := by
  constructor
  · rintro ⟨h0,h1⟩
    cases P with
    | zero => exact ⟨0,by rw [smul_zero]; rfl⟩
    | some x y h =>
      obtain ⟨hx,hx1,hx2⟩ := three_squares h2 ha hb hab h h0 h1
      obtain ⟨u,v,_,hQ,hh⟩ := of_three_squares h2 ha hb hab h hx hx1 hx2
      exact ⟨Point.some u v hQ,hh⟩
  · rintro ⟨Q,hQ⟩
    rw [← hQ]
    have hd0 : deriv a b 0 ≠ 0 := by simpa [deriv] using mul_ne_zero ha hb
    have hd1 : deriv a b (-a) ≠ 0 := by
      rw [show deriv a b (-a)=a*(a-b) by unfold deriv; ring]
      exact mul_ne_zero ha (sub_ne_zero.mpr hab)
    exact ⟨delta_double (by simp) hd0 Q,delta_double (by simp) hd1 Q⟩

end CyclotomicForms.SevenSquareKummer
