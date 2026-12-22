module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit halving on Y² = X(X+a)(X+b)

The field has characteristic different from two and the roots are distinct.
We use the signs and tangent convention of §2 of DESCENT.md. The conclusion
uses mathlib's addition on affine Weierstrass points. The two-square version
recovers the third root directly when the original ordinate is nonzero.
-/

public section
namespace CyclotomicForms.SevenSquareHalf

open WeierstrassCurve.Affine
variable {K : Type*} [Field K] {a b X Y p q r x y : K}

def E (a b : K) : WeierstrassCurve.Affine K :=
  { a₁ := 0, a₂ := a+b, a₃ := 0, a₄ := a*b, a₆ := 0 }

def d (p q r : K) := p*q+q*r+r*p
def e (p q r : K) := p+q+r
def halfX (X p q r : K) := X+d p q r
def halfY (p q r : K) := p*q*r-e p q r*d p q r

/-- Three distinct roots and nonzero two imply good discriminant. -/
theorem disc_ne (h2 : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (E a b).Δ ≠ 0 := by
  have h : (E a b).Δ = 2^4*a^2*b^2*(a-b)^2 := by
    simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [h]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ ha))
    (pow_ne_zero _ hb)) (pow_ne_zero _ (sub_ne_zero.mpr hab))

theorem nonsingular_iff (h2 : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (E a b).Nonsingular X Y ↔ Y^2 = X*(X+a)*(X+b) := by
  rw [← equation_iff_nonsingular_of_Δ_ne_zero (disc_ne h2 ha hb hab),equation_iff]
  simp only [E,zero_mul,add_zero]
  rw [show X^3+(a+b)*X^2+a*b*X=X*(X+a)*(X+b) by ring]

theorem ordinate (p q r : K) : halfY p q r = -((p+q)*(q+r)*(r+p)) := by
  unfold halfY e d
  ring

theorem ordinate_ne (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hp : p^2=X) (hq : q^2=X+a) (hr : r^2=X+b) : halfY p q r ≠ 0 := by
  have hpq : p+q ≠ 0 := by
    intro h
    apply ha
    linear_combination hp - hq - (p-q)*h
  have hqr : q+r ≠ 0 := by
    intro h
    apply hab
    linear_combination hr - hq + (q-r)*h
  have hrp : r+p ≠ 0 := by
    intro h
    apply hb
    linear_combination hp - hr + (r-p)*h
  rw [ordinate]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hpq hqr) hrp)

/-- The tangent numerator, the half-point equation, and both doubled coordinates. -/
theorem identities (hp : p^2=X) (hq : q^2=X+a) (hr : r^2=X+b) (hs : p*q*r= -Y) :
    let u := halfX X p q r
    let v := halfY p q r
    let m := -e p q r
    v^2=u*(u+a)*(u+b) ∧
    3*u^2+2*(a+b)*u+a*b=2*v*m ∧
    m^2-(a+b)-u-u=X ∧ m*(u-X)-v=Y := by
  have ha : a=q^2-X := by linear_combination -hq
  have hb : b=r^2-X := by linear_combination -hr
  have hy : Y= -(p*q*r) := by linear_combination hs
  rw [ha,hb,hy,← hp]
  simp only [halfX,halfY,e,d]
  exact ⟨by ring,by ring,by ring,by ring⟩

section Addition
variable [DecidableEq K]

omit [DecidableEq K] in
private theorem nonvertical (a b x : K) (h2 : (2:K) ≠ 0) (hy : y ≠ 0) :
    y ≠ (E a b).negY x y := by
  intro h
  simp only [negY,E,zero_mul,sub_zero] at h
  apply mul_ne_zero h2 hy
  linear_combination h

theorem tangent (h2 : (2:K) ≠ 0) (hy : y ≠ 0) :
    (E a b).slope x x y y = (3*x^2+2*(a+b)*x+a*b)/(2*y) := by
  rw [slope_of_Y_ne rfl (nonvertical a b x h2 hy)]
  simp only [E,negY,zero_mul,sub_zero]
  rw [show y - -y = 2*y by ring]

/-- The group law for any nonvertical tangent in this model. -/
theorem double_point {m : K} (h2 : (2:K) ≠ 0) (hy : y ≠ 0)
    (h : (E a b).Nonsingular x y) (hQ : (E a b).Nonsingular X Y)
    (hm : 3*x^2+2*(a+b)*x+a*b=2*y*m)
    (hx : m^2-(a+b)-x-x=X) (hY : m*(x-X)-y=Y) :
    (2:ℕ) • Point.some x y h = Point.some X Y hQ := by
  have hs : (E a b).slope x x y y = m := by
    rw [tangent h2 hy,div_eq_iff (mul_ne_zero h2 hy),hm,mul_comm]
  rw [two_nsmul,Point.add_self_of_Y_ne (nonvertical a b x h2 hy),Point.some.injEq,hs]
  have hx' : (E a b).addX x x m = X := by simpa only [addX,E,zero_mul,add_zero] using hx
  refine ⟨hx',?_⟩
  rw [addY,negAddY,hx']
  simp only [negY,E,zero_mul,sub_zero]
  linear_combination hY

/-- Closed duplication formula in the group, including the reflected ordinate. -/
theorem duplication (h2 : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h : (E a b).Nonsingular x y) (hy : y ≠ 0) :
    let m := (3*x^2+2*(a+b)*x+a*b)/(2*y)
    let u := (x^2-a*b)^2/(4*y^2)
    let v := m*(x-u)-y
    ∃ hQ : (E a b).Nonsingular u v, (2:ℕ) • Point.some x y h = Point.some u v hQ := by
  intro m u v
  have he := (nonsingular_iff h2 ha hb hab).mp h
  have hm : 2*y*m = 3*x^2+2*(a+b)*x+a*b := mul_div_cancel₀ _ (mul_ne_zero h2 hy)
  have hx : m^2-(a+b)-x-x=u := by
    have hn : 4*y^2 ≠ 0 := by rw [show (4:K)*y^2=(2*y)^2 by ring]; exact pow_ne_zero _ (mul_ne_zero h2 hy)
    apply (eq_div_iff hn).mpr
    linear_combination (2*y*m+(3*x^2+2*(a+b)*x+a*b))*hm - 4*(a+b+x+x)*he
  have hs : (E a b).slope x x y y = m := tangent h2 hy
  have hx' : (E a b).addX x x m = u := by simpa only [addX,E,zero_mul,add_zero] using hx
  have hy' : (E a b).addY x x y m = v := by
    rw [addY,negAddY,hx']
    simp only [v,negY,E,zero_mul,sub_zero]
    ring
  have hQ := nonsingular_add h h (fun hh => nonvertical a b x h2 hy hh.2)
  rw [hs,hx',hy'] at hQ
  exact ⟨hQ,double_point h2 hy h hQ hm.symm hx rfl⟩

/-- Explicit signed square roots give a half with nonzero ordinate and tangent slope −e. -/
theorem signed_half (h2 : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hQ : (E a b).Nonsingular X Y)
    (hp : p^2=X) (hq : q^2=X+a) (hr : r^2=X+b) (hs : p*q*r= -Y) :
    let u := halfX X p q r
    let v := halfY p q r
    v ≠ 0 ∧ (E a b).slope u u v v = -e p q r ∧
      ∃ h : (E a b).Nonsingular u v, (2:ℕ) • Point.some u v h = Point.some X Y hQ := by
  have hv := ordinate_ne ha hb hab hp hq hr
  obtain ⟨he,hm,hx,hy⟩ := identities hp hq hr hs
  have h := (nonsingular_iff h2 ha hb hab).mpr he
  refine ⟨hv,?_,h,double_point h2 hv h hQ hm hx hy⟩
  rw [tangent h2 hv,div_eq_iff (mul_ne_zero h2 hv),hm,mul_comm]

/-- Signs are chosen so that pqr equals minus the original ordinate.
This version also works when that ordinate is zero. -/
theorem of_three_squares (h2 : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hQ : (E a b).Nonsingular X Y) (h0 : IsSquare X) (h1 : IsSquare (X+a))
    (h2' : IsSquare (X+b)) :
    ∃ u v : K, v ≠ 0 ∧ ∃ h : (E a b).Nonsingular u v,
      (2:ℕ) • Point.some u v h = Point.some X Y hQ := by
  obtain ⟨p,hp⟩ := h0
  obtain ⟨q,hq⟩ := h1
  obtain ⟨r,hr⟩ := h2'
  rw [← sq] at hp hq hr
  have hy : (p*q*r)^2 = (-Y)^2 := by
    rw [neg_sq,mul_pow,mul_pow,← hp,← hq,← hr,(nonsingular_iff h2 ha hb hab).mp hQ]
  obtain ⟨s,hs,he⟩ : ∃ s : K, s^2=X+b ∧ p*q*s= -Y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h | h
    · exact ⟨r,hr.symm,h⟩
    · exact ⟨-r,by rw [neg_sq,← hr],by rw [mul_neg,h,neg_neg]⟩
  obtain ⟨hv,_,h,hh⟩ := signed_half h2 ha hb hab hQ hp.symm hq.symm hs he
  exact ⟨_,_,hv,h,hh⟩

/-- For a non-two-torsion point the first two square conditions suffice. -/
theorem of_two_squares (h2 : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hQ : (E a b).Nonsingular X Y) (hY : Y ≠ 0) (h0 : IsSquare X) (h1 : IsSquare (X+a)) :
    ∃ u v : K, v ≠ 0 ∧ ∃ h : (E a b).Nonsingular u v,
      (2:ℕ) • Point.some u v h = Point.some X Y hQ := by
  have he := (nonsingular_iff h2 ha hb hab).mp hQ
  have hn : X*(X+a) ≠ 0 := left_ne_zero_of_mul (he ▸ pow_ne_zero 2 hY)
  apply of_three_squares h2 ha hb hab hQ h0 h1
  rw [← mul_div_cancel_left₀ (X+b) hn,← he]
  exact (IsSquare.sq Y).div (h0.mul h1)

end Addition
end CyclotomicForms.SevenSquareHalf
