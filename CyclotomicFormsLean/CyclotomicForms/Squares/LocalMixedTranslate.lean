import CyclotomicForms.Squares.LocalMixedForm

/-! Translation by the two-torsion point (-a,0) on x-coordinates. -/
namespace CyclotomicForms.SquareDescent
variable {K k : Type*} [Field K] [Field k] [CharZero K]
  {a b x y z r d c D : K} {p : Place K k} {e : k}

theorem Place.Form.mem (h : p.Form c e) : c ∈ p.O := by
  obtain ⟨l,j,u,T,I,hl,_,hj,_,hu,rfl⟩ := h
  exact p.O.add_mem (((hl.pow 2).mul (p.one.add (p.two.mul hj))).mem)
    (p.O.mul_mem p.four.mem hu)

namespace LocalParams
def doubleX (a b x : K) : K := (x^2-a*b)^2/(x*(x+a)*(x+b))

omit [CharZero K] in
theorem translated_value (ha : a≠0) (hab : a ≠ b) (hx : x ≠ 0)
    (hxa : x+a ≠ 0) (hxb : x+b ≠ 0) :
    doubleX a b (-a*(x+b)/(x+a))=doubleX a b x := by
  let X := -a*(x+b)/(x+a)
  have h1 : X+a=a*(a-b)/(x+a) := by unfold X; field_simp; ring
  have h2 : X+b= -(a-b)*x/(x+a) := by unfold X; field_simp; ring
  have h3 : X^2-a*b=a*(a-b)*(x^2-a*b)/(x+a)^2 := by
    unfold X
    field_simp
    ring
  change doubleX a b X = _
  unfold doubleX
  rw [h1,h2,h3]
  unfold X
  have hn := sub_ne_zero.mpr hab
  field_simp

omit [CharZero K] in
theorem translated_rep (hx0 : x ≠ 0) (hxa : x+a ≠ 0)
    (hy : y^2=x*(x+a)*(x+b)) (hx : x=d*z^2) :
    -a*(x+b)/(x+a) = (-a*d)*(z*(y/(x*(x+a))))^2 := by
  rw [mul_pow,← mul_assoc, mul_assoc (-a) d,← hx,div_pow,hy]
  field_simp

omit [CharZero K] in
theorem translated_char (hr : r ≠ 0) (hc : c ≠ 0) (hxa : x+a ≠ 0)
    (h : x+a=c*r^2) (hD : a*(a-b)=4*D) :
    -a*(x+b)/(x+a)+a = c*D*(2/(c*r))^2 := by
  rw [show -a*(x+b)/(x+a)+a=a*(a-b)/(x+a) by field_simp; ring,hD,h]
  field_simp
  ring

end LocalParams
end CyclotomicForms.SquareDescent
