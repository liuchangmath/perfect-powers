import CyclotomicForms.Squares.LocalDouble
import CyclotomicForms.Squares.LocalFormula

/-! Translation of a depth-one point by a point of depth at least two. -/
namespace CyclotomicForms.SquareDescent
open SevenSquareHalf WeierstrassCurve.Affine

variable {K k : Type*} [Field K] [Field k] {a b x y u w z : K}
  {v : Place K k} {r c : k} {n : ℕ}

theorem Place.Red.cancel (h : v.Red (x*y) c) (hy : v.Red y r) (hr : r ≠ 0) :
    v.Red x (c/r) := by
  have he := h.div hy hr
  rwa [mul_div_cancel_right₀ _ (hy.ne hr)] at he

namespace LocalParams
private theorem shift_identity {s t : K} (hs : s=2*t)
    (h : (z-u)*(x-u)^2=SevenSquareKummer.deriv a b u*(x-u)+2*w^2-2*w*y) :
    (4*z-4*u)*(s^2*x-t^2*(4*u))^2 =
      t^2*(3*(4*u)^2+8*(a+b)*(4*u)+16*(a*b))*(s^2*x-t^2*(4*u)) +
      2*t^4*(8*w)^2-s*(8*w)*(s^3*y) := by
  subst s
  unfold SevenSquareKummer.deriv at h
  linear_combination 4*(2*t)^4*h

variable [CharZero K] (L : LocalParams a b v)
include L

theorem shift_lead (hU : (E a b).Nonsingular u w) (hV : (E a b).Nonsingular x y)
    (hu : v.Leading u 1 c) (hx : v.Leading x n r) (hn : 2 ≤ n)
    (h : (z-u)*(x-u)^2=SevenSquareKummer.deriv a b u*(x-u)+2*w^2-2*w*y) :
    v.Leading z 1 c := by
  obtain ⟨f,hf,_,_⟩ := L.scaled_y hU hu
  obtain ⟨g,hg,_,_⟩ := L.scaled_y hV hx
  let s := (2:K)^n
  let t := (2:K)^(n-1)
  have hst : s=2*t := by
    unfold s t
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hs : v.Red s 0 := v.red_pow_two v.two hx.pos
  have ht : v.Red t 0 := v.red_pow_two v.two (by omega : 0 < n-1)
  have hu4 := hu.red
  norm_num at hu4 hf
  have hD := hx.red.sub ((ht.pow 2).mul hu4)
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero] at hD
  have h3 : v.Red 3 3 := by simpa using v.natCast 3
  have h8 : v.Red 8 8 := by simpa using v.natCast 8
  have h16 : v.Red 16 16 := by simpa using v.natCast 16
  have hDer := ((h3.mul (hu4.pow 2)).add ((h8.mul (L.ra.add L.rb)).mul hu4)).add
    (h16.mul L.rab)
  have hh := ((((ht.pow 2).mul hDer).mul hD).add
    ((v.two.mul (ht.pow 4)).mul (hf.pow 2))).sub ((hs.mul hf).mul hg)
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,sub_zero] at hh
  rw [← shift_identity hst h] at hh
  have hz := (hh.cancel (hD.pow 2) (pow_ne_zero 2 hx.ne)).add hu4
  rw [sub_add_cancel,zero_div,zero_add] at hz
  exact ⟨hu.pos,hu.ne,by norm_num; exact hz⟩

variable [DecidableEq K]

theorem shift_affine (hU : (E a b).Nonsingular u w) (hV : (E a b).Nonsingular x y)
    (hu : v.Leading u 1 c) (hx : v.Leading x n r) (hn : 2 ≤ n)
    (hc : c ≠ 1) (hc' : c ≠ L.A*L.B) :
    0 < v.depth (Point.some u w hU + Point.some x y hV) ∧
      L.safe (Point.some u w hU + Point.some x y hV) := by
  have hne : u ≠ x := by
    rintro rfl
    have := (hu.unique hx).1
    omega
  obtain ⟨z,t,hZ,he,hh⟩ := chord hU hV (L.eqn hU) (L.eqn hV) hne
  have hz := L.shift_lead hU hV hu hx hn hh
  rw [he]
  exact ⟨lt_of_lt_of_eq hz.pos hz.depth_eq.symm,_,_,hz,hc,hc'⟩

theorem shift (hP : (E a b).Nonsingular 1 w) (V : (E a b).Point)
    (hn : 2 ≤ v.depth V) :
    0 < v.depth ((2:ℕ) • Point.some 1 w hP + V) ∧
      L.safe ((2:ℕ) • Point.some 1 w hP + V) := by
  cases V with
  | zero => exact (Nat.not_succ_le_zero 1 hn).elim
  | some x y hV =>
    obtain ⟨r,hx⟩ := Place.xdepth_spec (x := x) (v := v) (lt_of_lt_of_le (by decide : 0<2) hn)
    obtain ⟨hw,hu⟩ := L.pivot_lead hP
    obtain ⟨hU,he⟩ := duplication (by norm_num) L.ha L.hb L.hab hP hw
    rw [he]
    exact L.shift_affine hU hV hu hx hn L.lead1 L.leadAB

end LocalParams
end CyclotomicForms.SquareDescent
