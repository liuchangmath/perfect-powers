import CyclotomicForms.Squares.LocalDepth

/-! Doubling preserves the dyadic leading coefficient and increments the depth.
At an affine point with abscissa 1 the first double is safe. -/
namespace CyclotomicForms.SquareDescent.LocalParams
open SevenSquareHalf WeierstrassCurve.Affine

variable {K k : Type*} [Field K] [Field k] [CharZero K] {a b x y : K}
  {v : Place K k} {r : k} {n : ℕ} (L : LocalParams a b v)
include L

theorem eqn (h : (E a b).Nonsingular x y) : y^2=x*(x+a)*(x+b) :=
  (SevenSquareHalf.nonsingular_iff (by norm_num) L.ha L.hb L.hab).mp h

theorem scaled_y (h : (E a b).Nonsingular x y) (hx : v.Leading x n r) :
    ∃ t, v.Red (((2:K)^n)^3*y) t ∧ t^2=r^3 ∧ t≠0 := by
  let s := (2:K)^n
  have hs : v.Red s 0 := v.red_pow_two v.two hx.pos
  have h0 := hs.pow 2
  have h1 := hx.red.add (h0.mul L.ra)
  have h2 := hx.red.add (h0.mul L.rb)
  have h3 : v.Red ((s^3*y)^2) (r^3) := by
    have he : (s^3*y)^2 = (s^2*x)*(s^2*x+s^2*a)*(s^2*x+s^2*b) := by
      rw [mul_pow,L.eqn h]; ring
    rw [he,show r^3 = r*r*r by ring]
    simpa only [zero_pow (by decide : 2≠0),zero_mul,add_zero] using
      (hx.red.mul h1).mul h2
  obtain ⟨t,ht⟩ := Place.red_of_mem (Place.integral_of_sq h3.mem)
  have ht2 := (ht.pow 2).unique h3
  exact ⟨t,ht,ht2,by intro hz; exact pow_ne_zero 3 hx.ne (by rw [← ht2,hz]; norm_num)⟩

theorem double_lead (h : (E a b).Nonsingular x y) (hx : v.Leading x n r) :
    y ≠ 0 ∧ v.Leading ((x^2-a*b)^2/(4*y^2)) (n+1) r := by
  obtain ⟨t,ht,ht2,ht0⟩ := L.scaled_y h hx
  have hy : y ≠ 0 := right_ne_zero_of_mul (ht.ne ht0)
  let s := (2:K)^n
  have hs : v.Red s 0 := v.red_pow_two v.two hx.pos
  have hn := (hx.red.pow 2).sub ((hs.pow 4).mul L.rab)
  have hu := (hn.pow 2).div (ht.pow 2) (pow_ne_zero 2 ht0)
  have hr := hx.ne
  have he : ((2:K)^(n+1))^2*((x^2-a*b)^2/(4*y^2)) =
      ((s^2*x)^2-s^4*(a*b))^2/(s^3*y)^2 := by
    rw [pow_succ (2:K) n]
    change (s*2)^2*_ = _
    have hs0 : s ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
    ring
  refine ⟨hy,Nat.succ_pos _,hr,?_⟩
  rw [he]
  rw [zero_pow (by decide : 4 ≠ 0),zero_mul,sub_zero,ht2,show (r^2)^2/r^3 = r
    by field_simp] at hu
  exact hu

theorem pivot_y (h : (E a b).Nonsingular 1 y) :
    ∃ t, v.Red (y/4) t ∧ t^2=L.A*L.B ∧ t≠0 := by
  have h0 : v.Red ((y/4)^2) (L.A*L.B) := by
    rw [show (y/4)^2=(a+1)/4*((b+1)/4) by rw [div_pow,L.eqn h]; ring]
    exact L.hA.mul L.hB
  obtain ⟨t,ht⟩ := Place.red_of_mem (Place.integral_of_sq h0.mem)
  have ht2 := (ht.pow 2).unique h0
  exact ⟨t,ht,ht2,by intro hz; exact mul_ne_zero L.A0 L.B0 (by rw [← ht2,hz]; norm_num)⟩

theorem pivot_lead (h : (E a b).Nonsingular 1 y) :
    y ≠ 0 ∧ v.Leading (((1:K)^2-a*b)^2/(4*y^2)) 1 ((L.A+L.B)^2/(L.A*L.B)) := by
  obtain ⟨t,ht,ht2,ht0⟩ := L.pivot_y h
  have hy : y ≠ 0 := by intro hz; exact (ht.ne ht0) (by rw [hz,zero_div])
  have hh := (L.rD.pow 2).div (ht.pow 2) (pow_ne_zero 2 ht0)
  rw [ht2] at hh
  refine ⟨hy,by decide,div_ne_zero (pow_ne_zero 2 L.sum0) (mul_ne_zero L.A0 L.B0),?_⟩
  convert hh using 1
  field_simp
  ring

variable [DecidableEq K]

theorem double (V : (E a b).Point) (hd : 0 < v.depth V) :
    v.depth ((2:ℕ) • V) = v.depth V + 1 ∧ (L.safe V → L.safe ((2:ℕ) • V)) := by
  cases V with
  | zero => exact (lt_irrefl 0 hd).elim
  | some x y h =>
    obtain ⟨r,hr⟩ := Place.xdepth_spec (v := v) (x := x) hd
    obtain ⟨hy,hu⟩ := L.double_lead h hr
    obtain ⟨hq,he⟩ := duplication (by norm_num) L.ha L.hb L.hab h hy
    rw [he]
    refine ⟨hu.depth_eq,?_⟩
    rintro ⟨m,s,hs,h1,h2⟩
    obtain rfl := (hr.unique hs).2
    exact ⟨_,_,hu,h1,h2⟩

theorem pivot (h : (E a b).Nonsingular 1 y) :
    v.depth ((2:ℕ) • Point.some 1 y h) = 1 ∧ L.safe ((2:ℕ) • Point.some 1 y h) := by
  obtain ⟨hy,hu⟩ := L.pivot_lead h
  obtain ⟨hq,he⟩ := duplication (by norm_num) L.ha L.hb L.hab h hy
  rw [he]
  exact ⟨hu.depth_eq,_,_,hu,L.lead1,L.leadAB⟩

end CyclotomicForms.SquareDescent.LocalParams
