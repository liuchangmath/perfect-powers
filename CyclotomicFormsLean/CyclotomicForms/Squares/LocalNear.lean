import CyclotomicForms.Squares.LocalShift

/-! Exclude rational and twisted rational abscissas close to either sign
of the pivot, by the leading term of the chord formula. -/
namespace CyclotomicForms.SquareDescent.LocalParams
open SevenSquareHalf WeierstrassCurve.Affine

variable {K k : Type*} [Field K] [Field k] [CharZero K] {a b x y w z : K}
  {v : Place K k} {r : k} {n : ℕ}

private theorem near_identity {s : K} (hs : s ≠ 0)
    (h : (z-1)*(x-1)^2=SevenSquareKummer.deriv a b 1*(x-1)+2*w^2-2*w*y) :
    ((z-1)/(8*s))*(s^2*x-s^2)^2 =
      (s/2)*((a+1)/4+(b+1)/4+4*((a+1)/4)*((b+1)/4))*(s^2*x-s^2) +
      4*s^3*(w/4)^2-(w/4)*(s^3*y) := by
  unfold SevenSquareKummer.deriv at h
  calc
    _ = (s^3/8)*((z-1)*(x-1)^2) := by field_simp
    _ = _ := by rw [h]; ring

private theorem ratio_ne_one {d f g : k} (hr : r ≠ 0) (hrd : r ≠ d)
    (hf : f^2=d) (hg : g^2=r^3) : f*g/r^2 ≠ 1 := by
  intro he
  rw [div_eq_iff (pow_ne_zero 2 hr),one_mul] at he
  have hh := congrArg (fun t : k ↦ t^2) he
  change (f*g)^2=(r^2)^2 at hh
  rw [mul_pow,hf,hg,show (r^2)^2 = r*r^3 by ring] at hh
  exact hrd (mul_right_cancel₀ (pow_ne_zero 3 hr) hh.symm)

variable (L : LocalParams a b v)
include L

theorem near_lead (hP : (E a b).Nonsingular 1 w) (hV : (E a b).Nonsingular x y)
    (hx : v.Leading x n r) (hn : 2 ≤ n) (hr : r ≠ L.A*L.B)
    (h : (z-1)*(x-1)^2=SevenSquareKummer.deriv a b 1*(x-1)+2*w^2-2*w*y) :
    ∃ c, v.Red ((z-1)/(8*2^n)) c ∧ c ≠ 0 ∧ c ≠ 1 := by
  obtain ⟨f,hf,hf2,hf0⟩ := L.pivot_y hP
  obtain ⟨g,hg,hg2,hg0⟩ := L.scaled_y hV hx
  let s := (2:K)^n
  have hs0 : s ≠ 0 := pow_ne_zero _ (by norm_num)
  have hs : v.Red s 0 := v.red_pow_two v.two hx.pos
  have ht : v.Red (s/2) 0 := by
    have he : s=2*(2:K)^(n-1) := by
      rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [he,mul_div_cancel_left₀ _ (by norm_num : (2:K) ≠ 0)]
    exact v.red_pow_two v.two (by omega)
  have hD := hx.red.sub (hs.pow 2)
  simp only [zero_pow (by decide : 2 ≠ 0),sub_zero] at hD
  have hDer := (L.hA.add L.hB).add ((v.four.mul L.hA).mul L.hB)
  have hh := (((ht.mul hDer).mul hD).add ((v.four.mul (hs.pow 3)).mul (hf.pow 2))).sub
    (hf.mul hg)
  simp only [zero_mul,add_zero,zero_sub,v.neg_eq] at hh
  rw [← near_identity hs0 h] at hh
  exact ⟨_,hh.cancel (hD.pow 2) (pow_ne_zero 2 hx.ne),
    div_ne_zero (mul_ne_zero hf0 hg0) (pow_ne_zero 2 hx.ne),
    ratio_ne_one hx.ne hr hf2 hg2⟩

theorem near_exclude {c : k} (hc : v.Red ((z-1)/(8*2^n)) c) (hc0 : c ≠ 0)
    (hc1 : c ≠ 1) : ¬ ∃ q : ℚ, z=(q:K) ∨ z=a*b*(q:K) := by
  rintro ⟨q,hq|hq⟩
  · subst z
    apply hc1
    refine Place.Red.rational (v := v) (q := (q-1)/(8*2^n)) ?_ hc0
    push_cast
    exact hc
  · have hh := (v.two.mul (v.two.pow n)).mul hc
    rw [zero_mul,zero_mul,show (2:K)*2^n*((z-1)/(8*2^n))=(z-1)/4 by field_simp; ring] at hh
    exact L.twisted hh q hq

variable [DecidableEq K]

theorem near_affine (hP : (E a b).Nonsingular 1 w) (hV : (E a b).Nonsingular x y)
    (hn : 2 ≤ v.depth (Point.some x y hV)) (hs : L.safe (Point.some x y hV)) :
    ¬ Candidate a b (Point.some 1 w hP + Point.some x y hV) := by
  obtain ⟨n,r,hx,_,hr⟩ := hs
  change 2 ≤ v.xdepth x at hn
  rw [hx.depth_eq] at hn
  have hne : 1 ≠ x := by
    rintro rfl
    have hh := hx.red
    rw [mul_one] at hh
    exact hx.ne (by simpa using hh.unique ((v.red_pow_two v.two hx.pos).pow 2))
  obtain ⟨z,t,hZ,he,hh⟩ := chord hP hV (L.eqn hP) (L.eqn hV) hne
  obtain ⟨c,hc,hc0,hc1⟩ := L.near_lead hP hV hx hn hr hh
  rw [he]
  exact L.near_exclude hc hc0 hc1

theorem near (hP : (E a b).Nonsingular 1 w) (U V : (E a b).Point)
    (hu : U = Point.some 1 w hP ∨ U = -Point.some 1 w hP)
    (hn : 2 ≤ v.depth V) (hs : L.safe V) : ¬ Candidate a b (U+V) := by
  cases V with
  | zero => exact (Nat.not_succ_le_zero 1 hn).elim
  | some x y hV =>
    rcases hu with rfl|rfl
    · exact L.near_affine hP hV hn hs
    · rw [Point.neg_some]
      exact L.near_affine _ hV hn hs

end CyclotomicForms.SquareDescent.LocalParams
