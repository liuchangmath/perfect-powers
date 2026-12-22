import CyclotomicForms.Squares.LocalDouble
import CyclotomicForms.Squares.LocalFormula

/-! A nonzero fourth multiple has positive dyadic depth. -/
namespace CyclotomicForms.SquareDescent
open SevenSquareHalf SevenSquareKummer WeierstrassCurve.Affine

variable {K k : Type*} [Field K] [Field k] [CharZero K] {a b x y : K}
  {v : Place K k} {r : k}

theorem Place.square_one (v : Place K k) (h : r^2=1) : r = 1 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show r^2=(1:k)^2 by simpa using h) with h|h
  · exact h
  · exact h.trans (v.neg_eq 1)

theorem Place.Red.square_lift (h : v.Red x 1) (hsq : IsSquare x) :
    (x-1)/4 ∈ v.O := by
  obtain ⟨u,hu⟩ := hsq
  rw [← sq] at hu
  subst x
  obtain ⟨t,ht⟩ := Place.red_of_mem (Place.integral_of_sq h.mem)
  have he := v.square_one ((ht.pow 2).unique h)
  have h0 := ht.sub v.one
  rw [he,sub_self] at h0
  obtain ⟨w,hw,hw'⟩ := h0.factor
  rw [show u=1+2*w by linear_combination hw',show ((1+2*w)^2-1)/4=w^2+w by ring]
  exact v.O.add_mem (v.O.pow_mem hw _) hw

theorem Place.Red.nonintegral_ratio (h : v.Red x r) (hr : r ≠ 0)
    (hy : y ∈ v.O) (hy0 : y ≠ 0) : x/(2*y) ∉ v.O := by
  intro hm
  obtain ⟨s,hs⟩ := Place.red_of_mem hm
  obtain ⟨t,ht⟩ := Place.red_of_mem hy
  have he := hs.mul (v.two.mul ht)
  rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hy0),zero_mul,mul_zero] at he
  exact hr (h.unique he)

namespace LocalParams
variable (L : LocalParams a b v)
include L

private theorem ratio_nonintegral (h : (E a b).Nonsingular x y)
    (hy : y ≠ 0) (hsq : IsSquare x) (hx : x ∈ v.O) :
    (x^2-a*b)/(2*y) ∉ v.O := by
  obtain ⟨r,hr⟩ := Place.red_of_mem hx
  by_cases h1 : r=1
  · subst r
    obtain ⟨d,hd⟩ := Place.red_of_mem (hr.square_lift hsq)
    have hy4 : y/4 ∈ v.O := by
      apply Place.integral_of_sq
      rw [show (y/4)^2=x*((x-1)/4+(a+1)/4)*((x-1)/4+(b+1)/4)
        by rw [div_pow,L.eqn h]; ring]
      exact ((hr.mul (hd.add L.hA)).mul (hd.add L.hB)).mem
    have hs := ((hr.add v.one).mul hd).add L.rD
    rw [show (1:k)+1=0 by rw [one_add_one_eq_two,v.two_zero],zero_mul,zero_add,
      show (x+1)*((x-1)/4)+(1-a*b)/4=(x^2-a*b)/4 by ring] at hs
    rw [show (x^2-a*b)/(2*y)=((x^2-a*b)/4)/(2*(y/4)) by field_simp]
    exact hs.nonintegral_ratio L.sum0 hy4 (div_ne_zero hy (by norm_num))
  · have hu := (hr.pow 2).sub L.rab
    have hn : r^2-1 ≠ 0 := sub_ne_zero.mpr (mt v.square_one h1)
    apply hu.nonintegral_ratio hn _ hy
    apply Place.integral_of_sq
    rw [L.eqn h]
    exact ((hr.mul (hr.add L.ra)).mul (hr.add L.rb)).mem

theorem square_double (h : (E a b).Nonsingular x y) (hy : y ≠ 0) (hsq : IsSquare x) :
    ∃ n r, v.Leading ((x^2-a*b)^2/(4*y^2)) n r := by
  by_cases hx : x ∈ v.O
  · have hn := L.ratio_nonintegral h hy hsq hx
    rw [show (x^2-a*b)^2/(4*y^2)=((x^2-a*b)/(2*y))^2 by rw [div_pow,mul_pow]; norm_num]
    exact Place.of_nonintegral_sq hn
  · obtain ⟨u,hu⟩ := hsq
    rw [← sq] at hu
    subst x
    have hn : u ∉ v.O := fun hm ↦ hx (v.O.pow_mem hm _)
    obtain ⟨n,r,hr⟩ := Place.of_nonintegral_sq hn
    exact ⟨_,_,(L.double_lead h hr).2⟩

theorem four [DecidableEq K] (S : (E a b).Point) (h : (4:ℕ) • S ≠ 0) :
    0 < v.depth ((4:ℕ) • S) := by
  have hd0 : deriv a b 0 ≠ 0 := by simpa [SevenSquareKummer.deriv] using mul_ne_zero L.ha L.hb
  have hsq : IsSquare (d0 ((2:ℕ) • S)) := delta_double (by simp) hd0 S
  rw [show (4:ℕ) • S = (2:ℕ) • ((2:ℕ) • S) from mul_smul (2:ℕ) 2 S] at h ⊢
  generalize (2:ℕ) • S = Q at h hsq ⊢
  cases Q with
  | zero => exact (h (smul_zero _)).elim
  | some x y hQ =>
    have hy := ordinate_ne_of_double hQ h
    have hx : IsSquare x := by
      by_cases hz : x=0
      · rw [hz]; exact ⟨0,by simp⟩
      rwa [d0_some,ite_eq_right hz] at hsq
    obtain ⟨n,r,hr⟩ := L.square_double hQ hy hx
    obtain ⟨hq,he⟩ := duplication (by norm_num) L.ha L.hb L.hab hQ hy
    rw [he]
    exact lt_of_lt_of_eq hr.pos hr.depth_eq.symm
end LocalParams
end CyclotomicForms.SquareDescent
