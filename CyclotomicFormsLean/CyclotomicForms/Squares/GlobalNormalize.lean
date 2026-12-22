import CyclotomicForms.Squares.GlobalFour
namespace CyclotomicForms.SquareDescent
open NumberField SevenSquareHalf SevenSquareKummer WeierstrassCurve.Affine
variable {K : Type*} [Field K] [NumberField K]
local notation "R" => 𝓞 K
local notation "ι" => algebraMap (𝓞 K) K
variable {a b : 𝓞 K}
local notation "A" => ι a
local notation "B" => ι b
local notation "G" => WeierstrassCurve.Affine.Point (E (ι a) (ι b))

theorem UC.transfer {x y z : K} (h : UC (x*y)) (g : IsSquare (x*y*z)) (hn : x*y ≠ 0) :
    UC z := (UC.sq g).cancel h hn

theorem UC.move {x y z w : K} (h : UC (x*w)) (hy : UC y)
    (g : IsSquare (x*y*z)) (hn : x*y ≠ 0) : UC (z*w) := by
  have h₁ := h.mul hy
  rw [mul_right_comm] at h₁
  exact h₁.change g hn

theorem UC.remove {x y z : K} (h : UC (x*y)) (hy : UC (y*z)) (hn : y ≠ 0) :
    UC (x*z) := by
  have hh := h.mul hy
  rw [show x*y*(y*z)=x*z*y^2 by ring] at hh
  exact hh.unsq hn

namespace Frame
variable (H : Frame a b) [DecidableEq K]
include H

theorem t0 : ∃ T : G, (2:ℕ) • T = 0 ∧ d0 T=A*B ∧ d1 T=A := by
  have h : (E A B).Nonsingular 0 0 :=
    (SevenSquareHalf.nonsingular_iff (by norm_num) H.ha H.hb H.hab).mpr (by ring)
  refine ⟨Point.some 0 0 h,?_,by rw [d0_some,ite_eq_left rfl],?_⟩
  · have hn : -Point.some 0 0 h = Point.some 0 0 h := by
      rw [Point.neg_some,Point.some.injEq]
      simp [negY,E]
    rw [two_nsmul,← eq_neg_iff_add_eq_zero,hn]
  rw [d1_some,ite_eq_right (Ne.symm (neg_ne_zero.mpr H.ha)),zero_add]

theorem t1 : ∃ T : G, (2:ℕ) • T = 0 ∧ d0 T= -A ∧ d1 T=A*(A-B) := by
  have h : (E A B).Nonsingular (-A) 0 :=
    (SevenSquareHalf.nonsingular_iff (by norm_num) H.ha H.hb H.hab).mpr (by ring)
  refine ⟨Point.some (-A) 0 h,?_,?_,by rw [d1_some,ite_eq_left rfl]⟩
  · have hn : -Point.some (-A) 0 h = Point.some (-A) 0 h := by
      rw [Point.neg_some,Point.some.injEq]
      simp [negY,E]
    rw [two_nsmul,← eq_neg_iff_add_eq_zero,hn]
  rw [d0_some,ite_eq_right (neg_ne_zero.mpr H.ha)]

theorem translate {S T : G} (ht : (2:ℕ) • T = (2:ℕ) • S)
    (h : TorsionClass T) : TorsionClass S := by
  obtain ⟨Y,hY⟩ := four_of_class (by norm_num) H.ha H.hb H.hab h
  let U := (2:ℕ) • Y - S
  have hu : (2:ℕ) • U = 0 := by
    unfold U
    rw [smul_sub,← mul_smul,← ht,hY,show (2:ℕ)*2=4 from rfl,sub_self]
  have hd : S+U = (2:ℕ) • Y := by unfold U; rw [add_comm,sub_add_cancel]
  obtain ⟨h₁,h₂⟩ := (two_components_iff_double (by norm_num) H.ha H.hb H.hab (S+U)).mpr
    ⟨Y,hd.symm⟩
  refine ⟨U,hu,?_,?_⟩
  · have hh := (d0_add S U).div h₁
    rwa [mul_div_cancel_right₀ _ (H.d0_ne _)] at hh
  · have hh := (d1_add S U).div h₂
    rwa [mul_div_cancel_right₀ _ (H.d1_ne _)] at hh

omit H [NumberField K] in
theorem torsion {S : G} (hs : (2:ℕ) • S=0) : TorsionClass S :=
  ⟨S,hs,⟨_,rfl⟩,⟨_,rfl⟩⟩

theorem normalize1 {S : G} {r : K} (hx : UC (d0 S))
    (hy : Line A (d1 S*r)) : ∃ T : G, (2:ℕ) • T=(2:ℕ) • S ∧ UC (d0 T) ∧ UC (d1 T*r) := by
  rcases hy with hy|hy
  · exact ⟨S,rfl,hx,hy⟩
  obtain ⟨T,ht,ht0,ht1⟩ := H.t0
  refine ⟨S+T,by rw [smul_add,ht,add_zero],?_,?_⟩
  · exact (hx.mul (by rw [ht0]; exact .sq H.prod)).transfer (d0_add S T)
      (mul_ne_zero (H.d0_ne _) (H.d0_ne _))
  have hh : UC (d1 S*d1 T*r) := by rw [ht1,mul_right_comm]; exact hy
  exact hh.change (d1_add S T) (mul_ne_zero (H.d1_ne _) (H.d1_ne _))

variable [IsPrincipalIdealRing (𝓞 K)]

theorem normalize (S : G) : ∃ (T : G) (r : R), r ∣ 2 ∧ (2:ℕ) • T=(2:ℕ) • S ∧
    UC (d0 T) ∧ UC (d1 T*ι r) := by
  obtain ⟨U,hU,hx⟩ : ∃ U : G, (2:ℕ) • U=(2:ℕ) • S ∧ UC (d0 U) := by
    rcases H.support0 S with h|h
    · exact ⟨S,rfl,h⟩
    obtain ⟨T,ht,ht0,_⟩ := H.t1
    refine ⟨S+T,by rw [smul_add,ht,add_zero],?_⟩
    have hn : UC (-1 : K) := by
      simpa only [map_neg,map_one] using (UC.unit (K:=K) (isUnit_one.neg : IsUnit (-1:R)))
    have hh : UC (d0 S*d0 T) := by rw [ht0,mul_neg,← mul_neg_one]; exact h.mul hn
    exact hh.transfer (d0_add S T) (mul_ne_zero (H.d0_ne _) (H.d0_ne _))
  obtain ⟨r,hr,hy⟩ := H.support1 U
  obtain ⟨T,ht,h0,h1⟩ := H.normalize1 hx hy
  exact ⟨T,r,hr,ht.trans hU,h0,h1⟩

end Frame
end CyclotomicForms.SquareDescent
