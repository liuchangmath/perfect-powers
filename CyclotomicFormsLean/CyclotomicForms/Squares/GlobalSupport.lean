import CyclotomicForms.Squares.GlobalClass
import CyclotomicForms.Squares.UnifiedKummer
import Mathlib.Tactic.NormNum

namespace CyclotomicForms.SquareDescent
open NumberField SevenSquareHalf SevenSquareKummer WeierstrassCurve.Affine
variable {K : Type*} [Field K] [NumberField K]
local notation "R" => 𝓞 K
local notation "ι" => algebraMap (𝓞 K) K
variable {a b : 𝓞 K}
local notation "A" => ι a
local notation "B" => ι b
local notation "G" => WeierstrassCurve.Affine.Point (E (ι a) (ι b))

omit [NumberField K] in
theorem UC.assoc {u v : R} (h : Associated u v) : UC (ι u*ι v) := by
  obtain ⟨w,rfl⟩ := h
  rw [map_mul,← mul_assoc]
  exact (UC.sq ⟨_,rfl⟩).mul (.unit w.isUnit)

theorem Line.unit_or_prime {p d : R} {x : K} (ha : x ≠ 0) (hp : Prime p)
    (hd : d ∣ p) (h : UC (ι p*x)) : Line x (ι d) :=
  Line.divisor hp hd (.inr h) ha

structure Frame (a b : 𝓞 K) : Prop where
  prime : Prime a
  assoc : Associated a b
  diff : ∃ c : R, Associated a c ∧ a-b=4*c
  prod : IsSquare (ι a*ι b)
  plus : (4:R) ∣ a+1

namespace Frame
variable (H : Frame a b)
include H

theorem ha : A ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective R K)).mpr H.prime.ne_zero
omit [NumberField K] in
theorem prime_b : Prime b := H.assoc.prime_iff.mp H.prime
theorem hb : B ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective R K)).mpr H.prime_b.ne_zero

theorem hab : A ≠ B := by
  obtain ⟨c,hc,he⟩ := H.diff
  have hn := (hc.prime_iff.mp H.prime).ne_zero
  intro eq
  have h := sub_eq_zero.mpr (IsFractionRing.injective R K eq)
  rw [he] at h
  exact mul_ne_zero (by norm_num : (4:R) ≠ 0) hn h

theorem hd : A-B ≠ 0 := sub_ne_zero.mpr H.hab

omit [NumberField K] in
theorem class_diff : UC (A*(A-B)) := by
  obtain ⟨c,hc,he⟩ := H.diff
  rw [← map_sub,he,map_mul,map_ofNat,← mul_assoc,mul_right_comm]
  exact (UC.assoc hc).mul (.sq ⟨2,by norm_num⟩)

theorem equation {x y : K} (h : (E A B).Nonsingular x y) : y^2=x*(x+A)*(x+B) :=
  (SevenSquareHalf.nonsingular_iff (by norm_num) H.ha H.hb H.hab).mp h

variable [DecidableEq K]

theorem d0_ne (S : G) : d0 S ≠ 0 := by
  apply delta_ne_zero
  simpa [SevenSquareKummer.deriv] using mul_ne_zero H.ha H.hb

theorem d1_ne (S : G) : d1 S ≠ 0 := by
  apply delta_ne_zero
  rw [show SevenSquareKummer.deriv A B (-A)=A*(A-B) by unfold SevenSquareKummer.deriv; ring]
  exact mul_ne_zero H.ha H.hd

variable [IsPrincipalIdealRing (𝓞 K)]

theorem support0 (S : G) : Line A (d0 S) := by
  cases S with
  | zero => exact .inl (.sq ⟨1,by simp [d0, delta]⟩)
  | some x y h =>
    rw [d0_some]
    split
    · exact .inl (.sq H.prod)
    next hx =>
      obtain ⟨d,hd,u,w,hw⟩ := divisor_class a b hx ⟨y,by rw [← sq]; exact (H.equation h).symm⟩
      rw [hw]
      exact (Line.pair H.prime H.prime_b (.sq H.prod) d hd).absorb u w H.ha

theorem support1 (S : G) : ∃ r : R, r ∣ 2 ∧ Line A (d1 S * ι r) := by
  cases S with
  | zero => exact ⟨1,one_dvd _,.inl (.sq ⟨1,by simp [d1, delta]⟩)⟩
  | some x y h =>
    rw [d1_some]
    split
    · exact ⟨1,one_dvd _,by rw [map_one,mul_one]; exact .inl H.class_diff⟩
    next hn =>
      have hx : x+A ≠ 0 := fun e ↦ hn (eq_neg_of_add_eq_zero_left e)
      have he : IsSquare ((x+A)*(x+A+ι (-a))*(x+A+ι (b-a))) := by
        refine ⟨y,?_⟩
        rw [map_neg,map_sub,← sq,H.equation h]
        ring
      obtain ⟨d,hd,u,w,hw⟩ := divisor_class (-a) (b-a) hx he
      obtain ⟨c,hc,heq⟩ := H.diff
      rw [show -a*(b-a) = a*c*4 by linear_combination a*heq] at hd
      obtain ⟨r,hr,hl⟩ := dyadic_divisor H.prime (hc.prime_iff.mp H.prime) (.assoc hc) hd
      refine ⟨r,hr,?_⟩
      change x+A=ι d * ι (u:R) * w^2 at hw
      rw [hw,mul_right_comm,mul_right_comm (ι d)]
      exact (hl.mul (.inl (.unit u.isUnit)) H.ha).mul (.inl (.sq (IsSquare.sq _))) H.ha

end Frame
end CyclotomicForms.SquareDescent
