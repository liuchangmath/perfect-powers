import CyclotomicForms.Squares.GlobalNormalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CyclotomicForms.SquareDescent
open NumberField SevenSquareHalf SevenSquareKummer WeierstrassCurve.Affine
variable {K : Type*} [Field K] [NumberField K]
local notation "R" => 𝓞 K
local notation "ι" => algebraMap (𝓞 K) K
variable {a b : 𝓞 K}
local notation "A" => ι a
local notation "B" => ι b
local notation "G" => WeierstrassCurve.Affine.Point (E (ι a) (ι b))

/-- The global arithmetic tests on the unit group. -/
structure Tests (a : 𝓞 K) : Prop where
  pos : ∀ σ : 𝓞 K →+* ℝ, 0 < σ a
  sign : ∀ u : (𝓞 K)ˣ, (∀ σ : 𝓞 K →+* ℝ, 0 < σ (u:𝓞 K)) → IsSquare u
  four : ∀ u : (𝓞 K)ˣ, SquareAt 2 (u:𝓞 K) → IsSquare u

def Dyadic (K : Type*) [Field K] : Prop :=
  Prime (2:𝓞 K) ∨ ∃ q w : 𝓞 K, Prime q ∧ Prime w ∧ IsCoprime q w ∧ q*w=2

namespace Frame
variable (H : Frame a b) [DecidableEq K]

omit [NumberField K] in
theorem y_zero {x y : K} (h : (E A B).Nonsingular x y) (hy : y=0) :
    (2:ℕ) • Point.some x y h = 0 := by
  rw [two_nsmul,← eq_neg_iff_add_eq_zero,Point.neg_some,Point.some.injEq]
  simp [negY,E,hy]

omit [NumberField K] in
theorem ordinary {x y : K} (h : (E A B).Nonsingular x y)
    (hn : (2:ℕ) • Point.some x y h ≠ 0)
    (he : y^2=x*(x+A)*(x+B)) :
    x ≠ 0 ∧ x+A ≠ 0 ∧ d0 (Point.some x y h)=x ∧ d1 (Point.some x y h)=x+A := by
  have hy : y ≠ 0 := fun hz ↦ hn (y_zero h hz)
  have h₀ : x*(x+A) ≠ 0 := left_ne_zero_of_mul (he ▸ pow_ne_zero 2 hy)
  obtain ⟨hx,ha⟩ := mul_ne_zero_iff.mp h₀
  exact ⟨hx,ha,by rw [d0_some,ite_eq_right hx],
    by rw [d1_some,ite_eq_right (fun e ↦ ha (by rw [e,neg_add_cancel]))]⟩

variable [IsPrincipalIdealRing (𝓞 K)]
include H

theorem squareAt_of_normal {S : G} {q v : R} (hn : (2:ℕ) • S ≠ 0)
    {u : Rˣ} {z : K} (he : d0 S = ι (u:R)*z^2)
    (hp : Prime q) (h2 : q ∣ 2) (hv : ¬q ∣ v) (hc : IsSquare (d1 S*ι v)) :
    SquareAt q (u:R) := by
  cases S with
  | zero => exact (hn (smul_zero _)).elim
  | some x y h =>
    obtain ⟨hx,_,h0,h1⟩ := ordinary h hn (H.equation h)
    rw [h0] at he
    rw [h1] at hc
    exact H.mod_four hx ⟨y,by rw [← sq,H.equation h]⟩ he hp h2 hv hc

theorem first_square (D : Dyadic K) (T : Tests a) {S : G} (hn : (2:ℕ) • S ≠ 0)
    (h0 : UC (d0 S)) (h1 : UC (d1 S)) : IsSquare (d0 S) := by
  obtain ⟨u,z,he⟩ := h0.rep
  obtain ⟨v,hv⟩ := h1
  have hs (q : R) (hp : Prime q) (h2 : q ∣ 2) : SquareAt q (u:R) :=
    H.squareAt_of_normal hn he hp h2 (fun h ↦ hp.not_isUnit (isUnit_of_dvd_unit h v.isUnit)) hv
  have hf : SquareAt 2 (u:R) := by
    rcases D with h|⟨q,w,hq,hw,hc,heq⟩
    · exact hs _ h (dvd_refl _)
    · rw [← heq]
      exact SquareAt.mul hc (hs _ hq ⟨_,heq.symm⟩) (hs _ hw ⟨q,by rw [mul_comm,heq]⟩)
  obtain ⟨r,hr⟩ := T.four _ hf
  rw [he,hr,Units.val_mul,map_mul]
  exact IsSquare.mul ⟨_,rfl⟩ (IsSquare.sq z)

omit H in
theorem second_square (T : Tests a) {x : K} (hx : IsSquare x) (h : UC (x+A)) :
    IsSquare (x+A) := by
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp hx
  obtain ⟨m,n,hn,hm,he⟩ := fraction w
  obtain ⟨u,hu⟩ := h
  have hs : IsSquare ((m^2+a*n^2)*(u:R)) := by
    apply integral_square
    change IsSquare (ι ((m^2+a*n^2)*(u:R)))
    change w*ι n = ι m at he
    convert hu.mul (IsSquare.sq (ι n)) using 1
    rw [map_mul,map_add,map_pow,map_mul,map_pow,← he,hw]
    ring
  have hpos (σ : R →+* ℝ) : 0 < σ (u:R) := by
    have hneq := (u.isUnit.map σ).ne_zero
    have hc := hm.map σ
    have ha := T.pos σ
    have hmn : 0 < (σ m)^2 + σ a*(σ n)^2 := by
      by_cases h₀ : σ n = 0
      · have h₁ : σ m ≠ 0 := by
          intro h
          obtain ⟨c,d,hh⟩ := hc
          simp [h,h₀] at hh
        positivity
      positivity
    obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp (hs.map σ)
    rw [map_mul,map_add,map_pow,map_mul,map_pow] at hr
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right (hr.symm ▸ sq_nonneg r) hmn) hneq.symm
  obtain ⟨r,hr⟩ := T.sign _ hpos
  have hs' : IsSquare (ι (u:R)) := by rw [hr,Units.val_mul,map_mul]; exact ⟨_,rfl⟩
  have hh := hu.div hs'
  rwa [mul_div_cancel_right₀ _ (u.isUnit.map ι).ne_zero] at hh

theorem zero_class (D : Dyadic K) (T : Tests a) {S : G}
    (h0 : UC (d0 S)) (h1 : UC (d1 S)) : TorsionClass S := by
  by_cases hn : (2:ℕ) • S=0
  · exact torsion hn
  have hh := H.first_square D T hn h0 h1
  refine ⟨0,smul_zero _,by simpa using hh,?_⟩
  rw [d1_zero,mul_one]
  cases S with
  | zero => exact (hn (smul_zero _)).elim
  | some x y h =>
    obtain ⟨_,_,hx,hy⟩ := ordinary h hn (H.equation h)
    rw [hx] at hh
    rw [hy] at h1 ⊢
    exact second_square T hh h1

end Frame
end CyclotomicForms.SquareDescent
