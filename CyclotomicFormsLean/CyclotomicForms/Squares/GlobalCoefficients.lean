import CyclotomicForms.Squares.GlobalHalf
import CyclotomicForms.Squares.UnifiedAssembly
import CyclotomicForms.Squares.LocalAssembly

namespace CyclotomicForms.SquareDescent
open NumberField SevenSquareHalf SevenSquareKummer WeierstrassCurve.Affine
variable {K : Type*} [Field K] [NumberField K]
local notation "R" => 𝓞 K
local notation "ι" => algebraMap (𝓞 K) K
variable {a b : 𝓞 K}
local notation "A" => ι a
local notation "B" => ι b
local notation "G" => WeierstrassCurve.Affine.Point (E (ι a) (ι b))


open UnifiedInput

/-- Data verified in the integral power basis before passing to the curve. -/
structure Coeffs (t s α β : R) : Prop where
  left : α^2 * (2+t) = 1
  right : β^2 * (2+s) = 1
  pos : ∀ σ : R →+* ℝ, σ t < 2
  unit_l : IsUnit (1+2*α)
  unit_r : IsUnit (1+2*β)
  sum : IsUnit (α+β)
  conj : ∃ j : R, IsUnit j ∧ 2-s=(2-t)*j^2
  sep : Associated (2-t) (s-t)

variable {t s α β : 𝓞 K}

namespace Coeffs

omit [NumberField K] in
theorem from_root {x u : R} (h : u^2*(2+x)=1) :
    4*u^2-1 = (2-x)*u^2 ∧ (4*u^2-1)*(2+x)=2-x ∧ IsSquare (2+ι x) := by
  refine ⟨by linear_combination h,by linear_combination 4*h,?_⟩
  refine ⟨ι (u*(2+x)),?_⟩
  rw [← map_mul,← map_ofNat ι 2,← map_add]
  exact congrArg ι (by linear_combination -(2+x)*h)

variable (C : Coeffs t s α β)
include C

omit [NumberField K] in
theorem roots : Roots (4*α^2-1) (4*β^2-1) α β :=
  ⟨by ring,by ring,C.unit_l,C.unit_r,C.sum⟩

omit [NumberField K] in
theorem positive (σ : R →+* ℝ) : 0 < σ (4*α^2-1) := by
  have hp := sub_pos.mpr (C.pos σ)
  have hu := (IsUnit.of_mul_eq_one _ C.left).map σ
  rw [(from_root C.left).1,map_mul,map_sub,map_ofNat,map_pow]
  exact mul_pos hp (lt_of_le_of_ne (sq_nonneg _) (by rw [map_pow] at hu; exact hu.ne_zero.symm))

omit [NumberField K] in
theorem frame (h : Prime (2-t)) : Frame (4*α^2-1) (4*β^2-1) := by
  obtain ⟨j,hj,hj'⟩ := C.conj
  have hx := IsUnit.of_mul_eq_one _ C.left
  have hy := IsUnit.of_mul_eq_one _ C.right
  have ha : Associated (2-t) (4*α^2-1) := by
    rw [(from_root C.left).1]
    exact associated_mul_unit_right _ _ hx
  have hb : Associated (2-t) (4*β^2-1) := by
    rw [(from_root C.right).1,hj',mul_assoc]
    exact associated_mul_unit_right _ _ ((hj.pow 2).mul hy)
  refine ⟨ha.prime_iff.mp h,ha.symm.trans hb,⟨α^2-β^2,?_,by ring⟩,?_,⟨α^2,by ring⟩⟩
  · have he : α^2-β^2=(s-t)*(α^2*β^2) := by
      linear_combination β^2*C.left - α^2*C.right
    rw [he]
    exact (ha.symm.trans C.sep).trans (associated_mul_unit_right _ _ (hx.mul hy))
  · rw [← map_mul]
    apply IsSquare.map
    rw [(from_root C.left).1,(from_root C.right).1,hj']
    exact ⟨(2-t)*α*j*β,by ring⟩

variable {p ε : ℕ}
omit [NumberField K] in
theorem extract (H : Frame (4*α^2-1) (4*β^2-1))
    (hf : ∀ {m n z : ℤ}, IsSolution p m n z ε 2 → m ≠ n →
      Sq (Q (ι t) m n / (2-ι t)^ε) ∧ Sq (Q (ι s) m n / (2-ι s)^ε)) :
    Extract p ε (ι (4*α^2-1)) (ι (4*β^2-1)) (ι t) (ι s) := by
  refine ⟨?_,?_,(from_root C.left).2.2,(from_root C.right).2.2,H.prod,hf⟩
  · rw [← map_ofNat ι 2,← map_add,← map_mul,← map_sub,(from_root C.left).2.1]
  · rw [← map_ofNat ι 2,← map_add,← map_mul,← map_sub,(from_root C.right).2.1]

end Coeffs

theorem Frame.inert_arithmetic [DecidableEq K] [IsPrincipalIdealRing (𝓞 K)]
    (H : Frame a b) (D : Roots a b α β) (T : Tests a) (h2 : Prime (2:R))
    {k : Type*} [Field k] {v : Place K k} (L : LocalParams A B v) :
    Nonempty (Arithmetic Unit A B) := by
  obtain ⟨J,hJ⟩ := H.half D
  obtain ⟨y,hP,he⟩ := hJ.half
  refine ⟨Arithmetic.ofPlaces (k := fun _ : Unit => k) (v := fun _ => v)
    (fun _ => L) () hP J he ?_⟩
  intro S
  exact (H.inert_cover hJ T h2 S).imp_right Or.inl

end CyclotomicForms.SquareDescent
