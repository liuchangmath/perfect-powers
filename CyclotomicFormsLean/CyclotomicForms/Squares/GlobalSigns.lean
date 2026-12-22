import CyclotomicForms.Squares.GlobalHalf

namespace CyclotomicForms.SquareDescent
open NumberField SevenSquareHalf SevenSquareKummer WeierstrassCurve.Affine
variable {K : Type*} [Field K] [NumberField K]
local notation "R" => 𝓞 K
local notation "ι" => algebraMap (𝓞 K) K
variable {a b : 𝓞 K}
local notation "A" => ι a
local notation "B" => ι b
local notation "G" => WeierstrassCurve.Affine.Point (E (ι a) (ι b))


theorem extend_real (σ : R →+* ℝ) : ∃ f : K →+* ℝ, ∀ x : R, f (ι x) = σ x := by
  have hi : Function.Injective σ := by
    apply (injective_iff_map_eq_zero σ).mpr
    intro x hx
    by_contra hn
    have h : IsIntegral ℤ x := Algebra.IsIntegral.isIntegral _
    obtain ⟨r,hr,hd⟩ := h.isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hn)
    have hh := map_dvd σ hd
    simp [hx] at hh
    exact hr hh
  exact ⟨IsFractionRing.lift hi, IsFractionRing.lift_algebraMap hi⟩

private theorem real_signs {a b x y : ℝ} (ha : 0 < a) (hy : y ≠ 0)
    (he : y^2=x*(x+a)*(x+b)) : x+a<0 ↔ x<0 ∧ a-b<0 := by
  have hp : 0 < x*(x+a)*(x+b) := he ▸ sq_pos_of_ne_zero hy
  constructor
  · intro h
    have hx : x < 0 := by linarith
    have hb : 0 < x+b := pos_of_mul_pos_right hp (mul_pos_of_neg_of_neg hx h).le
    exact ⟨hx,by linarith⟩
  · rintro ⟨hx,h⟩
    by_contra! hn
    have hb : 0 < x+b := by linarith
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hx.le hn) hb.le)) hp

private theorem mul_neg_iff_of_pos_left {a b : ℝ} (h : 0 < a) : a*b < 0 ↔ b < 0 := by
  simpa using (mul_lt_mul_iff_right₀ h : a*b < a*0 ↔ b < 0)

private theorem mul_neg_iff_of_pos_right {a b : ℝ} (h : 0 < b) : a*b < 0 ↔ a < 0 := by
  rw [mul_comm,mul_neg_iff_of_pos_left h]

variable [DecidableEq K]

theorem Frame.mixed_signs (H : Frame a b) (T : Tests a)
    {w : R} (hw : ∀ σ : R →+* ℝ, 0 < σ w)
    {u v : Rˣ} {z r : K} {S : G}
    (hn : (2:ℕ) • S ≠ 0) (h₀ : d0 S = ι (u:R)*z^2) (h₁ : d1 S = ι (w*(v:R))*r^2)
    (σ : R →+* ℝ) : σ (v:R)<0 ↔ σ (u:R)<0 ∧ σ (a-b)<0 := by
  obtain ⟨f,hf⟩ := extend_real σ
  cases S with
  | zero => exact (hn (smul_zero _)).elim
  | some x y h =>
    have he := H.equation h
    obtain ⟨hx,ha,hx',ha'⟩ := Frame.ordinary h hn he
    rw [hx'] at h₀
    rw [ha'] at h₁
    have hz : z ≠ 0 := fun e ↦ hx (by simp [h₀,e])
    have hr : r ≠ 0 := fun e ↦ ha (by simp [h₁,e])
    have hy : y ≠ 0 := fun e ↦ hn (Frame.y_zero h e)
    have eq := congrArg f he
    simp only [map_pow,map_mul,map_add,hf] at eq
    have hh := real_signs (T.pos σ) ((map_ne_zero_iff f f.injective).mpr hy) eq
    have e₀ := congrArg f h₀
    have e₁ := congrArg f h₁
    rw [map_mul,hf,map_pow] at e₀
    rw [map_add,hf,map_mul,hf,map_mul,map_pow] at e₁
    rw [e₁,e₀,mul_neg_iff_of_pos_right (sq_pos_of_ne_zero
      ((map_ne_zero_iff f f.injective).mpr hr)),mul_neg_iff_of_pos_left (hw σ),
      mul_neg_iff_of_pos_right (sq_pos_of_ne_zero ((map_ne_zero_iff f f.injective).mpr hz))] at hh
    rwa [map_sub]

end CyclotomicForms.SquareDescent
