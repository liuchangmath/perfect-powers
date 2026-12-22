import CyclotomicForms.Squares.GlobalSigns

namespace CyclotomicForms.SquareDescent
open NumberField SevenSquareHalf SevenSquareKummer WeierstrassCurve.Affine
variable {K : Type*} [Field K] [NumberField K]
local notation "R" => 𝓞 K
local notation "ι" => algebraMap (𝓞 K) K
variable {a b : 𝓞 K}
local notation "A" => ι a
local notation "B" => ι b
local notation "G" => WeierstrassCurve.Affine.Point (E (ι a) (ι b))


theorem UC.rep_prime {w : R} {x : K} (hw : Prime w) (h : UC (x * ι w)) :
    ∃ v : Rˣ, ∃ r : K, x = ι (w*(v:R))*r^2 := by
  obtain ⟨v,r,he⟩ := h.rep
  have hn := (map_ne_zero_iff ι (IsFractionRing.injective R K)).mpr hw.ne_zero
  refine ⟨v,r / ι w,?_⟩
  rw [map_mul]
  field_simp
  linear_combination he

variable [DecidableEq K]
/-- What is needed at the inactive place. The two units have a prescribed
pair of dyadic square tests, and their signs satisfy a specified relation. -/
def MixedAt (a b X q w : 𝓞 K) (F : Point (E (ι a) (ι b)) → Prop) : Prop :=
  ∀ {S : Point (E (ι a) (ι b))}, (2:ℕ) • S ≠ 0 →
    ∀ {u v : Rˣ} {z r : K}, d0 S = ι (u:R)*z^2 → d1 S = ι (w*(v:R))*r^2 →
    SquareAt q (u:R) → SquareAt w ((u:R)*X) →
    (∀ σ : R →+* ℝ, σ (v:R)<0 ↔ σ (u:R)<0 ∧ σ (a-b)<0) →
    F ((2:ℕ) • S)

variable {X q w : 𝓞 K}
omit [NumberField K] in
theorem next_rep {J S : G} (P : HalfData a b X J) {u : Rˣ} {z : K}
    (hz : d0 S ≠ 0) (h0 : d0 S = ι (u:R)*z^2) :
    ∃ t : K, d0 (S-J) = ι (↑(u*P.unit.unit):R)*t^2 := by
  have hu := (u.isUnit.map ι).ne_zero
  have hX := (P.unit.map ι).ne_zero
  have hn : z ≠ 0 := fun e ↦ hz (by simp [h0,e])
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp (d0_add S (-J))
  rw [(minus_components J).1,P.d₀,h0] at hr
  refine ⟨r / (ι (u:R) * ι X * z),?_⟩
  rw [Units.val_mul,P.unit.unit_spec,map_mul,sub_eq_add_neg,div_pow,← hr]
  field_simp

variable [IsPrincipalIdealRing (𝓞 K)]
theorem Frame.inactive (H : Frame a b) {S : G} {u : Rˣ} {z : K}
    (hp : Prime q) (he : q*w=2) (hc : IsCoprime q w)
    (hn : (2:ℕ) • S ≠ 0) (h₀ : d0 S = ι (u:R)*z^2) (h₁ : UC (d1 S*ι w)) :
    SquareAt q (u:R) := by
  obtain ⟨v,hv⟩ := h₁
  refine H.squareAt_of_normal hn h₀ hp ⟨w,he.symm⟩ (v := w*(v:R)) ?_ ?_
  · intro hd
    rcases hp.dvd_or_dvd hd with hd | hd
    · exact hp.not_isUnit (hc.isUnit_of_dvd' (dvd_refl q) hd)
    · exact hp.not_isUnit (isUnit_of_dvd_unit hd v.isUnit)
  · rwa [map_mul,← mul_assoc]

theorem Frame.mixed (H : Frame a b) {J S : G} (P : HalfData a b X J) (T : Tests a)
    {F : G → Prop} (M : MixedAt a b X q w F)
    (hq : Prime q) (hw : Prime w) (he : q*w=2) (hc : IsCoprime q w)
    (hp : ∀ σ : R →+* ℝ, 0 < σ w)
    (hn : (2:ℕ) • S ≠ 0) (hm : (2:ℕ) • (S-J) ≠ 0)
    (h₀ : UC (d0 S)) (h₁ : UC (d1 S*ι w)) : F ((2:ℕ) • S) := by
  obtain ⟨u,z,hz⟩ := h₀.rep
  obtain ⟨v,r,hr⟩ := h₁.rep_prime hw
  have hg := H.inactive hq he hc hn hz h₁
  obtain ⟨t,ht⟩ := next_rep P (H.d0_ne _) hz
  have hk := H.inactive hw ((mul_comm w q).trans he) hc.symm hm ht (H.subtract P h₀ he h₁).2
  rw [Units.val_mul,P.unit.unit_spec] at hk
  exact M hn hz hr hg hk (H.mixed_signs T hp hn hz hr)

end CyclotomicForms.SquareDescent
