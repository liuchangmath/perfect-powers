import CyclotomicForms.Squares.GlobalMixed
import CyclotomicForms.Squares.GlobalCoefficients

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
theorem UC.replace {x : K} {r t : R} (h : UC (x * ι r)) (ha : Associated r t) :
    UC (x * ι t) := by
  obtain ⟨u,rfl⟩ := ha
  rw [map_mul,← mul_assoc]
  exact h.mul (.unit u.isUnit)

variable [IsPrincipalIdealRing (𝓞 K)]
omit [NumberField K] in
theorem four_divisors {q w r : R} (hq : Prime q) (hw : Prime w) (he : q*w=2)
    (hr : r ∣ 2) : IsUnit r ∨ Associated r 2 ∨ Associated r w ∨ Associated r q := by
  rw [← he] at hr ⊢
  obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hr
  rcases hq.irreducible.dvd_iff.mp hx with hx|hx <;>
    rcases hw.irreducible.dvd_iff.mp hy with hy|hy
  · exact .inl (hx.mul hy)
  · exact .inr (.inr (.inl (by simpa using (associated_one_iff_isUnit.mpr hx).mul_mul hy.symm)))
  · exact .inr (.inr (.inr (by simpa using hx.symm.mul_mul (associated_one_iff_isUnit.mpr hy))))
  · exact .inr (.inl (hx.symm.mul_mul hy.symm))

variable [DecidableEq K]
theorem Frame.split_cover (H : Frame a b) {X q w : R} {J : G} (P : HalfData a b X J)
    (T : Tests a) (hq : Prime q) (hw : Prime w) (he : q*w=2) (hc : IsCoprime q w)
    (hq' : ∀ σ : R →+* ℝ, 0 < σ q) (hw' : ∀ σ : R →+* ℝ, 0 < σ w)
    {F₁ F₂ : G → Prop} (M₁ : MixedAt a b X q w F₁) (M₂ : MixedAt a b X w q F₂)
    (S : G) : TorsionClass S ∨ TorsionClass (S-J) ∨ F₁ ((2:ℕ) • S) ∨ F₂ ((2:ℕ) • S) := by
  obtain ⟨V,r,hr,hV,h₀,h₁⟩ := H.normalize S
  have hJ : (2:ℕ) • (V-J) = (2:ℕ) • (S-J) := by rw [smul_sub,smul_sub,hV]
  by_cases hn : (2:ℕ) • V=0
  · exact .inl (H.translate hV (Frame.torsion hn))
  by_cases hm : (2:ℕ) • (V-J)=0
  · exact .inr (.inl (H.translate hJ (Frame.torsion hm)))
  have D : Dyadic K := .inr ⟨q,w,hq,hw,hc,he⟩
  rcases four_divisors hq hw he hr with h | h | h | h
  · rw [mul_comm] at h₁
    exact .inl (H.translate hV (H.zero_class D T h₀ (h₁.cancel (.unit h) (h.map ι).ne_zero)))
  · obtain ⟨hx,hy⟩ := H.subtract P h₀ (one_mul _) (h₁.replace h)
    rw [map_one,mul_one] at hy
    exact .inr (.inl (H.translate hJ (H.zero_class D T hx hy)))
  · exact .inr (.inr (.inl (hV ▸ H.mixed P T (F := F₁) M₁ hq hw he hc hw' hn hm h₀ (h₁.replace h))))
  · exact .inr (.inr (.inr (hV ▸ H.mixed P T (F := F₂) M₂ hw hq ((mul_comm _ _).trans he) hc.symm
      hq' hn hm h₀ (h₁.replace h))))

structure Site {L : Type*} [Field L] [CharZero L] [DecidableEq L] (a b : L) where
  k : Type
  field : Field k
  v : @Place L k _ field
  par : letI := field; LocalParams a b v

theorem Frame.split_arithmetic (H : Frame a b) {q w α β : R} (D : Roots a b α β)
    (T : Tests a) (hq : Prime q) (hw : Prime w) (he : q*w=2) (hc : IsCoprime q w)
    (hq' : ∀ σ : R →+* ℝ, 0 < σ q) (hw' : ∀ σ : R →+* ℝ, 0 < σ w)
    {k₁ k₂ : Type} [Field k₁] [Field k₂] {v₁ : Place K k₁} {v₂ : Place K k₂}
    (L₁ : LocalParams A B v₁) (L₂ : LocalParams A B v₂)
    (M₁ : MixedAt a b ((1+2*α)*(1+2*β)) q w (fun Z => v₁.depth Z=1 ∧ L₁.safe Z))
    (M₂ : MixedAt a b ((1+2*α)*(1+2*β)) w q (fun Z => v₂.depth Z=1 ∧ L₂.safe Z)) :
    Nonempty (Arithmetic Bool A B) := by
  obtain ⟨J,hJ⟩ := H.half D
  obtain ⟨y,hP,hP'⟩ := hJ.half
  let d : Bool → Site A B := fun i => if i then ⟨k₁,_,v₁,L₁⟩ else ⟨k₂,_,v₂,L₂⟩
  let : ∀ i, Field (d i).k := fun i => (d i).field
  refine ⟨Arithmetic.ofPlaces (k := fun i => (d i).k) (v := fun i => (d i).v)
    (fun i => (d i).par) true hP J hP' ?_⟩
  intro S
  rcases H.split_cover hJ T hq hw he hc hq' hw' (F₁ := fun Z => v₁.depth Z=1 ∧ L₁.safe Z)
      (F₂ := fun Z => v₂.depth Z=1 ∧ L₂.safe Z) M₁ M₂ S with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨true,h⟩)
  · exact .inr (.inr ⟨false,h⟩)

end CyclotomicForms.SquareDescent
