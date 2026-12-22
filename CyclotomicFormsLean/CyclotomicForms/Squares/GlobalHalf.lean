import CyclotomicForms.Squares.GlobalZero
namespace CyclotomicForms.SquareDescent
open NumberField SevenSquareHalf SevenSquareKummer WeierstrassCurve.Affine
variable {K : Type*} [Field K] [NumberField K]
local notation "R" => 𝓞 K
local notation "ι" => algebraMap (𝓞 K) K
variable {a b : 𝓞 K}
local notation "A" => ι a
local notation "B" => ι b
local notation "G" => WeierstrassCurve.Affine.Point (E (ι a) (ι b))


/-- Fix the signs of both square roots so the chosen half has unit abscissa. -/
structure Roots (a b α β : 𝓞 K) : Prop where
  left : 4 * α^2 = 1 + a
  right : 4 * β^2 = 1 + b
  unit_l : IsUnit (1+2*α)
  unit_r : IsUnit (1+2*β)
  sum : IsUnit (α+β)

variable {α β : 𝓞 K} [DecidableEq K]

structure HalfData (a b u : 𝓞 K) (J : Point (E (ι a) (ι b))) : Prop where
  half : ∃ y : K, ∃ h : (E (ι a) (ι b)).Nonsingular 1 y, (2:ℕ) • J = Point.some 1 y h
  d₀ : d0 J = ι u
  unit : IsUnit u
  d₁ : UC (d1 J * 2)

theorem Frame.half (H : Frame a b) (D : Roots a b α β) :
    ∃ J : G, HalfData a b ((1+2*α)*(1+2*β)) J := by
  let m := 2*ι α
  let n := 2*ι β
  have hm : m^2 = 1+A := by
    have h := congrArg ι D.left
    simp only [map_mul,map_pow,map_add,map_one,map_ofNat] at h
    unfold m
    linear_combination h
  have hn : n^2 = 1+B := by
    have h := congrArg ι D.right
    simp only [map_mul,map_pow,map_add,map_one,map_ofNat] at h
    unfold n
    linear_combination h
  have hp : (E A B).Nonsingular 1 (-(m*n)) := by
    rw [SevenSquareHalf.nonsingular_iff (by norm_num) H.ha H.hb H.hab,
      neg_sq,mul_pow,hm,hn,one_mul]
  obtain ⟨_,_,hJ,hd⟩ := signed_half (by norm_num) H.ha H.hb H.hab hp
    (show (1:K)^2 = 1 by ring) hm hn (by ring)
  let x := halfX 1 1 m n
  have hx : x = ι ((1+2*α)*(1+2*β)) := by
    simp only [map_mul,map_add,map_one,map_ofNat,x,halfX,m,n,d]; ring
  have hv := D.unit_l.mul D.sum
  have hx' : x+A = ι ((1+2*α)*(α+β))*2 := by
    have h : ι ((1+2*α)*(α+β))*2 = (1+m)*(m+n) := by
      simp only [map_mul,map_add,map_one,map_ofNat,m,n]; ring
    rw [h]
    unfold x halfX d
    linear_combination -hm
  have hu := D.unit_l.mul D.unit_r
  have h0 : x ≠ 0 := hx.symm ▸ (hu.map ι).ne_zero
  have h1 : x ≠ -A :=
    fun h ↦ mul_ne_zero (hv.map ι).ne_zero (by norm_num : (2:K) ≠ 0)
      (by rw [← hx',h,neg_add_cancel])
  refine ⟨Point.some x (halfY 1 m n) hJ,⟨_,hp,hd⟩,?_,hu,?_⟩
  · rw [d0_some,ite_eq_right h0,hx]
  · rw [d1_some,ite_eq_right h1,hx',mul_assoc]
    exact (UC.unit hv).mul (.sq ⟨_,rfl⟩)

omit [NumberField K] in
theorem minus_components (S : G) : d0 (-S) = d0 S ∧ d1 (-S) = d1 S := by
  cases S with
  | zero => exact ⟨rfl,rfl⟩
  | some x y h => rw [Point.neg_some]; exact ⟨rfl,rfl⟩

variable {u : 𝓞 K}
theorem Frame.subtract (H : Frame a b) {J : G} (P : HalfData a b u J)
    {S : G} (h₀ : UC (d0 S)) {q w : R} (he : q*w=2) (h₁ : UC (d1 S*ι w)) :
    UC (d0 (S-J)) ∧ UC (d1 (S-J)*ι q) := by
  rw [sub_eq_add_neg]
  obtain ⟨e0,e1⟩ := minus_components J
  constructor
  · have hh : UC (d0 (-J)) := by rw [e0,P.d₀]; exact .unit P.unit
    exact (h₀.mul hh).transfer (d0_add S (-J)) (mul_ne_zero (H.d0_ne _) (H.d0_ne _))
  · have h₂ : UC (d1 (-J)*ι q*ι w) := by
      rw [e1,mul_assoc,← map_mul,he,map_ofNat]
      exact P.d₁
    have hw := ne_zero_of_dvd_ne_zero (by norm_num : (2:R) ≠ 0)
      (show w ∣ 2 from ⟨q,by rw [mul_comm,he]⟩)
    have h₃ : UC (d1 S*d1 (-J)*ι q) := by
      rw [mul_assoc]
      rw [mul_comm _ (ι w)] at h₂
      exact h₁.remove h₂ ((map_ne_zero_iff ι (IsFractionRing.injective R K)).mpr hw)
    exact h₃.change (d1_add S (-J)) (mul_ne_zero (H.d1_ne _) (H.d1_ne _))

variable [IsPrincipalIdealRing (𝓞 K)]

/-- At a single prime above 2 there are exactly two cases to consider. -/
theorem Frame.inert_cover (H : Frame a b) {J : G} (P : HalfData a b u J) (T : Tests a)
    (h2 : Prime (2:R)) (S : G) : TorsionClass S ∨ TorsionClass (S-J) := by
  obtain ⟨V,r,hr,hV,h0,h1⟩ := H.normalize S
  rcases h2.irreducible.dvd_iff.mp hr with h | ⟨e,he⟩
  · rw [mul_comm] at h1
    have hu := h1.cancel (.unit h) (h.map ι).ne_zero
    exact .inl (H.translate hV (H.zero_class (.inl h2) T h0 hu))
  · have h2' : UC (d1 V*ι 2) := by
      rw [← he,map_mul,← mul_assoc,mul_comm] at h1
      exact h1.cancel (.unit e.isUnit) (e.isUnit.map ι).ne_zero
    obtain ⟨hx,hy⟩ := H.subtract P h0 (one_mul _) h2'
    rw [map_one,mul_one] at hy
    exact .inr (H.translate (by rw [smul_sub,smul_sub,hV])
      (H.zero_class (.inl h2) T hx hy))

end CyclotomicForms.SquareDescent
