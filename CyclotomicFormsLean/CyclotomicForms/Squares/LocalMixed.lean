import CyclotomicForms.Squares.LocalMixedRatio
import CyclotomicForms.Squares.LocalMixedTranslate
import CyclotomicForms.Squares.LocalAssembly
import CyclotomicForms.Squares.GlobalZero

/-! The two nonconstant indicator vectors at p = 17 give a safe
depth-one double at the inactive place. -/
namespace CyclotomicForms.SquareDescent.LocalParams
open NumberField SevenSquareHalf SevenSquareKummer WeierstrassCurve.Affine
variable {K k : Type*} [Field K] [Field k] {p : Place K k}

section
variable [CharZero K] {a b x y z r c d D : K} {e κ t i : k} (L : LocalParams a b p)
  (ht : (t^4+t+1=0 ∧ e=t^3+t^2+t+1 ∧ κ=t^3+t^2) ∨
    (t^4+t^3+t^2+t+1=0 ∧ e=t+1 ∧ κ=t^3+1))
  (hA : L.A = 1/t) (hB : L.B = 1/(t^3+t))
include L ht hA hB

theorem mixed_lead (hi : Unified17.Translates i e κ)
    (hd : p.SqUnit d) (hc : p.Form c i)
    (hr : r ≠ 0) (hg : r⁻¹ ∈ p.O) (hx : x=d*z^2) (ha : x+a=c*r^2) :
    ∃ R, p.Red (doubleX a b x) R ∧ Unified17.Safe R (L.A*L.B) := by
  let : CharP k 2 := p.char_two
  have hi0 : i ≠ 0 := by
    rcases ht with ⟨h,he,hk⟩|⟨h,he,hk⟩
    · exact (Unified17.mixed_one h hA hB he hk hi).1
    · exact (Unified17.mixed_two h hA hB he hk hi).1
  obtain ⟨X,hX,he⟩ := L.mixed_ratio hd hc hi0 hr hg hx ha
  obtain ⟨_,_,hn,hs⟩ := Unified17.mixed_duplicate ht hA hB hi he
  exact ⟨_,(((hX.pow 2).sub L.rab).pow 2).div
    ((hX.mul (hX.add L.ra)).mul (hX.add L.rb)) hn,hs⟩

theorem mixed_either (hd : p.SqUnit d) (hc : p.Form c e) (hκ : p.Form D κ)
    (hD : a*(a-b)=4*D) (hh : (E a b).Nonsingular x y) (hy : y ≠ 0)
    (hx : x=d*z^2) (ha : x+a=c*r^2) :
    ∃ R, p.Red (doubleX a b x) R ∧ Unified17.Safe R (L.A*L.B) := by
  have hn : x*(x+a)*(x+b) ≠ 0 := (L.eqn hh) ▸ pow_ne_zero 2 hy
  obtain ⟨hh',hxb⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hx0,hxa⟩ := mul_ne_zero_iff.mp hh'
  have hn' : c*r^2 ≠ 0 := ha ▸ hxa
  have hc0 := left_ne_zero_of_mul hn'
  have hr0 : r ≠ 0 := by intro hz; exact hn' (by rw [hz]; ring)
  rcases Place.inverse_or_half (p := p) r with hg|hg
  · exact L.mixed_lead ht hA hB (.inl rfl) hd hc hr0 hg hx ha
  have hi : (2/(c*r))⁻¹ ∈ p.O := by
    rw [inv_div,mul_div_assoc]
    exact p.O.mul_mem hc.mem hg
  rw [← translated_value L.ha L.hab hx0 hxa hxb]
  exact L.mixed_lead ht hA hB (.inr (.inl rfl)) (hd.neg_mul L.hA) (hc.mul hκ)
    (div_ne_zero (by norm_num) (mul_ne_zero hc0 hr0)) hi
    (translated_rep hx0 hxa (L.eqn hh) hx) (translated_char hr0 hc0 hxa ha hD)

theorem mixed_affine [DecidableEq K] (hd : p.SqUnit d) (hc : p.Form c e)
    (hκ : p.Form D κ) (hD : a*(a-b)=4*D) (hh : (E a b).Nonsingular x y)
    (hy : y ≠ 0) (hx : x=d*z^2) (ha : x+a=c*r^2) :
    p.depth ((2:ℕ) • Point.some x y hh)=1 ∧ L.safe ((2:ℕ) • Point.some x y hh) := by
  obtain ⟨R,hR,h0,h1,h2⟩ := L.mixed_either ht hA hB hd hc hκ hD hh hy hx ha
  have hu : p.Leading ((x^2-a*b)^2/(4*y^2)) 1 R := by
    refine ⟨by decide,h0,?_⟩
    unfold doubleX at hR
    rw [← L.eqn hh] at hR
    convert hR using 1
    field_simp
    ring
  obtain ⟨hq,he⟩ := duplication (by norm_num) L.ha L.hb L.hab hh hy
  rw [he]
  exact ⟨hu.depth_eq,_,_,hu,h1,h2⟩

end

variable [NumberField K] [DecidableEq K] {a b t q w e κ : 𝓞 K}
local notation "R" => 𝓞 K
local notation "ι" => algebraMap (𝓞 K) K

theorem mixed (L : LocalParams (ι a) (ι b) p) (f : R →+* k)
    (hker : ∀ x, f x=0 ↔ q∣x) (hred : ∀ x : R, p.Red (x:K) (f x))
    (h2 : q*w=2) (hc : IsCoprime q w)
    (ht : (f t^4+f t+1=0 ∧ e=eFirst t ∧ κ=kFirst t) ∨
      (f t^4+f t^3+f t^2+f t+1=0 ∧ e=eSecond t ∧ κ=kSecond t))
    (hA : L.A = 1/f t) (hB : L.B = 1/(f t^3+f t))
    {S : (E (ι a) (ι b)).Point} (hn : (2:ℕ) • S ≠ 0) {u v : Rˣ} {z r : K}
    (h0 : d0 S = ι (u:R)*z^2) (h1 : d1 S = ι (w*(v:R))*r^2)
    (hU : SquareAt q (u:R))
    (he : ∃ l j : R, ¬q∣l ∧ q^2∣w*(v:R)-l^2*(1+2*j) ∧ q∣j^2-e)
    {D : R} (hD : a*(a-b)=4*D)
    (hk : ∃ l j : R, ¬q∣l ∧ q^2∣D-l^2*(1+2*j) ∧ q∣j^2-κ) :
    p.depth ((2:ℕ) • S)=1 ∧ L.safe ((2:ℕ) • S) := by
  have hT : (f t^4+f t+1=0 ∧ f e=f t^3+f t^2+f t+1 ∧ f κ=f t^3+f t^2) ∨
      (f t^4+f t^3+f t^2+f t+1=0 ∧ f e=f t+1 ∧ f κ=f t^3+1) := by
    rcases ht with ⟨h,rfl,rfl⟩|⟨h,rfl,rfl⟩
    · exact .inl ⟨h,by simp [eFirst],by simp [kFirst]⟩
    · exact .inr ⟨h,by simp [eSecond],by simp [kSecond]⟩
  cases S with
  | zero => exact (hn (smul_zero _)).elim
  | some x y h =>
    obtain ⟨_,_,hx,hxa⟩ := Frame.ordinary h hn (L.eqn h)
    rw [hx] at h0
    rw [hxa] at h1
    have hD' := congrArg ι hD
    simp only [map_mul,map_sub,map_ofNat] at hD'
    exact L.mixed_affine hT hA hB (Place.sqUnit f hker hred h2 hc hU)
      (Place.lift_form f hker hred h2 hc he) (Place.lift_form f hker hred h2 hc hk)
      hD' h (ordinate_ne_of_double h hn) h0 h1

end CyclotomicForms.SquareDescent.LocalParams
