import CyclotomicForms.Squares.LocalPlace
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! Localization at the kernel of a residue homomorphism, realized inside
the original field by fractions whose denominators have nonzero image. -/
namespace CyclotomicForms.SquareDescent.Place
open NumberField
variable {K k : Type*} [Field K] [Field k] [NumberField K]


private def Fr (f : (𝓞 K) →+* k) (x : K) (r : k) : Prop :=
  ∃ a b : (𝓞 K), f b ≠ 0 ∧ x*(b:K)=(a:K) ∧ r*f b=f a

variable {f : (𝓞 K) →+* k} {x y : K} {r s : k}

omit [NumberField K] in
private theorem fr_int (f : (𝓞 K) →+* k) (a : (𝓞 K)) : Fr f (a:K) (f a) :=
  ⟨a,1,by simp,by simp,by simp⟩

omit [NumberField K] in
private theorem fr_of_denom (a b : (𝓞 K)) (hb : f b ≠ 0) (he : x*(b:K)=(a:K)) :
    Fr f x (f a / f b) := ⟨a,b,hb,he,div_mul_cancel₀ _ hb⟩

omit [NumberField K] in
private theorem fr_unique (h : Fr f x r) (g : Fr f x s) : r=s := by
  obtain ⟨a,b,hb,ha,hr⟩ := h
  obtain ⟨c,d,hd,hc,hs⟩ := g
  have hh : a*d=c*b := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul]
    change (a:K)*(d:K)=(c:K)*(b:K)
    rw [← ha,← hc]; ring
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  rw [← mul_assoc,hr,mul_comm (f b),← mul_assoc,hs,← map_mul,← map_mul,hh]

omit [NumberField K] in
private theorem fr_mul (h : Fr f x r) (g : Fr f y s) : Fr f (x*y) (r*s) := by
  obtain ⟨a,b,hb,ha,hr⟩ := h
  obtain ⟨c,d,hd,hc,hs⟩ := g
  refine ⟨a*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · simp only [map_mul]
    exact (mul_mul_mul_comm x y (b:K) (d:K)).trans (by rw [ha,hc])
  · rw [map_mul,map_mul,mul_mul_mul_comm,hr,hs]

omit [NumberField K] in
private theorem fr_add (h : Fr f x r) (g : Fr f y s) : Fr f (x+y) (r+s) := by
  obtain ⟨a,b,hb,ha,hr⟩ := h
  obtain ⟨c,d,hd,hc,hs⟩ := g
  refine ⟨a*d+c*b,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · simp only [map_mul,map_add]
    change (x+y)*((b:K)*(d:K))=(a:K)*(d:K)+(c:K)*(b:K)
    rw [← ha,← hc]; ring
  · rw [map_add,map_mul,map_mul,map_mul,← hr,← hs]; ring

private def localRing (f : (𝓞 K) →+* k) : Subring K where
  carrier := {x | ∃ r, Fr f x r}
  zero_mem' := ⟨0,by simpa using fr_int f 0⟩
  one_mem' := ⟨1,by simpa using fr_int f 1⟩
  add_mem' := by
    rintro x y ⟨r,h⟩ ⟨s,g⟩
    exact ⟨_,fr_add h g⟩
  neg_mem' := by
    rintro x ⟨r,a,b,hb,ha,hr⟩
    exact ⟨-r,-a,b,hb,by rw [neg_mul,ha]; simp,by rw [neg_mul,hr,map_neg]⟩
  mul_mem' := by
    rintro x y ⟨r,h⟩ ⟨s,g⟩
    exact ⟨_,fr_mul h g⟩

private theorem local_scale [IsPrincipalIdealRing (𝓞 K)] (f : (𝓞 K) →+* k) (q w : (𝓞 K))
    (hq : Prime q) (hker : ∀ r, f r=0 ↔ q∣r) (h2 : (2:(𝓞 K))=q*w) (x : K) :
    ∃ n : ℕ, (2:K)^n*x ∈ localRing f := by
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hxb : x*(b:K)=(a:K) := (eq_div_iff (RingOfIntegers.coe_ne_zero_iff.mpr hb0)).mp hab.symm
  obtain ⟨c,hc,hn⟩ := (hq.finiteMultiplicity_iff_ne_zero.mpr hb0).exists_eq_pow_mul_and_not_dvd
  let n := multiplicity q b
  refine ⟨n,_,fr_of_denom (a*w^n) c (mt (hker c).mp hn) ?_⟩
  have h2' : (2:K)=(q:K)*(w:K) := by
    simpa only [map_ofNat,map_mul] using congrArg (algebraMap (𝓞 K) K) h2
  have hb' : (b:K)=(q:K)^n*(c:K) := by
    simpa only [map_mul,map_pow] using congrArg (algebraMap (𝓞 K) K) hc
  rw [hb'] at hxb
  simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow]
  change (2:K)^n*x*(c:K)=(a:K)*(w:K)^n
  rw [h2',mul_pow,← hxb]; ring

theorem of_prime [IsPrincipalIdealRing (𝓞 K)] (f : (𝓞 K) →+* k) (q w : (𝓞 K))
    (hq : Prime q) (hker : ∀ r, f r=0 ↔ q∣r) (h2 : (2:(𝓞 K))=q*w) (hw : f w ≠ 0) :
    ∃ v : Place K k, ∀ a : (𝓞 K), v.Red (a:K) (f a) := by
  let O := localRing f
  choose g hg using fun x : O ↦ (show ∃ r, Fr f (x:K) r from x.property)
  let F : O →+* k :=
    { toFun := g
      map_zero' := fr_unique (hg 0) (by simpa using fr_int f 0)
      map_one' := fr_unique (hg 1) (by simpa using fr_int f 1)
      map_add' := fun x y ↦ fr_unique (hg (x+y)) (fr_add (hg x) (hg y))
      map_mul' := fun x y ↦ fr_unique (hg (x*y)) (fr_mul (hg x) (hg y)) }
  have h2' : (2:K)=(q:K)*(w:K) := by
    simpa only [map_ofNat,map_mul] using congrArg (algebraMap (𝓞 K) K) h2
  have hker' (u : O) : F u = 0 ↔ (u:K)/2 ∈ O := by
    constructor
    · intro hu
      obtain ⟨a,b,hb,ha,hr⟩ := hg u
      change g u=0 at hu
      rw [hu,zero_mul] at hr
      obtain ⟨d,hd⟩ := (hker a).mp hr.symm
      refine ⟨_,fr_of_denom d (b*w) (by rw [map_mul]; exact mul_ne_zero hb hw) ?_⟩
      have hd' : (a:K)=(q:K)*(d:K) := by
        simpa only [map_mul] using congrArg (algebraMap (𝓞 K) K) hd
      rw [RingOfIntegers.coe_eq_algebraMap (x := b*w),map_mul]
      change (u:K)/2*((b:K)*(w:K))=(d:K)
      rw [div_mul_eq_mul_div,div_eq_iff (by norm_num : (2:K) ≠ 0),
        ← mul_assoc,ha,hd',h2']
      ring
    · rintro ⟨r,hr⟩
      have ht : Fr f (2:K) 0 := by
        have he := fr_int f 2
        rw [(hker 2).mpr ⟨w,h2⟩] at he
        simpa only [RingOfIntegers.coe_eq_algebraMap,map_ofNat] using he
      have he := fr_mul ht hr
      rw [mul_div_cancel₀ _ (by norm_num : (2:K) ≠ 0),zero_mul] at he
      exact fr_unique (hg u) he
  have hinv (u : O) (hu : F u ≠ 0) : (u:K)⁻¹ ∈ O := by
    obtain ⟨a,b,hb,ha,hr⟩ := hg u
    have hn : f a ≠ 0 := hr ▸ (mul_ne_zero (show g u ≠ 0 from hu) hb)
    have hu' : (u:K) ≠ 0 := by
      intro hz
      apply hn
      have h : a=0 := RingOfIntegers.coe_eq_zero_iff.mp (by change (a:K)=0; rw [← ha,hz,zero_mul])
      rw [h,map_zero]
    exact ⟨_,fr_of_denom b a hn (by rw [← ha,inv_mul_cancel_left₀ hu'])⟩
  refine ⟨⟨O,F,hker',hinv,local_scale f q w hq hker h2⟩,fun a ↦ ?_⟩
  let u : O := ⟨a,⟨_,fr_int f a⟩⟩
  exact ⟨u,rfl,fr_unique (hg u) (fr_int f a)⟩

end CyclotomicForms.SquareDescent.Place
