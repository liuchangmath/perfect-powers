import CyclotomicForms.Squares.LocalParameters
import CyclotomicForms.Squares.LocalDepth
import CyclotomicForms.Squares.GlobalFour

/-! Local square representatives modulo 4 and first-order characters. -/
namespace CyclotomicForms.SquareDescent.Place
open NumberField
variable {K k : Type*} [Field K] [Field k] {p : Place K k}
  {a b x y z : K} {r s e d : k}

/-- A local unit which is a square modulo four. -/
def SqUnit (p : Place K k) (x : K) : Prop :=
  ∃ (l u : K) (t : k), p.Red l t ∧ t ≠ 0 ∧ u ∈ p.O ∧ x=l^2+4*u

/-- A local unit with character e. -/
def Form (p : Place K k) (x : K) (e : k) : Prop :=
  ∃ (l j u : K) (t i : k), p.Red l t ∧ t ≠ 0 ∧ p.Red j i ∧ i^2=e ∧
    u ∈ p.O ∧ x=l^2*(1+2*j)+4*u

section
variable [CharZero K]

theorem SqUnit.neg_mul (h : p.SqUnit x) (ha : p.Red ((a+1)/4) r) :
    p.SqUnit (-a*x) := by
  obtain ⟨l,u,t,hl,ht,hu,rfl⟩ := h
  refine ⟨l,u-((a+1)/4)*(l^2+4*u),t,hl,ht,?_,by ring⟩
  exact p.O.sub_mem hu (p.O.mul_mem ha.mem (p.O.add_mem (p.O.pow_mem hl.mem _)
    (p.O.mul_mem p.four.mem hu)))

theorem Form.mul (h : p.Form x e) (g : p.Form y d) : p.Form (x*y) (e+d) := by
  obtain ⟨l,j,u,t,i,hl,ht,hj,hi,hu,rfl⟩ := h
  obtain ⟨m,k',v,s,c,hm,hs,hk,hc,hv,rfl⟩ := g
  refine ⟨l*m,j+k',(l*m)^2*(j*k')+l^2*(1+2*j)*v+
    u*(m^2*(1+2*k')+4*v),t*s,i+c,hl.mul hm,mul_ne_zero ht hs,hj.add hk,?_,?_,by ring⟩
  · rw [add_sq,p.two_zero,zero_mul,zero_mul,add_zero,hi,hc]
  · obtain ⟨_,hur⟩ := red_of_mem hu
    obtain ⟨_,hvr⟩ := red_of_mem hv
    exact (((((hl.mul hm).pow 2).mul (hj.mul hk)).add
      (((hl.pow 2).mul (p.one.add (p.two.mul hj))).mul hvr)).add
      (hur.mul (((hm.pow 2).mul (p.one.add (p.two.mul hk))).add (p.four.mul hvr)))).mem

theorem red_sq_cancel (hx : x ∈ p.O) (hy : y ∈ p.O) (hz : p.Red z r)
    {u : K} (hu : u ∈ p.O) (he : x^2=y^2+2*z+4*u) : r=0 := by
  obtain ⟨a,ha⟩ := red_of_mem hx
  obtain ⟨b,hb⟩ := red_of_mem hy
  obtain ⟨c,hc⟩ := red_of_mem hu
  have h := ha.pow 2
  rw [he] at h
  have hab := h.unique (((hb.pow 2).add (p.two.mul hz)).add (p.four.mul hc))
  rw [zero_mul,zero_mul,add_zero,add_zero] at hab
  have hab' : a=b := (sq_eq_sq_iff_eq_or_eq_neg.mp hab).elim id
    (fun h ↦ h.trans (p.neg_eq b))
  subst a
  have hd := ha.sub hb
  rw [sub_self] at hd
  obtain ⟨m,hm,hdm⟩ := hd.factor
  obtain ⟨t,ht⟩ := red_of_mem hm
  have he' : z=2*(m^2+y*m-u) := by
    apply mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
    linear_combination -he+(x+y+2*m)*hdm
  rw [he'] at hz
  simpa only [zero_mul] using hz.unique (p.two.mul (((ht.pow 2).add (hb.mul ht)).sub hc))

theorem inverse_or_half (x : K) : x⁻¹ ∈ p.O ∨ x/2 ∈ p.O := by
  by_cases hx : x⁻¹ ∈ p.O
  · exact .inl hx
  right
  obtain ⟨n,r,hn,hr,he⟩ := denominator hx
  have h := ((he.inv hr).mul (p.two.pow (n-1))).mem
  rw [mul_inv_rev,inv_inv,show (2:K)^n=2*2^(n-1) by
    rw [← pow_succ',Nat.sub_add_cancel hn]] at h
  convert h using 1
  field_simp

end

section
variable [NumberField K] {q w : 𝓞 K} (f : 𝓞 K →+* k)
  (hker : ∀ x, f x=0 ↔ q∣x) (hred : ∀ x : 𝓞 K, p.Red (x:K) (f x))
  (h2 : q*w=2) (hc : IsCoprime q w)
local notation "ι" => algebraMap (𝓞 K) K
include hker hred h2 hc

omit [NumberField K] in
theorem lift_four {a b : 𝓞 K} (h : q^2 ∣ a-b) :
    ∃ u : K, u ∈ p.O ∧ ι a=ι b+4*u := by
  obtain ⟨u,hu⟩ := h
  have hw : f w ≠ 0 := by
    intro hz
    have hq := hc.isUnit_of_dvd' (dvd_refl q) ((hker w).mp hz)
    exact (hq.map f).ne_zero ((hker q).mpr (dvd_refl q))
  have he := congrArg ι hu
  have hh := congrArg ι h2
  simp only [map_sub,map_mul,map_pow,map_ofNat] at he hh
  refine ⟨ι u/(ι w)^2,((hred u).div ((hred w).pow 2) (pow_ne_zero 2 hw)).mem,?_⟩
  have hw0 : ι w ≠ 0 := (hred w).ne hw
  field_simp
  linear_combination (ι w)^2*he+(ι q*ι w+2)*ι u*hh

theorem sqUnit {u : (𝓞 K)ˣ} (h : SquareAt q (u:𝓞 K)) : p.SqUnit (ι (u:𝓞 K)) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨s,hs,he⟩ := lift_four f hker hred h2 hc hl
  rw [map_pow] at he
  refine ⟨ι l,s,f l,hred _,?_,hs,he⟩
  intro hz
  obtain ⟨r,hr⟩ := red_of_mem hs
  have hm : p.Red (ι (u:𝓞 K)) (f l^2+0*r) := by
    rw [he]
    exact ((hred l).pow 2).add (p.four.mul hr)
  exact (u.isUnit.map f).ne_zero (by simpa [hz] using (hred (u:𝓞 K)).unique hm)

theorem lift_form {a e : 𝓞 K} (h : ∃ l j : 𝓞 K, ¬q∣l ∧ q^2∣a-l^2*(1+2*j) ∧ q∣j^2-e) :
    p.Form (ι a) (f e) := by
  obtain ⟨l,j,hl,ha,hj⟩ := h
  obtain ⟨s,hs,he⟩ := lift_four f hker hred h2 hc ha
  simp only [map_mul,map_add,map_pow,map_one,map_ofNat] at he
  refine ⟨ι l,ι j,s,f l,f j,hred _,mt (hker l).mp hl,hred _,?_,hs,he⟩
  have h' := (hker _).mpr hj
  rwa [map_sub,map_pow,sub_eq_zero] at h'

end
end CyclotomicForms.SquareDescent.Place
