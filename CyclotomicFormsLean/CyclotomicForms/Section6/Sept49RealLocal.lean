import CyclotomicForms.Section6.Sept49AntiRoot
import CyclotomicForms.Section6.SeptRotate

/-!
# The real branch of the coefficient 49 cubic at three

Neither of the two period residues is fixed by complex conjugation.
The cubic form difference satisfies a simple identity modulo three
which transfers the residual relation to the next denominator.
-/

namespace CyclotomicForms.Section6.Sept49
open NumberField SevenSymmetry SeptLocalThree AntiChord
local notation "R" => 𝓞 K

theorem real_den {A B C : R} (he : A^3+B^3=49*C^3) (hk : RealPt A B C) :
    (3:R) ∣ C := by
  by_contra hn
  have hc : C ≠ 0 := fun h => hn (h.symm ▸ dvd_zero _)
  have hC := RingOfIntegers.coe_ne_zero_iff.mpr hc
  let f := RingOfIntegers.mapRingHom kappa.toRingEquiv.toRingHom
  have heq : f A*C=A*f C := by
    have hr := hk.1
    rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff kappa kappa.injective).mpr hC) hC] at hr
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul]
    exact hr
  obtain ⟨u,v,h,ha,_⟩ := choose_fixed he hn
  have hv : f v = u := RingOfIntegers.ext h.conj'
  have hb := map_dvd f ha
  rw [map_ofNat,map_sub,map_mul,hv] at hb
  obtain ⟨r,hr⟩ := ha
  obtain ⟨q,hq⟩ := hb
  have hd : (3:R) ∣ (v-u)*(C*f C) := by
    refine ⟨q*C-r*f C,?_⟩
    linear_combination C*hq - f C*hr - heq
  have hfc := (prime3.dvd_or_dvd ((prime3.dvd_or_dvd hd).resolve_left h.distinct)).resolve_left hn
  have hff : f (f C)=C := RingOfIntegers.ext (kappa_kappa (C:K))
  apply hn
  simpa only [map_ofNat,hff] using map_dvd f hfc

private theorem cube_residue {Δ c t u : R}
    (hp : Δ^3*t=49*c^3) (h : (3:R) ∣ t-u^3) : (3:R) ∣ c-Δ*u := by
  obtain ⟨r,hr⟩ := h
  apply prime3.dvd_of_dvd_pow (n := 3)
  refine ⟨Δ^3*r-16*c^3-c*(Δ*u)*(c-Δ*u),?_⟩
  linear_combination Δ^3*hr - hp

theorem real_res {Δ c x y z e A B H : R} (hp : Δ^3*(x*y*z)=49*c^3)
    (_hs : x+y+z=0) (_hu : IsUnit e) (ha : A=Δ*(e*SeptRotate.F x y))
    (hb : B=Δ*(e*SeptRotate.F y x)) (hh : H=e*(x^2+x*y+y^2)*c)
    (h : (3:R) ∣ x*y*z-(x-y)^3 ∨ (3:R) ∣ x*y*z+(x-y)^3) :
    (3:R) ∣ H-(A-B) ∨ (3:R) ∣ H+(A-B) := by
  rw [ha,hb,hh]
  unfold SeptRotate.F
  rcases h with h | h
  · right
    obtain ⟨r,hr⟩ := cube_residue hp h
    refine ⟨e*(x^2+x*y+y^2)*r+e*Δ*(x^3-y^3+x^2*y-x*y^2),?_⟩
    linear_combination e*(x^2+x*y+y^2)*hr
  · left
    have h' : (3:R) ∣ x*y*z-(-(x-y))^3 := by rw [(by decide : Odd 3).neg_pow,sub_neg_eq_add]; exact h
    obtain ⟨r,hr⟩ := cube_residue hp h'
    refine ⟨e*(x^2+x*y+y^2)*r-e*Δ*(x^3-y^3+x^2*y-x*y^2),?_⟩
    linear_combination e*(x^2+x*y+y^2)*hr

end CyclotomicForms.Section6.Sept49
