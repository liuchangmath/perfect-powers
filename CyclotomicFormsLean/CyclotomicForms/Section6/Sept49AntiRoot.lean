import CyclotomicForms.Section6.Sept49Base

/-!
# Choosing the fixed chord point for the cubic of coefficient 49

The two periods give the conjugate numbers with sum seven and product
fourteen. Comparison modulo nine determines their order modulo three.
We use the opposite order for the chord.
-/

namespace CyclotomicForms.Section6.Sept49.AntiChord
open NumberField SevenSymmetry SeptLocalThree
local notation "R" => 𝓞 K

structure Fixed (u v : R) : Prop where
  sum : u+v=7
  prod : u*v=14
  left : S u=u
  right : S v=v
  conj : kappa (u:K)=(v:K)

variable {u v A B C : R}

theorem Fixed.conj' (h : Fixed u v) : kappa (v:K)=(u:K) := by
  rw [← h.conj,kappa_kappa]

theorem Fixed.swap (h : Fixed u v) : Fixed v u :=
  ⟨(add_comm _ _).trans h.sum,(mul_comm _ _).trans h.prod,h.right,h.left,h.conj'⟩

theorem Fixed.cubic (h : Fixed u v) : u^3+v^3=49 := by
  rw [show u^3+v^3 = (u+v)^3-3*u*v*(u+v) by ring,mul_assoc 3,h.prod,h.sum]
  norm_num

theorem Fixed.mixed (h : Fixed u v) : v*u^2+u*v^2=98 := by
  rw [show v*u^2+u*v^2=u*v*(u+v) by ring,h.prod,h.sum]
  norm_num

theorem Fixed.distinct (h : Fixed u v) : ¬ (3:R) ∣ v-u := by
  intro hd
  have he : (v-u)^2 = -7 := by
    rw [show (v-u)^2=(u+v)^2-4*(u*v) by ring,h.sum,h.prod]
    norm_num
  obtain ⟨r,hr⟩ := hd
  apply prime3.not_isUnit
  apply isUnit_of_dvd_one
  refine ⟨-r*(v-u)-2,?_⟩
  linear_combination he - (v-u)*hr

private noncomputable abbrev w : R := primitive.toInteger

private theorem fixed_exists : ∃ u v : R, Fixed u v := by
  have hw : IsPrimitiveRoot w 7 := primitive.toInteger_isPrimitiveRoot
  have hg : 1+w+w^2+w^3+w^4+w^5+w^6=0 := by
    simpa [Finset.sum_range_succ] using hw.geom_sum_eq_zero (by decide)
  let u := 4+w+w^2+w^4
  have hσ : S w=w^2 := RingOfIntegers.ext sigma_apply
  have hu : S u = u := by
    unfold u
    rw [map_add,map_add,map_add,map_pow,map_pow,hσ,map_ofNat]
    linear_combination w*hw.pow_eq_one
  refine ⟨u,7-u,by ring,?_,hu,by rw [map_sub,map_ofNat,hu],?_⟩
  · unfold u
    linear_combination -2*hg - w*hw.pow_eq_one
  · have hk : kappa (root^2)=root^5 := by
      rw [map_pow,kappa_apply,← pow_mul,show 6*2=7+5 by rfl,pow_add,primitive.pow_eq_one,one_mul]
    have hk' : kappa (root^4)=root^3 := by
      rw [map_pow,kappa_apply,← pow_mul,show 6*4=7*3+3 by rfl,pow_add,pow_mul,
        primitive.pow_eq_one,one_pow,one_mul]
    have hg' : 1+root+root^2+root^3+root^4+root^5+root^6=0 := by
      simpa [Finset.sum_range_succ] using primitive.geom_sum_eq_zero (by decide)
    have hu' : (u:K)=4+root+root^2+root^4 := by
      unfold u
      rw [RingOfIntegers.coe_eq_algebraMap,map_add,map_add,map_add,map_ofNat,map_pow,map_pow]
      rfl
    rw [hu',map_add,map_add,map_add,map_ofNat,hk,hk',kappa_apply]
    change _ = algebraMap R K (7-u)
    rw [map_sub,map_ofNat,← RingOfIntegers.coe_eq_algebraMap,hu']
    linear_combination hg'

private theorem residues (he : A^3+B^3=49*C^3) (hn : ¬ (3:R) ∣ C) :
    (3:R) ∣ A+B-C ∧ (3:R) ∣ A*B-2*C^2 := by
  have hs : (3:R) ∣ A+B-C := by
    apply prime3.dvd_of_dvd_pow (n := 3)
    refine ⟨(A+B)*A*B + 16*C^3 - (A+B)*C*(A+B-C),?_⟩
    linear_combination he
  refine ⟨hs,?_⟩
  obtain ⟨r,hr⟩ := hs
  have hp : (3:R) ∣ C*(A*B-2*C^2) := by
    refine ⟨r*C^2+3*r^2*C+3*r^3-r*A*B-6*C^3,?_⟩
    apply mul_left_cancel₀ prime3.ne_zero
    linear_combination -he + ((A+B)^2+(A+B)*(C+3*r)+(C+3*r)^2-3*A*B)*hr
  exact (prime3.dvd_or_dvd hp).resolve_left hn

theorem choose_fixed (he : A^3+B^3=49*C^3) (hn : ¬ (3:R) ∣ C) :
    ∃ u v : R, Fixed u v ∧ (3:R) ∣ A-v*C ∧ (3:R) ∣ B-u*C := by
  obtain ⟨u,v,h⟩ := fixed_exists
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := residues he hn
  have hd : (3:R) ∣ (A-u*C)*(A-v*C) := by
    refine ⟨A*r-s-2*A*C+4*C^2,?_⟩
    linear_combination A*hr - hs - A*C*h.sum + C^2*h.prod
  have other {p q : R} (hh : Fixed p q) (ha : (3:R) ∣ A-q*C) : (3:R) ∣ B-p*C := by
    obtain ⟨t,ht⟩ := ha
    exact ⟨r-t-2*C,by linear_combination hr - ht - C*hh.sum⟩
  rcases prime3.dvd_or_dvd hd with ha | ha
  · exact ⟨v,u,h.swap,ha,other h.swap ha⟩
  · exact ⟨u,v,h,ha,other h ha⟩

end CyclotomicForms.Section6.Sept49.AntiChord
