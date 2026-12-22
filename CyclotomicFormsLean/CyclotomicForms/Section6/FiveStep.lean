import CyclotomicForms.Section6.FiveLift
import CyclotomicForms.Section6.FiveMatch
import CyclotomicForms.Section6.FiveTransfer
import CyclotomicForms.Section6.FiveUnitClass

/-! One step of each of the two infinite descents. In the fixed case, three distinct
unit exponents would make θ a cube. In the exchanged case, conjugation forces
the two exchanged factors to have the same exponent. -/
namespace CyclotomicForms.Section6.FiveStep
open NumberField FiveSymmetry FiveFrame FiveLift FiveTransfer FiveUnitClass
local notation "R" => 𝓞 K

variable {A B C c x y z d : R}

private theorem single (ht : Triple d C c x y z) (hd : IsUnit d) :
    ∃ (i : Fin 3) (X : R), x = theta^i.val*X^3 :=
  factor hd ((mul_assoc x y z).symm.trans ht.prod) (ht.cop.mul_right ht.rot.rot.cop.symm)

private theorem two (ht : Triple theta C c x y z) {i j k : Fin 3} {X Y Z : R}
    (hx : x = theta^i.val*X^3) (hy : y = theta^j.val*Y^3)
    (hz : z = theta^k.val*Z^3) : i = j ∨ j = k ∨ k = i := by
  by_contra! h
  have hi : i.val+j.val+k.val = 3 := by omega
  have hm : (theta*X*Y*Z)^3 = theta*c^3 := by
    rw [← ht.prod,hx,hy,hz]
    calc
      _ = theta^(i.val+j.val+k.val)*(X*Y*Z)^3 := by rw [hi]; ring
      _ = _ := by rw [pow_add,pow_add]; ring
  have hc : c ≠ 0 := by
    intro he
    exact ht.nz (by rw [ht.prod,he]; ring)
  have h0 : (c:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hc
  apply theta_not_cube (((theta*X*Y*Z:R):K)/(c:K))
  rw [div_pow,div_eq_iff (pow_ne_zero _ h0)]
  simpa only [map_pow,map_mul] using congrArg (algebraMap R K) hm

private def Next (d C : R) (test : R → R → R → Prop) : Prop :=
  ∃ X Y Z : R, Z ≠ 0 ∧ IsCoprime X Y ∧ X^3+Y^3=d*Z^3 ∧ test X Y Z ∧ 3*Z ∣ C

private theorem paired (ht : Triple theta C c x y z) (hr : Fixed x y z)
    {e X Y : R} (he : IsUnit e) (hx : x=e*X^3) (hy : y=e*Y^3) : Next theta C Fixed := by
  obtain ⟨Z,hZ,hdiv,hcop,hxy,hz⟩ := ht.scale theta_unit he hx hy
  exact ⟨X,Y,Z,hZ,hcop,hxy,⟨transfer he theta_unit theta_fixed hZ hx hx hz hr.1,
    transfer he theta_unit theta_fixed hZ hy hy hz hr.2⟩,hdiv⟩

theorem fixed_step (h : A^3+B^3=theta*C^3) (hC : C ≠ 0)
    (hp : IsCoprime A B) (hr : Fixed A B C) :
    ∃ X Y Z : R, Z ≠ 0 ∧ IsCoprime X Y ∧ X^3+Y^3=theta*Z^3 ∧ Fixed X Y Z ∧ 3*Z ∣ C := by
  have hn : (C:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hC
  have hc : (3:R) ∣ C := FiveLocal.real_first h (by
    have hh := hr.1
    rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff kappa kappa.injective).mpr hn) hn] at hh
    exact hh)
  obtain ⟨c,x,y,z,ht,hf⟩ := fixed h theta_unit hC hp hr hc
  obtain ⟨i,X,hx⟩ := single ht theta_unit
  obtain ⟨j,Y,hy⟩ := single ht.rot theta_unit
  obtain ⟨k,Z,hz⟩ := single ht.rot.rot theta_unit
  rcases two ht hx hy hz with rfl|rfl|rfl
  · exact paired ht hf (theta_unit.pow _) hx hy
  · exact paired ht.rot (hf.rot ht) (theta_unit.pow _) hy hz
  · exact paired ht.rot.rot ((hf.rot ht).rot ht.rot) (theta_unit.pow _) hz hx

theorem swapped_step (h : A^3+B^3=(1:R)*C^3) (hC : C ≠ 0)
    (hp : IsCoprime A B) (hr : Swapped A B C) :
    ∃ X Y Z : R, Z ≠ 0 ∧ IsCoprime X Y ∧ X^3+Y^3=(1:R)*Z^3 ∧ Swapped X Y Z ∧ 3*Z ∣ C := by
  obtain ⟨c,x,y,z,ht,hf⟩ := swapped h hC hp hr
  obtain ⟨i,X,hx⟩ := single ht isUnit_one
  obtain ⟨j,Y,hy⟩ := single ht.rot isUnit_one
  have hij := FiveMatch.same theta_unit theta_fixed theta_not_cube ht.ne.1 ht.ne.2.1
    ht.ne.2.2 ht.sum hx hy hf
  subst j
  obtain ⟨Z,hZ,hdiv,hcop,hxy,hz⟩ := ht.scale isUnit_one (theta_unit.pow _) hx hy
  have h1 : kappa ((1:R):K) = ((1:R):K) := by simp
  exact ⟨X,Y,Z,hZ,hcop,hxy,transfer (theta_unit.pow _) isUnit_one h1 hZ hx hy hz hf,hdiv⟩

end CyclotomicForms.Section6.FiveStep
