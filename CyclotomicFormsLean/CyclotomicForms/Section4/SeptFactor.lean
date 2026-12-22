import CyclotomicForms.Section4.SeptDefs
import CyclotomicForms.Section4.SeptFactorUnit
import CyclotomicForms.Section6.Classes

/-!
# Square extraction for the twisted seventh-form quotient

The product of the three differences is a power of seven. Thus coprimality
to seven and to the denominator suffices to separate the first factor from
the other two. Class number one then gives a square up to a unit.
-/

namespace CyclotomicForms.Sept
open NumberField Section6.SevenSymmetry

local instance : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ

private theorem factors_coprime (A B : 𝓞 K) (hc : IsCoprime A B) (h7 : IsCoprime A 7) :
    IsCoprime (A-alpha t*B^2) ((A-alpha (t^2-2)*B^2)*(A-alpha (1-t-t^2)*B^2)) := by
  have hb : IsCoprime (A-alpha t*B^2) (B^2) :=
    IsCoprime.sub_mul_right_left_iff.mpr hc.pow_right
  have hs : IsCoprime (A-alpha t*B^2) 7 := by
    rw [alpha,neg_mul,neg_mul,sub_neg_eq_add,mul_assoc]
    exact h7.add_mul_left_left _
  have hd : IsCoprime (A-alpha t*B^2) ((7 : 𝓞 K)^5) := hs.pow_right
  rw [← disc_eq] at hd
  have sep (a : 𝓞 K) (ha : IsCoprime (A-alpha t*B^2) (alpha t-a)) :
      IsCoprime (A-alpha t*B^2) (A-a*B^2) := by
    rw [show A-a*B^2 = (alpha t-a)*B^2 + (A-alpha t*B^2)*1 by ring]
    exact (ha.mul_right hb).add_mul_left_right _
  apply IsCoprime.mul_right
  · exact sep _ hd.of_mul_right_left.of_mul_right_left
  · apply sep
    simpa only [neg_sub] using hd.of_mul_right_right.neg_right

theorem factor {A B C : ℤ} (hc : IsCoprime A B) (h7 : ¬(7:ℤ) ∣ A)
    (he : C^2 = A*(A+49*B^2)^2+16807*B^6) :
    ∃ (i j k : ℕ) (b : 𝓞 K), i < 2 ∧ j < 2 ∧ k < 2 ∧
      (A:𝓞 K) - alpha t * (B:𝓞 K)^2 = (-1)^i * t^j * (t^2-2)^k * b^2 := by
  have hs : IsCoprime A 7 := by
    have hp : Prime (7:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_seven
    exact (hp.coprime_iff_not_dvd.mpr h7).symm
  have hc' : IsCoprime (A:𝓞 K) (B:𝓞 K) := hc.map (Int.castRingHom (𝓞 K))
  have hs' : IsCoprime (A:𝓞 K) 7 := by
    simpa using hs.map (Int.castRingHom (𝓞 K))
  have hprod := prod_eq (A:𝓞 K) (B:𝓞 K)
  have he' : (A:𝓞 K)*(A+49*(B:𝓞 K)^2)^2+16807*(B:𝓞 K)^6 = (C:𝓞 K)^2 := by
    exact_mod_cast he.symm
  rw [he',mul_assoc] at hprod
  have : IsPrincipalIdealRing (𝓞 K) := classNumber_eq_one_iff.mp (classNumber_seven K)
  obtain ⟨d,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' (factors_coprime _ _ hc' hs') hprod
  obtain ⟨i,j,k,v,hi,hj,hk,hv⟩ := UnitSquare.square_units primitive u
  refine ⟨i,j,k,v*d,hi,hj,hk,?_⟩
  rw [← hu,hv,t,w]
  ring

end CyclotomicForms.Sept
