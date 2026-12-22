import CyclotomicForms.Section6.FiveLocalPrime

/-! The real cubic twist over the fifth cyclotomic field.
The pair ζ², ζ³ has cube sum ζ + ζ⁴. Its residues at three are distinct and
conjugate, so neither can equal the residue of a real quotient. -/

namespace CyclotomicForms.Section6.FiveLocal
open NumberField FiveSymmetry

private noncomputable abbrev z : 𝓞 K := primitive.toInteger

private noncomputable def conjInt : 𝓞 K →+* 𝓞 K :=
  RingOfIntegers.mapRingHom kappa.toRingEquiv.toRingHom

private theorem conj_twice (x : 𝓞 K) : conjInt (conjInt x) = x :=
  RingOfIntegers.ext (kappa_kappa (x:K))

private theorem conj_sq : conjInt (z^2) = z^3 := by
  have hz : conjInt z = z^4 := RingOfIntegers.ext kappa_apply
  rw [map_pow,hz,← pow_mul,show 4*2 = 5+3 by decide,pow_add,
    show z^5 = 1 from primitive.toInteger_isPrimitiveRoot.pow_eq_one,one_mul]

private theorem real_residue {A C u v : 𝓞 K} (hconj : conjInt u = v)
    (hdiff : ¬ (3:𝓞 K) ∣ u-v)
    (ha : kappa (A:K)*(C:K) = (A:K)*kappa (C:K))
    (hu : (3:𝓞 K) ∣ A-u*C) : (3:𝓞 K) ∣ C := by
  have he : conjInt A * C = A * conjInt C := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul]
    exact ha
  have hv := map_dvd conjInt hu
  rw [map_ofNat,map_sub,map_mul,hconj] at hv
  have hd : (3:𝓞 K) ∣ (u-v) * (C * conjInt C) := by
    obtain ⟨X,hX⟩ := hu
    obtain ⟨Y,hY⟩ := hv
    exact ⟨Y*C-X*conjInt C,by linear_combination C*hY - conjInt C*hX - he⟩
  rcases prime3.dvd_or_dvd ((prime3.dvd_or_dvd hd).resolve_left hdiff) with h|h
  · exact h
  have hh := map_dvd conjInt h
  rwa [conj_twice,map_ofNat] at hh

private theorem cube_sum (C : 𝓞 K) :
    (z+z^4)*C^3 = (z^2*C)^3+(z^3*C)^3 := by
  have hz := (show z^5 = 1 from primitive.toInteger_isPrimitiveRoot.pow_eq_one)
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,
    show 2*3 = 5+1 by decide,show 3*3 = 5+4 by decide,pow_add z 5 1,pow_add z 5 4,
    hz,pow_one,one_mul,one_mul,add_mul]

/-- In fact the reality of the first quotient suffices for the obstruction. -/
theorem real_first {A B C : 𝓞 K}
    (h : A^3+B^3 = (primitive.toInteger+primitive.toInteger^4)*C^3)
    (ha : kappa (A:K)*(C:K) = (A:K)*kappa (C:K)) : (3:𝓞 K) ∣ C := by
  obtain ⟨hs,hp⟩ := cube_pair (h.trans (cube_sum C))
  have hsum : ¬ (3:𝓞 K) ∣ z^2+z^3 := by simpa [z] using not_dvd_pair 1
  have hdif : ¬ (3:𝓞 K) ∣ z^2-z^3 := by
    simpa [z,sub_eq_add_neg] using not_dvd_pair (-1)
  rcases prime3.dvd_or_dvd hp with hd|hd
  · have hdiv : (3:𝓞 K) ∣ (z^2+z^3)*C := by
      rw [add_mul]
      simpa using dvd_sub hd hs
    exact (prime3.dvd_or_dvd hdiv).resolve_left hsum
  have hp' : (3:𝓞 K) ∣ (A-z^2*C)*(A-z^3*C) := by
    obtain ⟨Q,hQ⟩ := hs
    obtain ⟨P,hP⟩ := hd
    exact ⟨A*Q-P,by linear_combination A*hQ - hP⟩
  rcases prime3.dvd_or_dvd hp' with h₁|h₂
  · exact real_residue conj_sq hdif ha h₁
  have hκ : conjInt (z^3) = z^2 := by rw [← conj_sq,conj_twice]
  exact real_residue hκ (fun hd ↦ hdif (by simpa using dvd_neg.mpr hd)) ha h₂

set_option linter.unusedVariables false in
theorem real_case {A B C : 𝓞 K}
    (h : A^3+B^3 = (primitive.toInteger+primitive.toInteger^4)*C^3)
    (ha : kappa (A:K)*(C:K) = (A:K)*kappa (C:K))
    (hb : kappa (B:K)*(C:K) = (B:K)*kappa (C:K)) : (3:𝓞 K) ∣ C :=
  real_first h ha

end CyclotomicForms.Section6.FiveLocal
