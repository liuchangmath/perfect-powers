import CyclotomicForms.Squares.FieldBasic

/-! # Small prime ideals in a real prime cyclotomic field -/

namespace CyclotomicForms.SquareField
open NumberField Ideal Module

variable (p : ℕ) [NeZero p] [Fact p.Prime]

attribute [local instance] cyclo

theorem discr_bound (hp : 2 < p) :
    (discr (K p)).natAbs ≤ p ^ ((p-1)/2-1) := by
  have hprime := (Fact.out : p.Prime)
  have hd : (discr (K p)).natAbs^2 ∣ p^(p-2) := by
    have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
      (K p) (𝓞 (K p)) (L p) (𝓞 (L p))
    rw [quadratic p hp, IsCyclotomicExtension.Rat.discr_prime p (L p)] at h
    have h1 : (discr (K p)).natAbs^2 ∣
        ((-1 : ℤ)^((p-1)/2) * (p:ℤ)^(p-2)).natAbs := h.symm ▸ dvd_mul_left _ _
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,
      one_pow,one_mul,Int.natAbs_natCast] at h1
    exact h1
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hprime).mp
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd)
  rw [hj,← pow_mul] at hd
  have hle := (Nat.pow_dvd_pow_iff_le_right hprime.one_lt).mp hd
  rw [hj]
  obtain ⟨k,hk⟩ := hprime.odd_of_ne_two hp.ne'
  exact Nat.pow_le_pow_right hprime.pos (by omega)

/-- An integral upper bound for the square root suffices for these five fields. -/
theorem classNumber_of_bound (hp : 2 < p) (D M : ℕ)
    (hD : p^((p-1)/2-1) ≤ D^2)
    (hM : (((p-1)/2).factorial : ℝ) / (((p-1)/2 : ℕ) : ℝ)^((p-1)/2) * D < M)
    (principal : ∀ (P : Ideal (𝓞 (K p))) [P.IsMaximal],
      1 < P.absNorm → P.absNorm < M → Submodule.IsPrincipal P) :
    classNumber (K p) = 1 := by
  have h : |(discr (K p) : ℝ)| ≤ (D : ℝ)^2 := by
    exact_mod_cast (show |discr (K p)| ≤ (D:ℤ)^2 by
      simpa using (Int.ofNat_le.mpr ((discr_bound p hp).trans hD)))
  have hs := Real.sqrt_le_iff.mpr ⟨(by positivity : 0 ≤ (D:ℝ)), h⟩
  apply classNumber_eq_one_iff.mpr
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hi hI
  have : (I : Ideal (𝓞 (K p))).IsMaximal := hi.isMaximal (nonZeroDivisors.coe_ne_zero I)
  apply principal
  · obtain ⟨q,n,hn,_,hq,hN⟩ := exists_prime_and_absNorm_eq_pow (I : Ideal (𝓞 (K p)))
    rw [hN]
    exact one_lt_pow₀ hq.one_lt hn.ne'
  · rw [IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, one_mul, degree p hp] at hI
    exact_mod_cast (hI.trans_lt (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hs (by positivity)) hM))

private theorem upstairs (Q : Ideal (𝓞 (L p))) [Q.IsMaximal] :
    (p : 𝓞 (L p)) ∈ Q ∨ p ∣ Q.absNorm - 1 := by
  let hξ := primitive p
  let f := Ideal.Quotient.mk Q
  by_cases he : f hξ.toInteger = 1
  · exact .inl (Q.mem_of_dvd hξ.toInteger_sub_one_dvd_prime'
      ((Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp he))
  obtain ⟨q,n,hn,_,hq,hN⟩ := exists_prime_and_absNorm_eq_pow Q
  have hpos : 1 < Q.absNorm := hN.symm ▸ one_lt_pow₀ hq.one_lt hn.ne'
  have hcard : Nat.card (𝓞 (L p) ⧸ Q) = Q.absNorm := by
    rw [absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 (L p) ⧸ Q) :=
    (Nat.card_pos_iff.mp (hcard.symm ▸ (zero_lt_one.trans hpos))).2
  let := Fintype.ofFinite (𝓞 (L p) ⧸ Q)
  let := Ideal.Quotient.field Q
  have hpw : f hξ.toInteger ^ p = 1 := by
    rw [← map_pow,hξ.toInteger_isPrimitiveRoot.pow_eq_one,map_one]
  have ho := orderOf_eq_prime hpw he
  have hpr : IsPrimitiveRoot (f hξ.toInteger) p := by
    simpa only [ho] using IsPrimitiveRoot.orderOf (f hξ.toInteger)
  right
  apply (hpr.pow_eq_one_iff_dvd _).mp
  rw [← hcard,Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one _ (hpr.ne_zero (NeZero.ne p))

theorem norm_residue (hp : 2 < p) (P : Ideal (𝓞 (K p))) [P.IsMaximal] :
    (p : 𝓞 (K p)) ∈ P ∨ p ∣ P.absNorm - 1 ∨ p ∣ P.absNorm + 1 := by
  obtain ⟨Q,hQ,hQP⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (L p)) P
  have hbelow := (liesOver_iff _ _).mp hQP
  obtain ⟨q,n,hn,_,hq,hN⟩ := exists_prime_and_absNorm_eq_pow P
  have hlo : 1 < P.absNorm := hN.symm ▸ one_lt_pow₀ hq.one_lt hn.ne'
  rcases upstairs p Q with hm|hd
  · left
    rw [hbelow,Ideal.mem_under,map_natCast]
    exact hm
  have hq : Q.absNorm ∣ P.absNorm^2 := by
    have hmap : P.map (algebraMap (𝓞 (K p)) (𝓞 (L p))) ≤ Q :=
      Ideal.map_le_iff_le_comap.mpr hbelow.le
    have hdiv := absNorm_dvd_absNorm_of_le hmap
    rwa [absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 (K p)) (K p)
      (𝓞 (L p)) (L p), quadratic p hp] at hdiv
  rw [← absNorm_pow_inertiaDeg P Q] at hq hd
  have hle := (Nat.pow_dvd_pow_iff_le_right hlo).mp hq
  have hpos := Ideal.inertiaDeg_pos Q (𝓞 (K p))
  right
  rcases (by omega : Q.inertiaDeg (𝓞 (K p)) = 1 ∨ Q.inertiaDeg (𝓞 (K p)) = 2) with h|h
  · rw [h,pow_one] at hd
    exact .inl hd
  · rw [h] at hd
    have he : P.absNorm ^ 2 - 1 = (P.absNorm - 1) * (P.absNorm + 1) := by
      have h1 : 1 ≤ P.absNorm ^ 2 := by nlinarith
      zify [h1,hlo.le]
      ring
    rw [he] at hd
    exact (Fact.out : p.Prime).dvd_mul.mp hd

end CyclotomicForms.SquareField
