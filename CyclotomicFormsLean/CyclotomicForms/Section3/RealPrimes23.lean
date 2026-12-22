import CyclotomicForms.Section3.RealSize23

/-! Norms of prime ideals in the maximal real subfield. Lift a prime to the
full cyclotomic field. Its residue degree over the real field is at most two. -/
namespace CyclotomicForms.Section3.RealSize23
open NumberField Ideal Module
local notation "K" => Field23
local notation "F" => maximalRealSubfield Field23

private theorem upstairs (Q : Ideal (𝓞 K)) [Q.IsMaximal] :
    ((23 : ℕ) : 𝓞 K) ∈ Q ∨ 23 ∣ Q.absNorm - 1 := by
  have : IsCyclotomicExtension {23} ℚ K := CyclotomicField.isCyclotomicExtension 23 ℚ
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  let ξ := IsCyclotomicExtension.zeta 23 ℚ K
  have hξ : IsPrimitiveRoot ξ 23 := IsCyclotomicExtension.zeta_spec 23 ℚ K
  let f := Ideal.Quotient.mk Q
  by_cases he : f hξ.toInteger = 1
  · exact .inl (Q.mem_of_dvd hξ.toInteger_sub_one_dvd_prime'
      ((Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp he))
  obtain ⟨p,n,hn,_,hp,hN⟩ := exists_prime_and_absNorm_eq_pow Q
  have hpos : 1 < Q.absNorm := hN.symm ▸ one_lt_pow₀ hp.one_lt hn.ne'
  have hcard : Nat.card (𝓞 K ⧸ Q) = Q.absNorm := by
    rw [absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 K ⧸ Q) := (Nat.card_pos_iff.mp (hcard.symm ▸ (zero_lt_one.trans hpos))).2
  let := Fintype.ofFinite (𝓞 K ⧸ Q)
  let := Ideal.Quotient.field Q
  have hpw : f hξ.toInteger ^ 23 = 1 := by
    rw [← map_pow, hξ.toInteger_isPrimitiveRoot.pow_eq_one, map_one]
  have ho := orderOf_eq_prime hpw he
  have hpr : IsPrimitiveRoot (f hξ.toInteger) 23 := by
    simpa only [ho] using IsPrimitiveRoot.orderOf (f hξ.toInteger)
  right
  apply (hpr.pow_eq_one_iff_dvd _).mp
  rw [← hcard, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one _ (hpr.ne_zero (by decide))

theorem norm_residue (P : Ideal (𝓞 F)) [P.IsMaximal] :
    23 ∣ P.absNorm ∨ 23 ∣ P.absNorm - 1 ∨ 23 ∣ P.absNorm + 1 := by
  obtain ⟨Q,hQ,hQP⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) P
  have hbelow := (liesOver_iff _ _).mp hQP
  obtain ⟨p,n,hn,hpP,hp,hN⟩ := exists_prime_and_absNorm_eq_pow P
  have hlo : 1 < P.absNorm := hN.symm ▸ one_lt_pow₀ hp.one_lt hn.ne'
  rcases upstairs Q with hm|hd
  · left
    have h23 : ((23:ℕ) : 𝓞 F) ∈ P := by
      rw [hbelow, Ideal.mem_under, map_natCast]
      exact hm
    have hc : CharP (𝓞 F ⧸ P) 23 := by
      apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 23)).mpr
      rwa [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    apply (CharP.cast_eq_zero_iff (𝓞 F ⧸ P) 23 _).mp
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact P.absNorm_mem
  have hq : Q.absNorm ∣ P.absNorm^2 := by
    have hmap : P.map (algebraMap (𝓞 F) (𝓞 K)) ≤ Q :=
      Ideal.map_le_iff_le_comap.mpr hbelow.le
    have hdiv := absNorm_dvd_absNorm_of_le hmap
    rwa [absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, quadratic] at hdiv
  rw [← absNorm_pow_inertiaDeg P Q] at hq hd
  have hle := (Nat.pow_dvd_pow_iff_le_right hlo).mp hq
  have hpos := Ideal.inertiaDeg_pos Q (𝓞 F)
  right
  rcases (by omega : Q.inertiaDeg (𝓞 F) = 1 ∨ Q.inertiaDeg (𝓞 F) = 2) with h|h
  · rw [h,pow_one] at hd
    exact .inl hd
  · rw [h] at hd
    have he : P.absNorm ^ 2 - 1 = (P.absNorm - 1) * (P.absNorm + 1) := by
      have h1 : 1 ≤ P.absNorm ^ 2 := by nlinarith
      zify [h1,hlo.le]
      ring
    rw [he] at hd
    exact (by decide : Nat.Prime 23).dvd_mul.mp hd

theorem tiny_norm (P : Ideal (𝓞 F)) [P.IsMaximal] :
    P.absNorm = 23 ∨ 45 ≤ P.absNorm := by
  obtain ⟨p,n,hn,_,hp,hN⟩ := exists_prime_and_absNorm_eq_pow P
  have hlo : 1 < P.absNorm := hN.symm ▸ one_lt_pow₀ hp.one_lt hn.ne'
  have hu (l : ℕ) (hl : l.Prime) (hf : l ∣ P.absNorm) : l = p :=
    (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow (hN ▸ hf))
  have h := norm_residue P
  have h22 : P.absNorm ≠ 22 := by
    intro he
    have := hu 2 (by decide) (by rw [he]; decide)
    have := hu 11 (by decide) (by rw [he]; decide)
    omega
  have h24 : P.absNorm ≠ 24 := by
    intro he
    have := hu 2 (by decide) (by rw [he]; decide)
    have := hu 3 (by decide) (by rw [he]; decide)
    omega
  omega

end CyclotomicForms.Section3.RealSize23
