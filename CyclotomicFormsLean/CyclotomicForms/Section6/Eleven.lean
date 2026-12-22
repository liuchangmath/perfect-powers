import CyclotomicForms.Section6.Classes
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The class number of the eleventh cyclotomic field

The Minkowski bound is below 60. At a prime with nontrivial image of ξ,
the norm must be a prime power congruent to 1 modulo 11, hence 23. Choose
a primitive eleventh root reducing to 4. The two divisibilities below
then show that 1 + ξ + ξ³ generates the prime ideal.
-/

namespace CyclotomicForms

open NumberField Ideal Polynomial
open scoped nonZeroDivisors Real

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {11} ℚ K]

theorem minkowski_eleven_lt :
    (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
      Real.sqrt |(discr K : ℝ)|) < 60 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [IsCyclotomicExtension.Rat.discr_prime 11 K,
    IsCyclotomicExtension.Rat.finrank 11 K,
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 11,
    Nat.totient_prime (by decide : Nat.Prime 11)]
  norm_num [show Nat.factorial 10 = 3628800 by rfl]
  have hs : Real.sqrt 2357947691 < 48560 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  calc
    _ ≤ (4 / (3.14 : ℝ)) ^ 5 * (567 / 1562500 * 48560) := by
      gcongr
      exact Real.pi_gt_d2.le
    _ < _ := by norm_num

namespace Eleven

/-- A pair of polynomial identities modulo the eleventh cyclotomic polynomial. -/
theorem generator_dvd {R : Type*} [CommRing R] [IsDomain R] {u : R}
    (hu : IsPrimitiveRoot u 11) :
    (1 + u + u ^ 3) ∣ (23 : R) ∧ (1 + u + u ^ 3) ∣ (u - 4) := by
  have h := hu.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero] at h
  constructor
  · refine ⟨-2 - 14*u - 17*u^2 - 12*u^3 - 5*u^4 - 9*u^5 - 10*u^6 -
      16*u^7 - 6*u^8 - 15*u^9, ?_⟩
    linear_combination (25 - 9*u + 15*u^2) * h
  · refine ⟨1 + 3*u + 3*u^2 + 2*u^3 + u^4 + 2*u^5 + 2*u^6 + 3*u^7 + u^8 + 3*u^9, ?_⟩
    linear_combination (-5 + 2*u - 3*u^2) * h

/-- The only prime power strictly between 1 and 60 congruent to 1 modulo 11. -/
theorem norm_eq_23 {N r e : ℕ} (hr : r.Prime) (he : N = r ^ e)
    (hlo : 1 < N) (hhi : N < 60) (hd : 11 ∣ N - 1) : N = 23 := by
  have hu (l : ℕ) (hl : l.Prime) (hf : l ∣ N) : l = r :=
    (Nat.prime_dvd_prime_iff_eq hl hr).mp (hl.dvd_of_dvd_pow (he ▸ hf))
  have h : N = 12 ∨ N = 23 ∨ N = 34 ∨ N = 45 ∨ N = 56 := by omega
  rcases h with h | h | h | h | h
  · have := hu 2 (by decide) (by rw [h]; decide)
    have := hu 3 (by decide) (by rw [h]; decide)
    omega
  · exact h
  · have := hu 2 (by decide) (by rw [h]; decide)
    have := hu 17 (by decide) (by rw [h]; decide)
    omega
  · have := hu 3 (by decide) (by rw [h]; decide)
    have := hu 5 (by decide) (by rw [h]; decide)
    omega
  · have := hu 2 (by decide) (by rw [h]; decide)
    have := hu 7 (by decide) (by rw [h]; decide)
    omega

private theorem mod23 :
    (4 : ZMod 23) ^ 11 = 1 ∧ (4 : ZMod 23) ≠ 1 ∧ (1 + 4 + 4 ^ 3 : ZMod 23) = 0 := by
  decide

variable {K} {ζ : K} {I : Ideal (𝓞 K)} [I.IsMaximal]

theorem principal_of_generator (hζ : IsPrimitiveRoot ζ 11) {p : ℕ} (hp : p.Prime)
    (g : 𝓞 K) (c : ℤ) (hg : g ∈ I) (hgp : g ∣ p) (hgc : g ∣ hζ.toInteger - c) :
    Submodule.IsPrincipal I := by
  have : CharP (𝓞 K ⧸ I) p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact I.mem_of_dvd hgp hg
  refine (Submodule.isPrincipal_iff I).mpr ⟨g, ?_⟩
  change I = Ideal.span {g}
  apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem I).mpr hg)
  intro x hx
  obtain ⟨P, hP⟩ := hζ.integralPowerBasis.exists_eq_aeval' x
  rw [hζ.integralPowerBasis_gen] at hP
  have hd : g ∣ x - (P.eval c : ℤ) := by
    apply hgc.trans
    have he := sub_dvd_eval_sub hζ.toInteger (algebraMap ℤ (𝓞 K) c)
      (P.map (algebraMap ℤ (𝓞 K)))
    rw [eval_map_algebraMap, eval_map, eval₂_at_apply] at he
    rw [hP]
    exact he
  have hm : ((P.eval c : ℤ) : 𝓞 K) ∈ I := by
    simpa only [sub_sub_cancel] using I.sub_mem hx (I.mem_of_dvd hd hg)
  have hdiv : (p : ℤ) ∣ P.eval c := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_intCast] at hm
    exact (CharP.intCast_eq_zero_iff _ p _).mp hm
  have hdiv' : (p : 𝓞 K) ∣ ((P.eval c : ℤ) : 𝓞 K) := by
    simpa only [Int.cast_natCast] using Int.cast_dvd_cast (α := 𝓞 K) _ _ hdiv
  rw [Ideal.mem_span_singleton]
  simpa only [sub_add_cancel] using dvd_add hd (hgp.trans hdiv')

/-- Choose a conjugate of ζ whose image is 4 at this prime, and apply the
two polynomial identities. -/
theorem principal_of_norm_23 (hζ : IsPrimitiveRoot ζ 11)
    (hr : IsPrimitiveRoot (Ideal.Quotient.mk I hζ.toInteger) 11)
    (hn : I.absNorm = 23) : Submodule.IsPrincipal I := by
  have hp : Nat.Prime 23 := by decide
  have : Fact (Nat.Prime 23) := ⟨hp⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : CharP (𝓞 K ⧸ I) 23 := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem, ← hn]
    exact I.absNorm_mem
  let f := ZMod.castHom (dvd_refl 23) (𝓞 K ⧸ I)
  have hu : IsPrimitiveRoot (4 : ZMod 23) 11 := by
    have he : orderOf (4 : ZMod 23) = 11 := orderOf_eq_prime mod23.1 mod23.2.1
    exact he ▸ IsPrimitiveRoot.orderOf _
  have h4 : IsPrimitiveRoot (4 : 𝓞 K ⧸ I) 11 := by
    simpa only [map_ofNat] using hu.map_of_injective f.injective
  obtain ⟨i, _, hi, he⟩ := hr.isPrimitiveRoot_iff.mp h4
  let hα := hζ.pow_of_coprime i hi
  have hα' : hα.toInteger = hζ.toInteger ^ i := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [map_pow]
    rfl
  have hα4 : Ideal.Quotient.mk I hα.toInteger = 4 := by
    rw [hα', map_pow, he]
  obtain ⟨hd, hc⟩ := generator_dvd hα.toInteger_isPrimitiveRoot
  apply principal_of_generator hα hp (1 + hα.toInteger + hα.toInteger ^ 3) 4
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_add, map_one, map_pow, hα4]
    have h0 := congrArg f mod23.2.2
    simpa only [map_add, map_pow, map_one, map_ofNat, map_zero] using h0
  · exact_mod_cast hd
  · simpa using hc

theorem principal_of_norm_lt_60 (hζ : IsPrimitiveRoot ζ 11) (hn : I.absNorm < 60) :
    Submodule.IsPrincipal I := by
  have hp : Nat.Prime 11 := by decide
  have : Fact (Nat.Prime 11) := ⟨hp⟩
  let f := Ideal.Quotient.mk I
  by_cases he : f hζ.toInteger = 1
  · apply principal_of_generator hζ hp (hζ.toInteger - 1) 1
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
      exact he
    · exact hζ.toInteger_sub_one_dvd_prime'
    · simp
  obtain ⟨r, e, he', _, hr, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  have hpos : 1 < I.absNorm := hN.symm ▸ one_lt_pow₀ hr.one_lt he'.ne'
  have hcard : Nat.card (𝓞 K ⧸ I) = I.absNorm := by
    rw [absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 K ⧸ I) := (Nat.card_pos_iff.mp (hcard.symm ▸ (zero_lt_one.trans hpos))).2
  let := Fintype.ofFinite (𝓞 K ⧸ I)
  let := Ideal.Quotient.field I
  have hpw : f hζ.toInteger ^ 11 = 1 := by
    rw [← map_pow, hζ.toInteger_isPrimitiveRoot.pow_eq_one, map_one]
  have ho := orderOf_eq_prime hpw he
  have hpr : IsPrimitiveRoot (f hζ.toInteger) 11 := by
    simpa only [ho] using IsPrimitiveRoot.orderOf (f hζ.toInteger)
  have hd : 11 ∣ I.absNorm - 1 := by
    rw [← ho, orderOf_dvd_iff_pow_eq_one, ← hcard, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _ (hpr.ne_zero (by decide))
  exact principal_of_norm_23 hζ hpr (norm_eq_23 hr hN hpos hn hd)

end Eleven

theorem classNumber_eleven : classNumber K = 1 := by
  apply classNumber_eq_one_iff.mpr
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hp hI
  have : (I : Ideal (𝓞 K)).IsMaximal := hp.isMaximal (nonZeroDivisors.coe_ne_zero I)
  apply Eleven.principal_of_norm_lt_60 (IsCyclotomicExtension.zeta_spec 11 ℚ K)
  exact_mod_cast (hI.trans_lt (minkowski_eleven_lt K))

end CyclotomicForms
