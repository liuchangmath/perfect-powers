import CyclotomicForms.Section6.Classes
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The class number of the fifteenth cyclotomic field

Minkowski's bound is below 8. In the residue field of a prime of norm N,
the primitive third and fifth roots each either collapse to 1 in their
own characteristic or force their order to divide N - 1.
-/
namespace CyclotomicForms.Section6

open NumberField Ideal

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {15} ℚ K]

theorem minkowski_fifteen_lt :
    (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
      Real.sqrt |(discr K : ℝ)|) < 8 := by
  have hd : discr K = 1265625 := by
    rw [IsCyclotomicExtension.Rat.discr 15 K]
    decide +kernel
  rw [hd,IsCyclotomicExtension.Rat.finrank 15 K,
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 15,
    show Nat.totient 15 = 8 by decide +kernel]
  norm_num [show Nat.factorial 8 = 40320 by rfl]
  calc
    _ ≤ (4 / (3.14 : ℝ)) ^ 4 * (354375 / 131072) := by
      gcongr
      exact Real.pi_gt_d2.le
    _ < _ := by norm_num

private theorem norm_or_pred_dvd {R : Type*} [CommRing R] [IsDomain R]
    {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : Nat.Prime p) {ξ : R} (hξ : IsPrimitiveRoot ξ p) (f : R →+* F) :
    p ∣ Fintype.card F ∨ p ∣ Fintype.card F - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hh : f ξ = 1
  · left
    have h0 := congrArg f (hξ.geom_sum_eq_zero hp.one_lt)
    have hp0 : (p:F) = 0 := by simpa [map_sum, hh] using h0
    have ho : addOrderOf (1:F) = p :=
      addOrderOf_eq_prime (by rw [nsmul_eq_mul,mul_one,hp0]) one_ne_zero
    rw [← ho,← Nat.card_eq_fintype_card]
    exact addOrderOf_dvd_natCard _
  · right
    have hw : (f ξ)^p = 1 := by rw [← map_pow,hξ.pow_eq_one,map_one]
    have hn : f ξ ≠ 0 := by
      rintro hz
      rw [hz,zero_pow hp.ne_zero] at hw
      exact zero_ne_one hw
    rw [← orderOf_eq_prime hw hh, orderOf_dvd_iff_pow_eq_one]
    exact FiniteField.pow_card_sub_one_eq_one _ hn

/-- A nonzero prime of the fifteenth cyclotomic field cannot have norm below 8. -/
theorem eight_le_norm_fifteen {I : Ideal (𝓞 K)} [I.IsMaximal] : 8 ≤ I.absNorm := by
  obtain ⟨r,e,he,_,hr,hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  have hpos : 1 < I.absNorm := hN.symm ▸ one_lt_pow₀ hr.one_lt he.ne'
  have hcard : Nat.card (𝓞 K ⧸ I) = I.absNorm := by
    rw [absNorm_apply,Submodule.cardQuot_apply]
  have : Finite (𝓞 K ⧸ I) := (Nat.card_pos_iff.mp (hcard.symm ▸ (zero_lt_one.trans hpos))).2
  let := Fintype.ofFinite (𝓞 K ⧸ I)
  let := Ideal.Quotient.field I
  have hζ := (IsCyclotomicExtension.zeta_spec 15 ℚ K).toInteger_isPrimitiveRoot
  have h3 := norm_or_pred_dvd (p := 3) (by decide)
    (hζ.pow (by decide) (show 15 = 5 * 3 by decide)) (Ideal.Quotient.mk I)
  have h5 := norm_or_pred_dvd (p := 5) (by decide)
    (hζ.pow (by decide) (show 15 = 3 * 5 by decide)) (Ideal.Quotient.mk I)
  rw [← Nat.card_eq_fintype_card,hcard] at h3 h5
  by_contra! hlt
  have h6 : I.absNorm = 6 := by omega
  have aux (l : ℕ) (hl : l.Prime) (hd : l ∣ 6) : l = r :=
    (Nat.prime_dvd_prime_iff_eq hl hr).mp
      (hl.dvd_of_dvd_pow (show l ∣ r^e by rw [← hN,h6]; exact hd))
  have := aux 2 (by decide) (by decide)
  have := aux 3 (by decide) (by decide)
  omega

theorem classNumber_fifteen : classNumber K = 1 := by
  apply classNumber_eq_one_iff.mpr
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hp hI
  have : (I : Ideal (𝓞 K)).IsMaximal := hp.isMaximal (nonZeroDivisors.coe_ne_zero I)
  have hlt : (I : Ideal (𝓞 K)).absNorm < 8 := by
    exact_mod_cast (hI.trans_lt (minkowski_fifteen_lt K))
  exact ((eight_le_norm_fifteen K).not_gt hlt).elim

end CyclotomicForms.Section6
