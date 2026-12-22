import CyclotomicForms.Section1.Splitting
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Class numbers for the fifth and seventh cyclotomic fields (§6)

The fifth field uses the PID result in mathlib. For the seventh, the
Minkowski bound is less than 7. Any nontrivial finite quotient of the
ring of integers has at least 7 elements, using the order of the image of
the primitive root or, when that image is 1, the additive order of 1.
-/

namespace CyclotomicForms

open NumberField Ideal
open scoped nonZeroDivisors Real

variable (K : Type*) [Field K] [NumberField K]

theorem classNumber_five [IsCyclotomicExtension {5} ℚ K] : classNumber K = 1 :=
  classNumber_eq_one_iff.mpr (IsCyclotomicExtension.Rat.five_pid K)

/-- An ideal whose positive norm is less than p must be the unit ideal. -/
theorem eq_top_of_absNorm_lt_prime {p : ℕ} (hp : p.Prime) (ho : Odd p)
    {ξ : 𝓞 K} (hξ : IsPrimitiveRoot ξ p) {I : Ideal (𝓞 K)}
    (hpos : 0 < absNorm I) (hlt : absNorm I < p) : I = ⊤ := by
  rw [absNorm_apply, Submodule.cardQuot_apply] at hpos hlt
  have : Finite (𝓞 K ⧸ I) := (Nat.card_pos_iff.mp hpos).2
  let f := Ideal.Quotient.mk I
  have hξ' : f ξ = 1 := by
    have hd : orderOf (f ξ) ∣ p :=
      orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hξ.pow_eq_one, map_one])
    have he := ((Nat.dvd_prime hp).mp hd).resolve_right (ne_of_lt (orderOf_le_card.trans_lt hlt))
    simpa only [he, pow_one] using pow_orderOf_eq_one (f ξ)
  have hp' : (p : 𝓞 K ⧸ I) = 0 := by
    rw [← map_natCast f, ← cyclotomic_product_one hp ho hξ, map_prod]
    let i : Fin (p - 1) := ⟨0, by have := hp.two_le; omega⟩
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [map_sub, map_one, map_pow, hξ', one_pow, sub_self]
  have hd : addOrderOf (1 : 𝓞 K ⧸ I) ∣ p :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [nsmul_eq_mul, mul_one, hp'])
  have he := ((Nat.dvd_prime hp).mp hd).resolve_right (ne_of_lt (addOrderOf_le_card.trans_lt hlt))
  rw [Ideal.eq_top_iff_one, ← Ideal.Quotient.eq_zero_iff_mem, map_one]
  simpa only [he, one_smul] using addOrderOf_nsmul_eq_zero (1 : 𝓞 K ⧸ I)

theorem minkowski_seven_lt [IsCyclotomicExtension {7} ℚ K] :
    (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
      Real.sqrt |(discr K : ℝ)|) < 7 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  rw [IsCyclotomicExtension.Rat.discr_prime 7 K,
    IsCyclotomicExtension.Rat.finrank 7 K,
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 7,
    Nat.totient_prime Nat.prime_seven]
  norm_num [show Nat.factorial 6 = 720 by rfl]
  have hs : Real.sqrt 16807 < 130 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  calc
    _ ≤ (4 / (3 : ℝ)) ^ 3 * (5 / 324 * 130) := by
      gcongr
      · exact Real.pi_gt_three.le
    _ < _ := by norm_num

theorem classNumber_seven [IsCyclotomicExtension {7} ℚ K] : classNumber K = 1 := by
  apply classNumber_eq_one_iff.mpr
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le
  intro I hI
  have hlt : absNorm (I : Ideal (𝓞 K)) < 7 := by
    exact_mod_cast (hI.trans_lt (minkowski_seven_lt K))
  rw [eq_top_of_absNorm_lt_prime K Nat.prime_seven (by decide)
    (IsCyclotomicExtension.zeta_spec 7 ℚ K).toInteger_isPrimitiveRoot
    (absNorm_pos_of_nonZeroDivisors I) hlt]
  infer_instance

variable {K} {ε n : ℕ} {x y z : ℤ} {ζ : K}

theorem IsSolution.cyclotomic_factor_five [IsCyclotomicExtension {5} ℚ K]
    (h : IsSolution 5 x y z ε n) (hζ : IsPrimitiveRoot ζ 5) :
    ∃ (u : (𝓞 K)ˣ) (β : 𝓞 K), (x : 𝓞 K) + y * hζ.toInteger =
      ((u : 𝓞 K) * β ^ n) * (1 - hζ.toInteger) ^ ε := by
  apply h.cyclotomic_factor hζ.toInteger_isPrimitiveRoot
  change n.Coprime (classNumber K)
  rw [classNumber_five K]
  exact Nat.coprime_one_right _

theorem IsSolution.cyclotomic_factor_seven [IsCyclotomicExtension {7} ℚ K]
    (h : IsSolution 7 x y z ε n) (hζ : IsPrimitiveRoot ζ 7) :
    ∃ (u : (𝓞 K)ˣ) (β : 𝓞 K), (x : 𝓞 K) + y * hζ.toInteger =
      ((u : 𝓞 K) * β ^ n) * (1 - hζ.toInteger) ^ ε := by
  apply h.cyclotomic_factor hζ.toInteger_isPrimitiveRoot
  change n.Coprime (classNumber K)
  rw [classNumber_seven K]
  exact Nat.coprime_one_right _

end CyclotomicForms
