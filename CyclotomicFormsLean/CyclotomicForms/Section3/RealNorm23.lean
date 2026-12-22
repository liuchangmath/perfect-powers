import CyclotomicForms.Section3.Square23
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-!
# Descent through the maximal real subfield for index 23

Push the square ideal of the normalized factor down by the relative ideal norm.
In the real subfield an odd class number yields a square up to a unit, and the unit
must be totally positive. This avoids any class-number hypothesis on the CM field.
-/

namespace CyclotomicForms.Section3

open NumberField NumberField.IsCMField RealDescent23
open scoped ComplexConjugate

namespace RealNorm23

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
local notation "F" => maximalRealSubfield K
local notation "R" => 𝓞 (maximalRealSubfield K)

/-- In a CM field the relative norm is multiplication by the complex conjugate. -/
theorem norm_eq_mul_conj (a : 𝓞 K) :
    algebraMap R K (Algebra.intNorm R (𝓞 K) a) = (a : K) * complexConj K a := by
  classical
  have hc : Nat.card (K ≃ₐ[F] K) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
  have hn := (complexConj_ne_one K).symm
  have he : ({1, complexConj K} : Finset (K ≃ₐ[F] K)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hc, Finset.card_pair hn]
  rw [IsScalarTower.algebraMap_apply R F K, Algebra.algebraMap_intNorm (L := K),
    Algebra.norm_eq_prod_automorphisms, ← he, Finset.prod_pair hn]
  rfl

private theorem coe_fixed (b : R) :
    complexConj K (algebraMap R K b) = algebraMap R K b := by
  rw [IsScalarTower.algebraMap_apply R F K]
  exact complexConj_apply_eq_self K _

/-- Positivity of the unit in the power extraction follows at every embedding
from the strict positivity of the squared complex magnitude. -/
theorem unit_pos {a : 𝓞 K} (ha : a ≠ 0) {u : Rˣ} {b : R}
    (he : Algebra.intNorm R (𝓞 K) a = (u : R) * b ^ 2) (σ : K →+* ℂ) :
    0 < (σ (algebraMap R K (u : R))).re := by
  have hn : (a : K) ≠ 0 := fun h ↦ ha (RingOfIntegers.ext h)
  have hp := norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hn)
  have hz : conj (σ (algebraMap R K b)) = σ (algebraMap R K b) := by
    rw [← complexEmbedding_complexConj K, coe_fixed]
  have he' := norm_eq_mul_conj a
  rw [he, map_mul, map_pow] at he'
  have ht := congrArg σ he'
  rw [map_mul, map_pow, map_mul, complexEmbedding_complexConj K, Complex.mul_conj'] at ht
  have hb : σ (algebraMap R K b) ^ 2 = (‖σ (algebraMap R K b)‖ : ℂ) ^ 2 := by
    rw [← Complex.mul_conj', hz, sq]
  rw [hb, ← Complex.ofReal_pow, ← Complex.ofReal_pow] at ht
  have hr := congrArg Complex.re ht
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.ofReal_re] at hr
  exact pos_of_mul_pos_left (hr.symm ▸ sq_pos_of_pos hp) (sq_nonneg _)

/-- A principal square ideal over K has a square relative norm under these
two arithmetic hypotheses over the maximal real subfield. -/
theorem square_norm (hc : Odd (classNumber F))
    (hu : ∀ u : Rˣ, (∀ σ : K →+* ℂ, 0 < (σ (algebraMap R K (u : R))).re) → IsSquare u)
    {a : 𝓞 K} {I : Ideal (𝓞 K)} (hi : Ideal.span ({a} : Set (𝓞 K)) = I^2) :
    IsSquare (a * conjugation K a) := by
  by_cases ha : a = 0
  · rw [ha, zero_mul]
    exact IsSquare.zero
  have hI := congrArg (Ideal.relNorm R) hi
  rw [Ideal.relNorm_singleton, map_pow] at hI
  obtain ⟨u,b,he⟩ := unit_mul_pow_of_ideal_power hI (Nat.coprime_two_left.mpr hc)
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp (hu u (unit_pos ha he))
  have hn : IsSquare (Algebra.intNorm R (𝓞 K) a) := by
    rw [he, hv, Units.val_pow_eq_pow_val, ← mul_pow]
    exact (isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩
  have he' : a * conjugation K a = algebraMap R (𝓞 K) (Algebra.intNorm R (𝓞 K) a) := by
    apply RingOfIntegers.ext
    change algebraMap (𝓞 K) K _ = algebraMap (𝓞 K) K _
    rw [map_mul, ← IsScalarTower.algebraMap_apply, norm_eq_mul_conj]
    rfl
  rw [he']
  exact IsSquare.map _ hn

variable {x y z : ℤ} {ε ℓ g : ℕ}

private theorem local_pair {S : Type*} [CommRing S] {a b x y r s : S}
    (hrs : r * s = 1) (ha : a * (1-r)^ε = x + y*r) (hb : b * (1-s)^ε = x + y*s)
    (hs : IsSquare (a*b)) :
    IsSquare ((x^2 + (r+s)*x*y + y^2) * (2-(r+s))^ε) := by
  have he : x^2 + (r+s)*x*y + y^2 = (x + y*r) * (x + y*s) := by
    linear_combination -y^2 * hrs
  have ht : 2-(r+s) = (1-r)*(1-s) := by linear_combination -hrs
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp hs
  refine (isSquare_iff_exists_sq _).mpr ⟨v * (2-(r+s))^ε, ?_⟩
  rw [he, ← ha, ← hb, mul_mul_mul_comm a, hv, ← mul_pow, ← ht]
  ring

variable [IsCyclotomicExtension {23} ℚ K] {ξ : K}

/-- A square norm yields all eleven residue tests, including any zero numerator. -/
theorem test_of_square (hξ : IsPrimitiveRoot ξ 23) {a : 𝓞 K}
    (he : a * (1-hξ.toInteger)^ε = (x : 𝓞 K) + y * hξ.toInteger)
    (hs : IsSquare (a * conjugation K a)) [Fact ℓ.Prime]
    (hg : IsPrimitiveRoot (g : ZMod ℓ) 23) : Characters23.RealSquares ℓ g x y ε := by
  have hd : 23 ∣ ℓ - 1 := (hg.pow_eq_one_iff_dvd _).mp
    (ZMod.pow_card_sub_one_eq_one (hg.ne_zero (by decide)))
  intro i hl hr
  have hi := hg.pow_of_coprime i ((Nat.coprime_comm).mp
    (((by decide : Nat.Prime 23).coprime_iff_not_dvd).mpr
      fun hd ↦ (by omega : i < 23).not_ge (Nat.le_of_dvd hl hd)))
  obtain ⟨f,hf⟩ := exists_split_evaluation hξ hd hi
  have hp : (g : ZMod ℓ)^i * (g : ZMod ℓ)^(23-i) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le (by omega), hg.pow_eq_one]
  have hc : f (conjugation K hξ.toInteger) = (g : ZMod ℓ)^(23-i) := by
    apply mul_left_cancel₀ (hi.ne_zero (by decide))
    rw [conj_root hξ, map_pow, hf, ← pow_succ', hi.pow_eq_one, hp]
  have h₁ := congrArg f he
  have h₂ := congrArg f (congrArg (conjugation K) he)
  simp only [map_add, map_intCast, map_mul, map_pow, map_sub, map_one, hf, hc] at h₁ h₂
  have hm := IsSquare.map f hs
  rw [map_mul] at hm
  exact local_pair hp h₁ h₂ hm

/-- The first normalized factor supplies the required ideal square. -/
theorem local_tests (hξ : IsPrimitiveRoot ξ 23) (hc : Odd (classNumber F))
    (hu : ∀ u : Rˣ, (∀ σ : K →+* ℂ, 0 < (σ (algebraMap R K (u : R))).re) → IsSquare u)
    (hs : IsSolution 23 x y z ε 2) [Fact ℓ.Prime] (hg : IsPrimitiveRoot (g : ZMod ℓ) 23) :
    Characters23.RealSquares ℓ g x y ε := by
  obtain ⟨a,ha,_,_,_,hI⟩ := hs.cyclotomic_splitting hξ.toInteger_isPrimitiveRoot
  let i : Fin (23-1) := ⟨0,by decide⟩
  obtain ⟨I,hI'⟩ := hI i
  exact test_of_square hξ (by simpa only [Splitting.root,i,Nat.zero_add,pow_one] using ha i)
    (square_norm hc hu hI') hg

end RealNorm23

/-- All totally positive units of the real subfield are squares, expressed
using restrictions of the embeddings of the full field. -/
def PositiveUnitsSquare23 : Prop :=
  ∀ {u : (𝓞 (maximalRealSubfield Field23))ˣ},
    (∀ σ : Field23 →+* ℂ, 0 < (σ (algebraMap (𝓞 (maximalRealSubfield Field23)) Field23
      (u : 𝓞 (maximalRealSubfield Field23)))).re) → IsSquare u

variable {x y z : ℤ} {ε ℓ g : ℕ}

theorem real_squares_of_real_classNumber
    (hc : Odd (classNumber (maximalRealSubfield Field23))) (hu : PositiveUnitsSquare23)
    (hs : IsSolution 23 x y z ε 2) [Fact ℓ.Prime] (hg : IsPrimitiveRoot (g : ZMod ℓ) 23) :
    Characters23.RealSquares ℓ g x y ε := by
  have : IsCyclotomicExtension {23} ℚ Field23 := CyclotomicField.isCyclotomicExtension 23 ℚ
  have : IsCMField Field23 := IsCyclotomicExtension.Rat.isCMField Field23 (S := {23})
    ⟨23,Set.mem_singleton _,by decide⟩
  exact RealNorm23.local_tests (IsCyclotomicExtension.zeta_spec 23 ℚ Field23)
    hc (fun _ h ↦ hu h) hs hg

/-- The square at index 23 follows from the two real-subfield hypotheses.
No parity condition on the class number of the full cyclotomic field is required. -/
theorem square23_of_real_classNumber (hc : Odd (classNumber (maximalRealSubfield Field23)))
    (hu : PositiveUnitsSquare23) (hs : IsSolution 23 x y z ε 2) : IsTrivialSolution x y z ε 2 := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨X,Y,hXY,_,_,_,hy,_⟩ := hs.normalization hn
  apply Characters23.impossible hy hXY.y_ne_zero (square_23_small hXY hy)
  intro ℓ g hg
  have : Fact (Nat.Prime ℓ) := ⟨(Characters23.prime_root hg).1⟩
  exact Characters23.slope_dvd hg hs.hε
    (real_squares_of_real_classNumber hc hu hXY (Characters23.prime_root hg).2)

end CyclotomicForms.Section3
