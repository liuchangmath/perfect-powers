import CyclotomicForms.Squares.FieldOrbit
import CyclotomicForms.Section3.RealNorm23
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! # The ramified prime of a real prime cyclotomic field -/

noncomputable section
namespace CyclotomicForms.SquareField
open NumberField NumberField.IsCMField Ideal

variable (p : ℕ) [NeZero p]

attribute [local instance] cyclo

theorem norm_root_sub_one (hp : 2 < p) :
    Algebra.intNorm (𝓞 (K p)) (𝓞 (L p)) ((primitive p).toInteger - 1) = 2 - t p hp := by
  let := cm p hp
  apply injective p
  rw [Section3.RealNorm23.norm_eq_mul_conj,map_sub,map_ofNat,t_eq]
  change (root p - 1) * complexConj (L p) (root p - 1) = _
  rw [map_sub,map_one,conjugate_root]
  linear_combination mul_inv_cancel₀ ((primitive p).ne_zero (NeZero.ne _))

variable [Fact p.Prime]

theorem norm_pi (hp : 2 < p) : Algebra.norm ℤ (2 - t p hp) = (p : ℤ) := by
  rw [← norm_root_sub_one, ← Algebra.intNorm_eq_norm, Algebra.intNorm_intNorm,
    Algebra.intNorm_eq_norm]
  exact (primitive p).norm_toInteger_sub_one_of_prime_ne_two' hp.ne'

theorem prime_pi (hp : 2 < p) : Prime (2 - t p hp) := by
  apply Ideal.prime_of_irreducible_absNorm_span
  · rw [← Algebra.norm_ne_zero_iff (R := ℤ),norm_pi]
    exact_mod_cast (NeZero.ne p)
  · rw [Ideal.absNorm_span_singleton,norm_pi,Int.natAbs_natCast]
    exact (Nat.prime_iff.mp (Fact.out : p.Prime)).irreducible

theorem associated_pi (hp : 2 < p) :
    Associated (p : 𝓞 (K p)) ((2 - t p hp)^((p-1)/2)) := by
  let := cm p hp
  have h := (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p
    (primitive p)).map (Algebra.intNorm (𝓞 (K p)) (𝓞 (L p)))
  have hn : Algebra.intNorm (𝓞 (K p)) (𝓞 (L p)) (p : 𝓞 (L p)) = (p : 𝓞 (K p))^2 := by
    apply injective p
    rw [Section3.RealNorm23.norm_eq_mul_conj,map_pow,map_natCast]
    simp [sq]
  have hd : (p-1)/2*2 = p-1 := by
    obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp.ne'
    omega
  rw [hn,map_pow,norm_root_sub_one p hp,← hd, pow_mul] at h
  have he := Ideal.span_singleton_eq_span_singleton.mpr h
  rw [← Ideal.span_singleton_pow _ 2,← Ideal.span_singleton_pow _ 2] at he
  apply Ideal.span_singleton_eq_span_singleton.mp
  apply le_antisymm <;> rw [← Ideal.dvd_iff_le,
    ← UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0), he]

theorem conjugate_pi (hp : 2 < p) (i : ℕ) (hi : i.Coprime p) :
    Associated (2 - t p hp) (2 - σ p i hi (t p hp)) := by
  have h := (associated_pi p hp).map (σ p i hi)
  rw [map_natCast,map_pow,map_sub,map_ofNat] at h
  have hd : (p-1)/2 ≠ 0 := by omega
  have he := Ideal.span_singleton_eq_span_singleton.mpr ((associated_pi p hp).symm.trans h)
  rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow] at he
  apply Ideal.span_singleton_eq_span_singleton.mp
  apply le_antisymm <;> rw [← Ideal.dvd_iff_le,
    ← UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hd, he]

theorem principal_of_pi (hp : 2 < p) (P : Ideal (𝓞 (K p))) [P.IsPrime]
    (h : (p : 𝓞 (K p)) ∈ P) : Submodule.IsPrincipal P := by
  have hpow : (2 - t p hp)^((p-1)/2) ∈ P := P.mem_of_dvd (associated_pi p hp).dvd h
  have hm : (2 - t p hp) ∈ P := (show P.IsPrime from inferInstance).mem_of_pow_mem _ hpow
  have hmax : (Ideal.span {2 - t p hp}).IsMaximal :=
    ((Ideal.span_singleton_prime (prime_pi p hp).ne_zero).mpr (prime_pi p hp)).isMaximal
      (by rw [ne_eq,Ideal.span_singleton_eq_bot]; exact (prime_pi p hp).ne_zero)
  have he := hmax.eq_of_le (show P.IsPrime from inferInstance).ne_top
    ((Ideal.span_singleton_le_iff_mem P).mpr hm)
  rw [← he]
  infer_instance

end CyclotomicForms.SquareField
