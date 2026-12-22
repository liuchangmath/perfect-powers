import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.IntegralDomain

/-!
# The ideal-theoretic step of Lemma 1.2

The inputs are pairwise coprimality of the normalized factors and their product.
Power extraction takes place in the monoid of ideals. Only the last step,
returning to elements, requires a hypothesis on the class number.
-/

namespace CyclotomicForms

variable {R ι : Type*} [CommRing R] [IsDedekindDomain R] [Fintype ι]
variable {a : ι → R} {z : R} {n : ℕ}

/-- Each principal ideal in a pairwise coprime product equal to z^n is an n-th
power of an integral ideal. The root need not be principal at this stage. -/
theorem ideal_power_of_pairwise (hc : Pairwise (fun i j ↦ IsCoprime (a i) (a j)))
    (hprod : (∏ i, a i) = z ^ n) (i : ι) :
    ∃ I : Ideal R, Ideal.span ({a i} : Set R) = I ^ n := by
  have hI : (∏ j, Ideal.span ({a j} : Set R)) = Ideal.span ({z} : Set R) ^ n := by
    rw [Ideal.prod_span_singleton, hprod, Ideal.span_singleton_pow]
  refine Finset.exists_eq_pow_of_mul_eq_pow_of_coprime ?_ hI i (Finset.mem_univ i)
  intro j _ k _ hjk
  exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (hc hjk)

/-- When n is coprime to the class number, the ideal root is principal. Its
generator gives an n-th root of the original element up to a unit. -/
theorem unit_mul_pow_of_ideal_power [Fintype (ClassGroup R)] {x : R} {I : Ideal R}
    (hI : Ideal.span ({x} : Set R) = I ^ n)
    (hn : n.Coprime (Fintype.card (ClassGroup R))) :
    ∃ (u : Rˣ) (β : R), x = (u : R) * β ^ n := by
  have hpow : (I ^ n).IsPrincipal := by
    rw [← hI]
    exact ⟨x, rfl⟩
  have hpr := Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime hn hpow
  obtain ⟨β, hβ⟩ := (Submodule.isPrincipal_iff I).mp hpr
  have he : Ideal.span ({x} : Set R) = Ideal.span ({β ^ n} : Set R) := by
    rw [hI, ← Ideal.span_singleton_pow]
    exact congrArg (fun J : Ideal R ↦ J ^ n) hβ
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he.symm
  exact ⟨u, β, hu.symm.trans (mul_comm _ _)⟩

/-- The final assertion of Lemma 1.2, for any of the conjugate factors. -/
theorem unit_mul_pow_of_pairwise [Fintype (ClassGroup R)]
    (hc : Pairwise (fun i j ↦ IsCoprime (a i) (a j)))
    (hprod : (∏ i, a i) = z ^ n) (hn : n.Coprime (Fintype.card (ClassGroup R))) (i : ι) :
    ∃ (u : Rˣ) (β : R), a i = (u : R) * β ^ n := by
  obtain ⟨I, hI⟩ := ideal_power_of_pairwise hc hprod i
  exact unit_mul_pow_of_ideal_power hI hn

end CyclotomicForms
