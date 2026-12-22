import CyclotomicForms.Section1.CyclotomicProduct
import CyclotomicForms.Section1.IdealPowers
import CyclotomicForms.Section1.Normalized

/-!
# The splitting lemma of Section 1

The base ring can be any characteristic-zero Dedekind domain containing
a primitive p-th root, in particular the ring of cyclotomic integers.
The normalized factors are specified by multiplication, so inverting
the ramified factor inside the ring of integers is not required.
-/
namespace CyclotomicForms

open Splitting

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
  {p ε n : ℕ} {x y z : ℤ} {ζ : R}

theorem IsSolution.cyclotomic_splitting (h : IsSolution p x y z ε n)
    (hζ : IsPrimitiveRoot ζ p) :
    ∃ a : Fin (p-1) → R, Normalized ζ x y ε a ∧ (∏ i, a i) = (z:R)^n ∧
      Pairwise (fun i j ↦ IsCoprime (a i) (a j)) ∧
      Pairwise (fun i j ↦ IsCoprime (Ideal.span ({a i} : Set R)) (Ideal.span ({a j} : Set R))) ∧
      ∀ i, ∃ I : Ideal R, Ideal.span ({a i} : Set R) = I ^ n := by
  have hm := cyclotomic_product_one h.hp h.hodd hζ
  obtain ⟨a,ha⟩ := normalized_exists h hm
  have ht := ha.prod h hm (cyclotomic_product h.hp h.hodd hζ x y)
  have hc := ha.coprime h hζ hm ht
  exact ⟨a,ha,ht,hc,fun _ _ hij ↦ (Ideal.isCoprime_span_singleton_iff _ _).mpr (hc hij),
    ideal_power_of_pairwise hc ht⟩

/-- Existence of the normalized first factor, including its
unit-times-power description under the stated class number condition. -/
theorem IsSolution.cyclotomic_factor [Fintype (ClassGroup R)]
    (h : IsSolution p x y z ε n) (hζ : IsPrimitiveRoot ζ p)
    (hc : n.Coprime (Fintype.card (ClassGroup R))) :
    ∃ (u : Rˣ) (β : R), (x:R) + y * ζ = ((u:R) * β^n) * (1-ζ)^ε := by
  obtain ⟨a,ha,_,_,_,hI⟩ := h.cyclotomic_splitting hζ
  let i : Fin (p-1) := ⟨0,by have := h.hp.two_le; omega⟩
  obtain ⟨I,hI'⟩ := hI i
  obtain ⟨u,β,hβ⟩ := unit_mul_pow_of_ideal_power hI' hc
  refine ⟨u,β,?_⟩
  rw [← hβ]
  simpa only [root,i,Nat.zero_add,pow_one] using (ha i).symm

theorem IsSolution.unique_normalization (h : IsSolution p x y z ε n)
    (hζ : IsPrimitiveRoot ζ p) : ∃! a : Fin (p-1) → R, Normalized ζ x y ε a := by
  have hm : (∏ i : Fin (p-1), (1-root ζ i)) = (p:R) :=
    cyclotomic_product_one h.hp h.hodd hζ
  obtain ⟨a,ha⟩ := normalized_exists h hm
  refine ⟨a,ha,fun b hb ↦ ?_⟩
  funext i
  have hn : 1 - root ζ i ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp (hm ▸ (by exact_mod_cast h.hp.ne_zero : (p:R) ≠ 0)
      : (∏ k : Fin (p-1), (1-root ζ k)) ≠ 0)) i (Finset.mem_univ _)
  exact mul_right_cancel₀ (pow_ne_zero ε hn) ((hb i).trans (ha i).symm)

end CyclotomicForms
