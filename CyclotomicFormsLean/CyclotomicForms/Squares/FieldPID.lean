import CyclotomicForms.Squares.FieldRamified
import CyclotomicForms.Squares.FieldMinkowski
import CyclotomicForms.Squares.FieldDyadic
import CyclotomicForms.Squares.GlobalSplit19

/-!
# Five principal ideal rings in the real cyclotomic fields

The Minkowski bounds are rounded up to strict integral bounds. The finite
checks use only the fact that a prime ideal's norm is a prime power and,
away from the conductor, is congruent to one of ±1 modulo the conductor.
-/

namespace CyclotomicForms.SquareField

open NumberField Ideal SquareDescent

set_option maxHeartbeats 1400000

private theorem absNorm_prime_pow {F : Type*} [Field F] [NumberField F]
    (P : Ideal (𝓞 F)) [P.IsMaximal] : IsPrimePow P.absNorm := by
  obtain ⟨q,n,hn,_,hq,hN⟩ := exists_prime_and_absNorm_eq_pow P
  rw [hN]
  exact hq.isPrimePow.pow hn.ne'

private theorem sieve17 : ∀ n : Fin 49, 1 < n.val → (17 ∣ n.val-1 ∨ 17 ∣ n.val+1) →
    IsPrimePow n.val → n.val = 16 := by decide +kernel

private theorem sieve19 : ∀ n : Fin 123, 1 < n.val → (19 ∣ n.val-1 ∨ 19 ∣ n.val+1) →
    IsPrimePow n.val → n.val = 37 ∨ n.val = 113 := by decide +kernel

private theorem principal_dyadic (P : Ideal (𝓞 (K 17))) [P.IsMaximal]
    (hN : P.absNorm = 16) : Submodule.IsPrincipal P := by
  have h2 : (2 : 𝓞 (K 17)) ∈ P := by
    apply (show P.IsPrime from inferInstance).mem_of_pow_mem 4
    have h := P.absNorm_mem
    rw [hN] at h
    norm_num at h ⊢
    exact h
  have principal {x : 𝓞 (K 17)} (hx : x ∈ P) (hn : (Algebra.norm ℤ x).natAbs = 16) :
      Submodule.IsPrincipal P := by
    rw [← absNorm_span_singleton] at hn
    have hd : P ∣ Ideal.span {x} :=
      Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem P).mpr hx)
    obtain ⟨J,hJ⟩ := hd
    rw [hJ,map_mul,hN] at hn
    have hu : J.absNorm = 1 := by omega
    rw [absNorm_eq_one_iff.mp hu,← Ideal.one_eq_top,mul_one] at hJ
    rw [← hJ]
    infer_instance
  rw [← dyadic_product] at h2
  rcases (show P.IsPrime from inferInstance).mem_or_mem h2 with h|h
  · exact principal h norm_qPlus
  · exact principal h norm_qMinus

theorem classNumber_seven : classNumber (K 7) = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply classNumber_of_bound 7 (by decide) 7 2 (by decide)
  · norm_num [Nat.factorial]
  · intro P hp hlo hhi
    omega

theorem classNumber_eleven : classNumber (K 11) = 1 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply classNumber_of_bound 11 (by decide) 121 5 (by decide)
  · norm_num [Nat.factorial]
  · intro P hp hlo hhi
    rcases norm_residue 11 (by decide) P with h|h
    · exact principal_of_pi 11 (by decide) P h
    · omega

theorem classNumber_thirteen : classNumber (K 13) = 1 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  apply classNumber_of_bound 13 (by decide) 610 10 (by decide)
  · norm_num [Nat.factorial]
  · intro P hp hlo hhi
    rcases norm_residue 13 (by decide) P with h|h
    · exact principal_of_pi 13 (by decide) P h
    · omega

theorem classNumber_seventeen : classNumber (K 17) = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  apply classNumber_of_bound 17 (by decide) 20257 49 (by decide)
  · norm_num [Nat.factorial]
  · intro P hp hlo hhi
    rcases norm_residue 17 (by decide) P with h|h
    · exact principal_of_pi 17 (by decide) P h
    · exact principal_dyadic P (sieve17 ⟨P.absNorm,hhi⟩ hlo h (absNorm_prime_pow P))

theorem classNumber_nineteen : classNumber (K 19) = 1 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  apply classNumber_of_bound 19 (by decide) 130321 123 (by decide)
  · norm_num [Nat.factorial]
  · intro P hp hlo hhi
    rcases norm_residue 19 (by decide) P with h|h
    · exact principal_of_pi 19 (by decide) P h
    · apply principal19
      have hm := P.absNorm_mem
      rcases sieve19 ⟨P.absNorm,hhi⟩ hlo h (absNorm_prime_pow P) with h37|h113
      · left
        change P.absNorm = 37 at h37
        simpa [h37] using hm
      · right
        change P.absNorm = 113 at h113
        simpa [h113] using hm

theorem classNumber_one (p : ℕ) [NeZero p] (h : p ∈ [7,11,13,17,19]) :
    classNumber (K p) = 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact classNumber_seven
  · exact classNumber_eleven
  · exact classNumber_thirteen
  · exact classNumber_seventeen
  · exact classNumber_nineteen

theorem pid (p : ℕ) [NeZero p] (h : p ∈ [7,11,13,17,19]) :
    IsPrincipalIdealRing (𝓞 (K p)) :=
  classNumber_eq_one_iff.mp (classNumber_one p h)

end CyclotomicForms.SquareField
