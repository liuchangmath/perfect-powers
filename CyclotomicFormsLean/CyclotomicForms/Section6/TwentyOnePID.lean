import CyclotomicForms.Section6.TwentyOnePIDProducts
import CyclotomicForms.Section6.Classes
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal

/-!
# Class number one at conductor 21

Minkowski reduces the problem to prime ideals of norm below 104.
Reduction of roots of order 3 and 7 leaves only norms 43, 64 and powers
of 7. Products of twelve conjugates yield 43, 64 and 7 respectively. Multiplicativity and Galois invariance of the
norm give the norm of every factor without enumerating the Galois group.
-/

namespace CyclotomicForms.Section6

open NumberField Ideal IsCyclotomicExtension Polynomial

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {21} ℚ K]

theorem minkowski_twentyone_lt :
    (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
      Real.sqrt |(discr K : ℝ)|) < 104 := by
  have hd : discr K = 205924456521 := by
    rw [IsCyclotomicExtension.Rat.discr 21 K]
    decide +kernel
  rw [hd,IsCyclotomicExtension.Rat.finrank 21 K,
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 21,
    show Nat.totient 21 = 12 by decide +kernel]
  norm_num [show Nat.factorial 12 = 479001600 by rfl]
  calc
    _ ≤ (4 / (3.1415 : ℝ)) ^ 6 * (32353475 / 1327104) := by
      gcongr
      exact Real.pi_gt_d4.le
    _ < _ := by norm_num

namespace TwentyOne

private theorem norm_options {N r e : ℕ} (hr : r.Prime) (he : N = r^e)
    (hlo : 1 < N) (hhi : N < 104)
    (h3 : 3 ∣ N ∨ 3 ∣ N-1) (h7 : 7 ∣ N ∨ 7 ∣ N-1) :
    7 ∣ N ∨ N = 43 ∨ N = 64 := by
  rcases h7 with h7|h7
  · exact .inl h7
  have excl (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
      (haN : a ∣ N) (hbN : b ∣ N) : False := by
    have ha' := (Nat.prime_dvd_prime_iff_eq ha hr).mp (ha.dvd_of_dvd_pow (he ▸ haN))
    have hb' := (Nat.prime_dvd_prime_iff_eq hb hr).mp (hb.dvd_of_dvd_pow (he ▸ hbN))
    exact hab (ha'.trans hb'.symm)
  have h : N = 15 ∨ N = 22 ∨ N = 36 ∨ N = 43 ∨ N = 57 ∨ N = 64 ∨ N = 78 ∨ N = 85 ∨
      N = 99 := by omega
  rcases h with h|h|h|h|h|h|h|h|h <;> subst N
  · exact (excl 3 5 (by decide) (by decide) (by decide) (by omega) (by omega)).elim
  · exact (excl 2 11 (by decide) (by decide) (by decide) (by omega) (by omega)).elim
  · exact (excl 2 3 (by decide) (by decide) (by decide) (by omega) (by omega)).elim
  · omega
  · exact (excl 3 19 (by decide) (by decide) (by decide) (by omega) (by omega)).elim
  · omega
  · exact (excl 2 3 (by decide) (by decide) (by decide) (by omega) (by omega)).elim
  · exact (excl 5 17 (by decide) (by decide) (by decide) (by omega) (by omega)).elim
  · exact (excl 3 11 (by decide) (by decide) (by decide) (by omega) (by omega)).elim

variable {K} {I : Ideal (𝓞 K)}

omit [IsCyclotomicExtension {21} ℚ K] in
private theorem order_constraint [I.IsMaximal] (hN : 1 < I.absNorm) {p : ℕ}
    (hp : p.Prime) {a : 𝓞 K} (ha : IsPrimitiveRoot a p) :
    p ∣ I.absNorm ∨ p ∣ I.absNorm-1 := by
  by_cases hd : p ∣ I.absNorm
  · exact .inl hd
  right
  let : NeZero p := ⟨hp.ne_zero⟩
  have hr := ha.idealQuotient_mk (ne_of_gt hN) (hp.coprime_iff_not_dvd.mpr hd).symm
  have : Finite (𝓞 K ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp (by omega)
  let := Fintype.ofFinite (𝓞 K ⧸ I)
  let := Ideal.Quotient.field I
  rw [hr.eq_orderOf,orderOf_dvd_iff_pow_eq_one,Ideal.absNorm_apply,Submodule.cardQuot_apply,
    Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one _ (hr.ne_zero hp.ne_zero)

variable (K) in
noncomputable def eta : 𝓞 K := (zeta_spec 21 ℚ K).toInteger

variable (K) in
theorem eta_primitive : IsPrimitiveRoot (eta K) 21 :=
  (zeta_spec 21 ℚ K).toInteger_isPrimitiveRoot

/-- Integral norm is invariant under a change of the chosen primitive root. -/
private theorem invariant (g : 𝓞 K → 𝓞 K)
    (hg : ∀ (σ : 𝓞 K ≃ₐ[ℤ] 𝓞 K) a, σ (g a) = g (σ a)) {i : ℕ}
    (hi : i.Coprime 21) :
    Algebra.norm ℤ (g (eta K ^ i)) = Algebra.norm ℤ (g (eta K)) := by
  let hζ := zeta_spec 21 ℚ K
  have hirr := cyclotomic.irreducible_rat (by decide : 0 < 21)
  let σ := fromZetaAut (hζ.pow_of_coprime i hi) hirr
  let τ := (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toIntAlgEquiv
  have hτ : τ (eta K) = eta K ^ i := by
    apply RingOfIntegers.coe_injective
    rw [map_pow]
    exact fromZetaAut_spec (hζ.pow_of_coprime i hi) hirr
  rw [← hτ,← hg,Algebra.norm_eq_of_algEquiv]

private theorem norm_from_product (g : 𝓞 K → 𝓞 K)
    (hg : ∀ (σ : 𝓞 K ≃ₐ[ℤ] 𝓞 K) a, σ (g a) = g (σ a)) {m N : ℕ}
    (hm : m.Coprime 21) (hp : pairedProduct (eta K) g m = (N : 𝓞 K)) :
    (Algebra.norm ℤ (g (eta K))).natAbs = N := by
  have h : (Algebra.norm ℤ (g (eta K)))^12 = (N:ℤ)^12 := by
    calc
      _ = ∏ _i : Fin 6, (Algebra.norm ℤ (g (eta K)))^2 := by
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul]
      _ = Algebra.norm ℤ (pairedProduct (eta K) g m) := by
        rw [pairedProduct,map_prod]
        apply Finset.prod_congr rfl
        intro i _
        rw [map_mul,← pow_mul,invariant g hg (rep_coprime i),
          invariant g hg ((rep_coprime i).mul_left hm),sq]
      _ = _ := by
        rw [hp,Algebra.norm_natCast,RingOfIntegers.rank,IsCyclotomicExtension.Rat.finrank 21 K,
          show Nat.totient 21 = 12 by decide +kernel]
  apply Nat.pow_left_injective (by decide : 12 ≠ 0)
  simpa only [Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs h

omit [IsCyclotomicExtension {21} ℚ K] in
private theorem principal_of_small {a : 𝓞 K} (ha : a ∈ I)
    (hpos : 0 < (Algebra.norm ℤ a).natAbs) (hle : (Algebra.norm ℤ a).natAbs ≤ I.absNorm) :
    Submodule.IsPrincipal I := by
  rw [← absNorm_span_singleton] at hpos hle
  have hd : I ∣ Ideal.span {a} := Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem I).mpr ha)
  have hn := le_antisymm hle (Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hd))
  obtain ⟨J,hJ⟩ := hd
  have hu : J.absNorm = 1 := by
    have hi := hpos.trans_le hle
    rw [hJ,map_mul] at hn
    exact Nat.eq_of_mul_eq_mul_left hi (hn.trans (mul_one _).symm)
  rw [absNorm_eq_one_iff.mp hu,← Ideal.one_eq_top,mul_one] at hJ
  rw [← hJ]
  infer_instance

/-- If the product belongs to a prime ideal, so does a conjugate factor.
Its known norm precludes a proper containment of the corresponding ideals. -/
private theorem principal_of_product (hI : I.IsPrime) (g : 𝓞 K → 𝓞 K)
    (hg : ∀ (σ : 𝓞 K ≃ₐ[ℤ] 𝓞 K) a, σ (g a) = g (σ a)) {m N : ℕ}
    (hm : m.Coprime 21) (hp : pairedProduct (eta K) g m = (N : 𝓞 K))
    (hpos : 0 < N) (hle : N ≤ I.absNorm) (hmI : (N : 𝓞 K) ∈ I) :
    Submodule.IsPrincipal I := by
  have hn := norm_from_product g hg hm hp
  have aux {i : ℕ} (hi : i.Coprime 21) (ha : g (eta K ^ i) ∈ I) :
      Submodule.IsPrincipal I := by
    apply principal_of_small ha
    · rwa [invariant g hg hi,hn]
    · rwa [invariant g hg hi,hn]
  rw [← hp,pairedProduct] at hmI
  obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hmI
  rcases hI.mem_or_mem hi with h|h
  · exact aux (rep_coprime i) h
  · rw [← pow_mul] at h
    exact aux ((rep_coprime i).mul_left hm) h

theorem principal_below_104 [I.IsMaximal] (hlt : I.absNorm < 104) :
    Submodule.IsPrincipal I := by
  have hI : I.IsPrime := inferInstance
  obtain ⟨r,e,he,_,hr,hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  have hpos : 1 < I.absNorm := hN.symm ▸ one_lt_pow₀ hr.one_lt he.ne'
  have hζ := eta_primitive K
  have h3 := order_constraint hpos Nat.prime_three
    (hζ.pow (by decide) (show 21 = 7*3 by decide))
  have h7 := order_constraint hpos Nat.prime_seven
    (hζ.pow (by decide) (show 21 = 3*7 by decide))
  rcases norm_options hr hN hpos hlt h3 h7 with h|h|h
  · have hr7 : 7 = r := (Nat.prime_dvd_prime_iff_eq Nat.prime_seven hr).mp
      (Nat.prime_seven.dvd_of_dvd_pow (hN ▸ h))
    have hm : (r:𝓞 K) ∈ I := hI.mem_of_pow_mem e (by
      rw [← Nat.cast_pow,← hN]; exact I.absNorm_mem)
    apply principal_of_product (N := 7) (m := 8) hI (fun a ↦ 1-a+a^3)
      (by intros; simp) (by decide) (by simpa using prod7 hζ) (by decide)
      (Nat.le_of_dvd (by omega) h)
    rwa [hr7]
  · apply principal_of_product (N := 43) (m := 8) hI (fun a ↦ 1+a-a^3)
      (by intros; simp) (by decide) (by simpa using prod43 hζ) (by decide) h.ge
    rw [← h]
    exact I.absNorm_mem
  · apply principal_of_product (N := 64) (m := 20) hI (fun a ↦ 1-a^3-a^9)
      (by intros; simp) (by decide) (by simpa using prod64 hζ) (by decide) h.ge
    rw [← h]
    exact I.absNorm_mem

end TwentyOne

theorem classNumber_twentyone : classNumber K = 1 := by
  apply classNumber_eq_one_iff.mpr
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hp hI
  have : (I : Ideal (𝓞 K)).IsMaximal := hp.isMaximal (nonZeroDivisors.coe_ne_zero I)
  apply TwentyOne.principal_below_104
  exact_mod_cast (hI.trans_lt (minkowski_twentyone_lt K))

end CyclotomicForms.Section6
