import CyclotomicForms.Section3.RealPrimes23
import Mathlib.RingTheory.RamificationInertia.Basic

/-! Count small ideals without computing the exact class group. A small ideal
is the unit ideal, a prime above at most 81 rational primes, or a product
of two primes above 23. This bound suffices for the orbit argument. -/
namespace CyclotomicForms.Section3.RealSize23
open NumberField Ideal IsDedekindDomain
open scoped nonZeroDivisors
open scoped Classical
local notation "F" => maximalRealSubfield Field23
local notation "R" => 𝓞 (maximalRealSubfield Field23)
noncomputable section

def candidates : Finset ℕ :=
  (insert 23 (((Finset.range 40).image fun i ↦ Nat.minFac (23*i+1)) ∪
    ((Finset.range 40).image fun i ↦ Nat.minFac (23*i-1)))).filter Nat.Prime

private theorem count_candidates : candidates.card ≤ 81 := by
  unfold candidates
  refine (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans ?_)
  have hc : (Finset.range 40).card = 40 := Finset.card_range _
  refine Nat.add_le_add (show _ ≤ 40+40 from ?_) (le_refl 1)
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_image_le.trans hc.le) (Finset.card_image_le.trans hc.le))

def above (p : ℕ) := IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)}) R

private theorem over_count (p : ℕ) (hp : p.Prime) : (above p).card ≤ 11 := by
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have : (Ideal.span {(p:ℤ)}).IsMaximal := hpr.isMaximal_span_singleton
  have hp0 : Ideal.span {(p:ℤ)} ≠ ⊥ := by simp [hp.ne_zero]
  rw [above, ← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hp0,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones]
  refine le_trans (b := Module.finrank ℤ R) ?_ ?_
  · rw [← Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p:ℤ)}) R]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have : q.1.IsPrime := q.2.1
    exact Nat.mul_pos (q.1.ramificationIdx_pos ℤ) (q.1.inertiaDeg_pos ℤ)
  · rw [NumberField.RingOfIntegers.rank, degree]

def primeSet : Finset (Ideal R) := candidates.biUnion above

theorem count_primeSet : primeSet.card ≤ 81 * 11 := by
  calc
    _ ≤ ∑ p ∈ candidates, (above p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ candidates, 11 := Finset.sum_le_sum fun p hp ↦
      over_count p (Finset.mem_filter.mp hp).2
    _ ≤ 81 * 11 := by simpa using Nat.mul_le_mul_right 11 count_candidates

private theorem over_mem {P : Ideal R} [P.IsMaximal] {p : ℕ} (hp : p.Prime)
    (hm : (p:R) ∈ P) : P ∈ above p := by
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have hmax : (Ideal.span {(p:ℤ)}).IsMaximal := hpr.isMaximal_span_singleton
  apply (IsDedekindDomain.mem_primesOverFinset_iff (p := Ideal.span {(p:ℤ)})
    (by simp [hp.ne_zero]) R).mpr
  refine ⟨inferInstance, (Ideal.liesOver_iff _ _).mpr ?_⟩
  apply hmax.eq_of_le (Ideal.IsPrime.ne_top (inferInstance : (P.under ℤ).IsPrime))
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_under]
  simpa using hm

private theorem via_norm (P : Ideal R) [P.IsMaximal] (h : P.absNorm ≤ 900) :
    P ∈ primeSet := by
  obtain ⟨p,n,hn,hpP,hp,hN⟩ := exists_prime_and_absNorm_eq_pow P
  have hlo : 1 < P.absNorm := hN.symm ▸ one_lt_pow₀ hp.one_lt hn.ne'
  have hu (l : ℕ) (hl : l.Prime) (hf : l ∣ P.absNorm) : l = p :=
    (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow (hN ▸ hf))
  have hm := hu _ (Nat.minFac_prime hlo.ne') (Nat.minFac_dvd _)
  apply Finset.mem_biUnion.mpr
  refine ⟨p,Finset.mem_filter.mpr ⟨?_,hp⟩,over_mem hp hpP⟩
  rcases norm_residue P with hd | hd | hd
  · exact Finset.mem_insert.mpr (.inl (hu 23 (by decide) hd).symm)
  · apply Finset.mem_insert_of_mem
    refine Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨(P.absNorm-1)/23,?_,?_⟩))
    · rw [Finset.mem_range]; omega
    · rwa [show 23*((P.absNorm-1)/23)+1 = P.absNorm by omega]
  · apply Finset.mem_insert_of_mem
    refine Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨(P.absNorm+1)/23,?_,?_⟩))
    · rw [Finset.mem_range]; omega
    · rwa [show 23*((P.absNorm+1)/23)-1 = P.absNorm by omega]

private theorem norm_lower (I : Ideal R) (h0 : I ≠ ⊥) (hu : I ≠ ⊤) :
    23 ≤ I.absNorm := by
  obtain ⟨P,hp,hpi⟩ := Ideal.exists_le_maximal I hu
  have hpos : 0 < I.absNorm :=
    absNorm_pos_of_nonZeroDivisors ⟨I,mem_nonZeroDivisors_of_ne_zero h0⟩
  have hd := Nat.le_of_dvd hpos (absNorm_dvd_absNorm_of_le hpi)
  have := tiny_norm P
  omega

def smallSet : Finset (Ideal R) :=
  insert ⊤ (primeSet ∪ (((above 23) ×ˢ (above 23)).image fun t ↦ t.1 * t.2))

private theorem count_smallSet : smallSet.card < 1024 := by
  have hp := over_count 23 (by decide)
  unfold smallSet
  refine lt_of_le_of_lt (Finset.card_insert_le _ _) ?_
  have hj := Finset.card_union_le primeSet
    (((above 23) ×ˢ (above 23)).image fun t ↦ t.1 * t.2)
  have hb := hj.trans (Nat.add_le_add count_primeSet Finset.card_image_le)
  rw [Finset.card_product] at hb
  have := Nat.mul_le_mul hp hp
  omega

theorem small_mem (I : Ideal R) (h0 : I ≠ ⊥) (hn : I.absNorm ≤ 900) : I ∈ smallSet := by
  by_cases hu : I = ⊤
  · exact Finset.mem_insert.mpr (.inl hu)
  apply Finset.mem_insert_of_mem
  obtain ⟨P,hp,hpi⟩ := Ideal.exists_le_maximal I hu
  obtain ⟨J,rfl⟩ := Ideal.dvd_iff_le.mpr hpi
  by_cases hj : J = ⊤
  · rw [hj, ← Ideal.one_eq_top, mul_one] at hn ⊢
    exact Finset.mem_union.mpr (.inl (via_norm P hn))
  obtain ⟨Q,hq,hqj⟩ := Ideal.exists_le_maximal J hj
  obtain ⟨D,rfl⟩ := Ideal.dvd_iff_le.mpr hqj
  have hd : D ≠ ⊥ := by intro he; simp [he] at h0
  have hpos : 0 < D.absNorm :=
    absNorm_pos_of_nonZeroDivisors ⟨D,mem_nonZeroDivisors_of_ne_zero hd⟩
  rw [map_mul,map_mul] at hn
  have hs := tiny_norm P
  have ht := tiny_norm Q
  have leP : 23 ≤ P.absNorm := by omega
  have leQ : 23 ≤ Q.absNorm := by omega
  have p23 : P.absNorm = 23 := hs.resolve_right fun h ↦ by
    have := (Nat.mul_le_mul h (Nat.mul_le_mul leQ hpos)).trans hn
    omega
  have q23 : Q.absNorm = 23 := ht.resolve_right fun h ↦ by
    have := (Nat.mul_le_mul leP (Nat.mul_le_mul h hpos)).trans hn
    omega
  rw [p23,q23] at hn
  have hd1 := Ideal.absNorm_eq_one_iff.mp (show D.absNorm = 1 by omega)
  rw [hd1,← Ideal.one_eq_top,mul_one]
  refine Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
    ⟨(P,Q),Finset.mem_product.mpr ⟨over_mem (by decide) ?_,over_mem (by decide) ?_⟩,rfl⟩))
  · simpa [p23] using P.absNorm_mem
  · simpa [q23] using Q.absNorm_mem

theorem class_bound : classNumber F < 1024 := by
  choose I he hn using small_rep
  let f : ClassGroup R → ↥smallSet := fun C ↦
    ⟨I C, small_mem (I C) (nonZeroDivisors.coe_ne_zero _) (hn C)⟩
  have hf : Function.Injective f := by
    intro x y h
    have hxy : I x = I y := Subtype.ext (congrArg (fun t : ↥smallSet ↦ t.val) h)
    exact (he x).symm.trans (hxy ▸ he y)
  exact lt_of_le_of_lt (Fintype.card_le_of_injective f hf)
    (by simpa using count_smallSet)

end
end CyclotomicForms.Section3.RealSize23
