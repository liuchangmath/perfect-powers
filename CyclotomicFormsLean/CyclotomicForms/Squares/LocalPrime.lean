import CyclotomicForms.Squares.LocalConstruct
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! Certify a dyadic prime from the degree of a residue of one integral
element. The quotient and the local ring are then supplied together. -/
universe u
namespace CyclotomicForms.SquareDescent
open NumberField Ideal
variable {K : Type u} [Field K] [NumberField K]

theorem prime_of_degree {q t : 𝓞 K} {d : ℕ} (hd : 0 < d)
    (hq : q ∣ (2:𝓞 K)) (hN : absNorm (span {q}) = 2^d)
    (h : ∀ (k : Type u) [Field k] (f : 𝓞 K →+* k), (2:k)=0 → f q=0 →
      ∀ j : ℕ, 0 < j → (f t)^(2^j)=f t → d ≤ j) : Prime q := by
  have hq0 : q ≠ 0 := ne_zero_of_dvd_ne_zero (by norm_num : (2:𝓞 K) ≠ 0) hq
  have htop : span {q} ≠ (⊤ : Ideal (𝓞 K)) := by
    intro he
    rw [he,absNorm_top] at hN
    exact (Nat.one_lt_pow hd.ne' (by decide : 1<2)).ne hN
  obtain ⟨P,hP,hinc⟩ := Ideal.exists_le_maximal (span {q}) htop
  let : P.IsMaximal := hP
  let := Ideal.Quotient.field P
  let := Fintype.ofFinite (𝓞 K ⧸ P)
  let f := Ideal.Quotient.mk P
  have hz : f q = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr
    ((span_singleton_le_iff_mem P).mp hinc)
  have h2 : (2:𝓞 K ⧸ P) = 0 := by
    rw [← map_ofNat f 2]
    obtain ⟨w,hw⟩ := hq
    rw [hw,map_mul,hz,zero_mul]
  have hdiv : absNorm P ∣ 2^d := hN ▸ absNorm_dvd_absNorm_of_le hinc
  obtain ⟨j,hj,hj'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hj0 : 0 < j := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,pow_zero] at hj'
    exact hP.ne_top (absNorm_eq_one_iff.mp hj')
  have hc : Fintype.card (𝓞 K ⧸ P) = 2^j := by
    rwa [absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card] at hj'
  have he : d=j := le_antisymm (h _ f h2 hz j hj0 (by rw [← hc]; exact FiniteField.pow_card _)) hj
  have hn : absNorm P=2^d := by rw [he,hj']
  obtain ⟨I,hI⟩ := dvd_iff_le.mpr hinc
  rw [hI,map_mul,hn] at hN
  have hi : I=⊤ := absNorm_eq_one_iff.mp (mul_left_cancel₀ (by positivity : (2:ℕ)^d ≠ 0)
    (hN.trans (mul_one _).symm))
  rw [hi,Ideal.mul_top] at hI
  exact (span_singleton_prime hq0).mp (hI.symm ▸ hP.isPrime)

theorem residue_place [IsPrincipalIdealRing (𝓞 K)] {q w : 𝓞 K} (hq : Prime q)
    (hc : IsCoprime q w) (h2 : q*w=2) :
    ∃ (k : Type u) (_ : Field k) (f : 𝓞 K →+* k) (v : Place K k),
      Function.Surjective f ∧ (∀ a : 𝓞 K, f a=0 ↔ q ∣ a) ∧
      (∀ a : 𝓞 K, v.Red (a:K) (f a)) := by
  let P := span ({q} : Set (𝓞 K))
  let : P.IsMaximal := ((span_singleton_prime hq.ne_zero).mpr hq).isMaximal_of_ne_bot
    (by simpa [P] using hq.ne_zero)
  let := Ideal.Quotient.field P
  let f := Ideal.Quotient.mk P
  have hker (a : 𝓞 K) : f a=0 ↔ q∣a :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hw : f w ≠ 0 := mt (hker w).mp (hq.coprime_iff_not_dvd.mp hc)
  obtain ⟨v,hv⟩ := Place.of_prime f q w hq hker h2.symm hw
  exact ⟨_,_,f,v,Ideal.Quotient.mk_surjective,hker,hv⟩

end CyclotomicForms.SquareDescent
