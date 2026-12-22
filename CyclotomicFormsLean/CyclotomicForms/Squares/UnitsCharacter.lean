import CyclotomicForms.Squares.UnitsCount
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Tactic.LinearCombination

/-! Integral representatives of the first-order character at the primes over two. -/
noncomputable section
namespace CyclotomicForms.Squares.Units
open NumberField

variable {R : Type*} [CommRing R] {φ : R →+* R} {a b c e t : R}

/-- For a dyadic unit, c reduces to (a²-φ(a))/(2a²) at every dyadic place. -/
def Good (φ : R →+* R) (a c : R) : Prop := (4:R) ∣ a^2-φ a-2*c*a^2

theorem Good.one (φ : R →+* R) : Good φ 1 0 := by simp [Good]

theorem Good.mul (ha : Good φ a c) (hb : Good φ b e) : Good φ (a*b) (c+e) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  refine ⟨u*φ b+(a^2-2*c*a^2)*v-c*e*a^2*b^2,?_⟩
  rw [map_mul]
  linear_combination φ b*hu+(a^2-2*c*a^2)*hv

theorem Good.replace (ha : Good φ a c) (he : (2:R) ∣ c-e) : Good φ a e := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := he
  refine ⟨u+v*a^2,?_⟩
  linear_combination hu + 2*a^2*hv

theorem Good.unique [IsDomain R] [CharZero R] (ha : Good φ a c) (hb : Good φ a e)
    (hu : IsUnit a) : (2:R) ∣ c-e := by
  obtain ⟨u,h₁⟩ := ha
  obtain ⟨v,h₂⟩ := hb
  have hd : (2:R) ∣ (c-e)*a^2 := by
    refine ⟨v-u,?_⟩
    apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
    linear_combination h₂ - h₁
  have hc : IsCoprime (2:R) (a^2) := by
    obtain ⟨v,hv⟩ := hu.pow 2
    exact ⟨0,↑(v⁻¹),by rw [← hv]; simp⟩
  exact hc.dvd_of_dvd_mul_right hd

theorem frobenius_mod_two (hg : Algebra.adjoin ℤ ({t} : Set R) = ⊤)
    (ht : φ t=t^2-2) (x : R) : (2:R) ∣ x^2-φ x := by
  have hx : x ∈ Algebra.adjoin ℤ ({t} : Set R) := by rw [hg]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    obtain rfl : a=t := ha
    rw [ht,sub_sub_cancel]
  | algebraMap n =>
    simp only [algebraMap_int_eq]
    have h : (2:ℤ) ∣ n^2-n := by
      have := Int.emod_add_mul_ediv n 2
      have hm := Int.emod_nonneg n (by decide : (2:ℤ) ≠ 0)
      have hl := Int.emod_lt_of_pos n (by decide : (0:ℤ) < 2)
      have hc : n%2=0 ∨ n%2=1 := by omega
      rcases hc with h|h
      · refine ⟨(n/2)*(n-1),?_⟩
        have he : n=2*(n/2) := by omega
        linear_combination (n-1)*he
      · refine ⟨n*(n/2),?_⟩
        have he : n-1=2*(n/2) := by omega
        linear_combination n*he
    simpa using map_dvd (Int.castRingHom R) h
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b+x*y,?_⟩
    rw [map_add]
    linear_combination ha+hb
  | mul x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a*y^2+φ x*b,?_⟩
    rw [map_mul]
    linear_combination y^2*ha+φ x*hb

theorem Good.square (hg : Algebra.adjoin ℤ ({t} : Set R) = ⊤) (ht : φ t=t^2-2) (x : R) :
    Good φ (x^2) 0 := by
  obtain ⟨w,hw⟩ := frobenius_mod_two hg ht x
  refine ⟨w*(φ x+w),?_⟩
  rw [map_pow]
  linear_combination (x^2+φ x+2*w)*hw

theorem Good.of_mod_four (hg : Algebra.adjoin ℤ ({t} : Set R) = ⊤)
    (ht : φ t=t^2-2) (ha : ∃ r : R, (4:R) ∣ a-r^2) : Good φ a 0 := by
  obtain ⟨r,w,hw⟩ := ha
  obtain ⟨u,hu⟩ := Good.square hg ht r
  have hφ := congrArg φ hw
  rw [map_sub,map_mul,map_ofNat] at hφ
  refine ⟨u+w*(a+r^2)-φ w,?_⟩
  linear_combination hu+(a+r^2)*hw-hφ

def pack (t : R) (d m : ℕ) : R :=
  ∑ i : Fin d, if m.testBit i then t^i.val else 0

theorem pack_zero (t : R) (d : ℕ) : pack t d 0=0 := by simp [pack]

theorem pack_xor (t : R) (d m n : ℕ) :
    (2:R) ∣ (pack t d m+pack t d n)-pack t d (m ^^^ n) := by
  unfold pack
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [Nat.testBit_xor]
  cases m.testBit i <;> cases n.testBit i <;> simp [← two_mul]

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

set_option maxHeartbeats 700000 in
theorem pack_trivial {t : 𝓞 K} (hd : Module.finrank ℚ K=d)
    (hg : Algebra.adjoin ℤ ({t} : Set (𝓞 K)) = ⊤)
    {m : ℕ} (hm : m < 2^d) (h : (2:𝓞 K) ∣ pack t d m) : m=0 := by
  let P := PowerBasis.ofAdjoinEqTop' (RingOfIntegers.isIntegral t) hg
  have hd' : P.dim=d := by rw [← P.finrank,RingOfIntegers.rank,hd]
  clear hd
  subst d
  obtain ⟨w,hw⟩ := h
  apply bits_eq hm (pow_pos (by decide) _)
  intro i
  have he := congrArg (fun z ↦ P.basis.repr z i) hw
  have hb (j : Fin P.dim) : t^j.val=P.basis j := by
    rw [P.basis_eq_pow,show P.gen=t by simp [P,PowerBasis.ofAdjoinEqTop'_gen]]
  simp only [pack,hb,map_sum,Finsupp.finsetSum_apply,show (2:𝓞 K)*w=(2:ℤ) • w by simp,
    map_zsmul,Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul] at he
  rw [Finset.sum_eq_single i] at he
  case h₀ =>
    intro b _ hbi
    split
    · rw [Module.Basis.repr_self,Finsupp.single_eq_of_ne hbi.symm]
    · simp
  case h₁ => simp
  rw [Nat.zero_testBit]
  by_contra h'
  have hi := Bool.eq_true_of_not_eq_false h'
  rw [ite_eq_left hi,Module.Basis.repr_self,Finsupp.single_eq_same] at he
  omega

end CyclotomicForms.Squares.Units
