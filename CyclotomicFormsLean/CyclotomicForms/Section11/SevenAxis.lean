import CyclotomicForms.Section11.SevenInert
import CyclotomicForms.Section11.SevenSplit
import CyclotomicForms.Section11.SevenAxisTable

/-! The local restrictions on the real norm of a seventh factor in either axis class. -/

namespace CyclotomicForms.Section11.SevenNorm
namespace Axis

variable {p ε : ℕ} {x y z k a b C : ℤ} {w : Fin 4 → ℤ}

private theorem q_cast (s : ℕ) : (q s : ZMod p) = 2*((s : ZMod p)^2+1)-s := by
  have hs : s ≤ 2*(s^2 + 1) := by
    suffices h : (s:ℤ) ≤ 2*((s:ℤ)^2+1) by exact_mod_cast h
    nlinarith [sq_nonneg ((s:ℤ)-1)]
  unfold q
  rw [Nat.cast_sub hs]
  push_cast
  rfl

private theorem finite (hp : p ∈ primes) (hf : SeventhFactor x y k ε w)
    (hr : SevenSplit.axis ε k) (hd : 49 ∣ x ∨ 49 ∣ y) (hy : ¬(p:ℤ) ∣ y) :
    ∃ s ∈ choices p, (x : ZMod p) = s * (y:ZMod p) := by
  have h : ∃ s ∈ choices p, x ≡ (s:ℤ)*y [ZMOD (p:ℤ)] := by
    by_cases h7 : p = 7
    · subst p
      have hd' : ((7:ℕ):ℤ) ∣ 49 := by decide
      have hx := hd.elim (fun h ↦ dvd_trans hd' h) (fun h ↦ (hy (dvd_trans hd' h)).elim)
      exact ⟨0,(params hp).2.2,by rw [Nat.cast_zero,zero_mul,Int.modEq_zero_iff_dvd]; exact hx⟩
    by_cases hi : p ∈ SevenInert.primes
    · rw [choices, ite_eq_left hi]
      exact SevenInert.slope hi hr hf hy
    · have hsp : p ∈ SevenSplit.primes := by
        simp [primes, SevenInert.primes, SevenSplit.primes] at hp hi ⊢
        omega
      rw [choices, ite_eq_right hi]
      have hl : SevenSplit.slopes p 0 0 = SevenSplit.slopes p ε k := by
        simp only [SevenSplit.slopes, ite_eq_left hr, ite_eq_left (by decide : SevenSplit.axis 0 0)]
      rw [hl]
      exact (SevenSplit.slope hf (.inl hr) hsp).resolve_left hy
  obtain ⟨s,hs,he⟩ := h
  refine ⟨s,hs,?_⟩
  simpa only [Int.cast_mul, Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff _ _ p).mpr he

private theorem scaling [Fact p.Prime] (hp : p ∈ primes) (hs : IsSolution 5 x y z ε 7)
    (hf : SeventhFactor x y k ε w) (hc : C = 1 ∨ C = 125) (hr : SevenSplit.axis ε k)
    (hd : 49 ∣ x ∨ 49 ∣ y)
    (he : M₀ a b = 64*C*(2*x^2-x*y+2*y^2) ∧ M₁ a b = 64*C*x*y) :
    ∃ s ∈ choices p, ∃ e : ZMod p, e ≠ 0 ∧
      (M₀ a b : ZMod p) = e * (q s : ZMod p) ∧ (M₁ a b : ZMod p) = e * s := by
  have hp5 := (params hp).2.1
  have hsmall (i : ℕ) (hi : 0 < i) (hb : i ≤ 5) : (i : ZMod p) ≠ 0 := by
    exact mt (ZMod.natCast_eq_zero_iff i p).mp fun h ↦ (show i < p by omega).not_ge (Nat.le_of_dvd hi h)
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast hsmall 2 (by decide) (by decide)
  have h5 : (5 : ZMod p) ≠ 0 := by exact_mod_cast hsmall 5 (by decide) (by decide)
  have h64 : (64 : ZMod p) ≠ 0 := by
    rw [show (64:ZMod p)=(2:ZMod p)^6 by norm_num]
    exact pow_ne_zero 6 h2
  have hC : (C : ZMod p) ≠ 0 := by
    rcases hc with rfl|rfl
    · simp
    · rw [show ((125:ℤ):ZMod p)=(5:ZMod p)^3 by norm_num]
      exact pow_ne_zero 3 h5
  rw [he.1,he.2]
  push_cast
  by_cases hy : (p:ℤ) ∣ y
  · have hx : (x : ZMod p) ≠ 0 := by
      intro hx
      have h := Int.dvd_gcd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx) hy
      rw [hs.hcop] at h
      exact (params hp).1.not_dvd_one h
    have hy' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hy
    refine ⟨0,(params hp).2.2,64*C*(x:ZMod p)^2,
      mul_ne_zero (mul_ne_zero h64 hC) (pow_ne_zero _ hx),?_⟩
    rw [hy',q_cast,Nat.cast_zero]
    constructor <;> ring
  · obtain ⟨s,hmem,hx⟩ := finite hp hf hr hd hy
    have hy' : (y : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
    refine ⟨s,hmem,64*C*(y:ZMod p)^2,
      mul_ne_zero (mul_ne_zero h64 hC) (pow_ne_zero _ hy'),?_⟩
    rw [hx,q_cast]
    constructor <;> ring

theorem pass [Fact p.Prime] (hp : p ∈ primes) {s : ℕ} (hs : s ∈ choices p)
    {e : ZMod p} (he : e ≠ 0)
    (h₀ : (M₀ a b : ZMod p) = e * (q s : ZMod p)) (h₁ : (M₁ a b : ZMod p) = e * s) :
    Pass a b p := by
  have ha : (a : ZMod p) ≠ 0 := by
    intro ha
    apply mul_ne_zero he (q_ne_zero hp hs)
    rw [← h₀]
    simp [M₀, ha]
  have hca : IsCoprime a (p:ℤ) := by
    apply IsCoprime.symm
    exact (Nat.prime_iff_prime_int.mp (params hp).1).coprime_iff_not_dvd.mpr
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha)
  let r := ((b:ZMod p)/a).val
  have hb : (b : ZMod p) = a * (r:ZMod p) := by
    rw [show (r:ZMod p) = (b:ZMod p)/a from ZMod.natCast_zmod_val _, mul_div_cancel₀ _ ha]
  refine ⟨hca, r, mem_residues hp (show r < p from ZMod.val_lt _) hs ?_, ?_⟩
  · have hu : (M₀ a b : ZMod p) = (a:ZMod p)^7 * (u r : ZMod p) := by
      unfold M₀ u
      push_cast
      rw [hb]
      ring
    have hv : (M₁ a b : ZMod p) = (a:ZMod p)^7 * (v r : ZMod p) := by
      unfold M₁ v
      push_cast
      rw [hb]
      ring
    apply mul_left_cancel₀ (pow_ne_zero 7 ha)
    rw [← mul_assoc,← mul_assoc,← hu,← hv,h₀,h₁]
    ring
  · apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    push_cast
    exact hb.symm

end Axis

theorem pass_axis {x y z a b C k : ℤ} {ε : ℕ} {v : Fin 4 → ℤ}
    (hs : IsSolution 5 x y z ε 7) (hf : SeventhFactor x y k ε v)
    (hc : C = 1 ∨ C = 125) (hr : SevenSplit.axis ε k) (hd : 49 ∣ x ∨ 49 ∣ y)
    (he : M₀ a b = 64*C*(2*x^2-x*y+2*y^2) ∧ M₁ a b = 64*C*x*y)
    (p : ℕ) (hp : p ∈ [7,139,211,281,349,631,2029,71,419,491,701]) : Pass a b p := by
  let : Fact p.Prime := ⟨(Axis.params hp).1⟩
  obtain ⟨_,ht,_,he',h₀,h₁⟩ := Axis.scaling hp hs hf hc hr hd he
  exact Axis.pass hp ht he' h₀ h₁

end CyclotomicForms.Section11.SevenNorm
