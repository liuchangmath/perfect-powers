import CyclotomicForms.Section10.PureInert
import CyclotomicForms.Section10.PureLocalTable

/-! Projective local conditions on the quadratic norm for the pure first row.
At infinity the same pair of quadratic forms is obtained as at slope zero. -/

namespace CyclotomicForms.Section10.PureCRT.Local

variable {p : ℕ} {x y z a b : ℤ} {w : Fin 4 → ℤ}

private theorem q_cast (s : ℕ) : (q s : ZMod p) = 2*((s : ZMod p)^2+1)-s := by
  have hs : s ≤ 2*(s^2 + 1) := by
    suffices h : (s:ℤ) ≤ 2*((s:ℤ)^2+1) by exact_mod_cast h
    nlinarith [sq_nonneg ((s:ℤ)-1)]
  unfold q
  rw [Nat.cast_sub hs]
  push_cast
  rfl

private theorem finite (hp : p ∈ primes) (hf : FifthFactor x y 0 0 0 w)
    (h3 : 3 ∣ y) (hy : ¬(p:ℤ) ∣ y) :
    ∃ s ∈ choices p, (x : ZMod p) = s * (y:ZMod p) := by
  have h : ∃ s ∈ choices p, x ≡ (s:ℤ)*y [ZMOD (p:ℤ)] := by
    have hp3 : p ≠ 3 := by
      rintro rfl
      exact hy h3
    by_cases hi : p ∈ PureInert.primes
    · obtain ⟨s,hs,he⟩ := PureInert.slope hi hf hy
      rw [choices,ite_eq_left hi]
      exact ⟨s,List.mem_cons_of_mem _ hs,he⟩
    · have hsp : p ∈ PureSplit.primes := by
        simp [primes, PureInert.primes, PureSplit.primes] at hp hi ⊢
        omega
      obtain ⟨s,hs,he⟩ := PureSplit.slope hsp hf hy
      rw [choices,ite_eq_right hi]
      exact ⟨s,List.mem_cons_of_mem _ hs,he⟩
  obtain ⟨s,hs,he⟩ := h
  refine ⟨s,hs,?_⟩
  simpa only [Int.cast_mul, Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff _ _ p).mpr he

private theorem scaling [Fact p.Prime] (hp : p ∈ primes) (hs : IsSolution 5 x y z 0 5)
    (hf : FifthFactor x y 0 0 0 w) (h3 : 3 ∣ y) (hn : PureNorm x y a b) :
    ∃ s ∈ choices p, ∃ e : ZMod p, e ≠ 0 ∧
      (M₀ a b : ZMod p) = e * (q s : ZMod p) ∧ (M₁ a b : ZMod p) = e * s := by
  have hp2 := (params hp).2.1
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ) : ZMod p) ≠ 0 from
      mt (ZMod.natCast_eq_zero_iff _ _).mp fun h ↦ hp2.not_ge (Nat.le_of_dvd (by decide) h))
  have h16 : (16 : ZMod p) ≠ 0 := by
    rw [show (16:ZMod p)=(2:ZMod p)^4 by norm_num]
    exact pow_ne_zero 4 h2
  rw [hn.identities.1,hn.identities.2]
  push_cast
  by_cases hy : (p:ℤ) ∣ y
  · have hx : (x : ZMod p) ≠ 0 := by
      intro hx
      have h := Int.dvd_gcd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx) hy
      rw [hs.hcop] at h
      exact (params hp).1.not_dvd_one h
    have hy' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hy
    refine ⟨0,(params hp).2.2,16*(x:ZMod p)^2,
      mul_ne_zero h16 (pow_ne_zero _ hx),?_⟩
    rw [hy',q_cast,Nat.cast_zero]
    constructor <;> ring
  · obtain ⟨s,hmem,hx⟩ := finite hp hf h3 hy
    have hy' : (y : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
    refine ⟨s,hmem,16*(y:ZMod p)^2,
      mul_ne_zero h16 (pow_ne_zero _ hy'),?_⟩
    rw [hx,q_cast]
    constructor <;> ring

private theorem pass [Fact p.Prime] (hp : p ∈ primes) {s : ℕ} (hs : s ∈ choices p)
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
  · have hu : (M₀ a b : ZMod p) = (a:ZMod p)^5 * (u r : ZMod p) := by
      unfold M₀ u
      push_cast
      rw [hb]
      ring
    have hv : (M₁ a b : ZMod p) = (a:ZMod p)^5 * (v r : ZMod p) := by
      unfold M₁ Q v
      push_cast
      rw [hb]
      ring
    apply mul_left_cancel₀ (pow_ne_zero 5 ha)
    rw [← mul_assoc,← mul_assoc,← hu,← hv,h₀,h₁]
    ring
  · apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    push_cast
    exact hb.symm

theorem pass_first (hs : IsSolution 5 x y z 0 5) (hf : FifthFactor x y 0 0 0 w)
    (h3 : 3 ∣ y) (hn : PureNorm x y a b) (p : ℕ) (hp : p ∈ primes) : Pass a b p := by
  let : Fact p.Prime := ⟨(params hp).1⟩
  obtain ⟨_,ht,_,he,h₀,h₁⟩ := scaling hp hs hf h3 hn
  exact pass hp ht he h₀ h₁

end CyclotomicForms.Section10.PureCRT.Local
