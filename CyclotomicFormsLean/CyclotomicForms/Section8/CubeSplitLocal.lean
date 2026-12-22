import CyclotomicForms.Section8.CubeSplitFactor
import CyclotomicForms.Section8.CubeSplitTable

/-! Passing the six cubic character tests to the slope y/(x+2y).
The projective point (0,1) must be checked before using the affine
chart. Neither a zero numerator nor a prime divisor of z is excluded
in applying the pairwise character condition. -/
namespace CyclotomicForms.Section8.CubeSplit
variable {x y z : ℤ} {ε h p : ℕ} {m : Mode}

private theorem root [Fact p.Prime] {t : ℕ}
    (hp : p ∈ splitPrimes m) (ht : t ∈ roots p) :
    IsPrimitiveRoot (t : ZMod p) 7 := by
  obtain ⟨_,h7,h1⟩ := root_props hp ht
  have hp1 : 1 < p := (prime_props hp).1.one_lt
  have hpow : (t : ZMod p)^7 = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', h7, Nat.mod_eq_of_lt hp1]
  have hne : (t : ZMod p) ≠ 1 := by
    rw [Ne, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp1]
    exact h1
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hpow hne)

private theorem cast_entry (h : 2 < p) (a b t : ℕ) :
    (entry p a b t : ZMod p) = (a : ZMod p) + ((t : ZMod p)-2) * b := by
  rw [entry, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ p+t),
    Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_ofNat]

private theorem entry_zero (h : 2 < p) {a b t : ℕ}
    (he : (entry p a b t : ZMod p) = 0) : entry p a b t = 0 := by
  have hp : 0 < p := by omega
  have ht : entry p a b t < p := Nat.mod_lt _ hp
  exact (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp he) ht)

private theorem cast_unit {t : ℕ} (hp : p ∈ splitPrimes m) (ht : t ∈ roots p) :
    (unit m p t : ZMod p) = (1-(t:ZMod p))^m.e*(1+t)^m.h := by
  have hl := (root_props hp ht).1
  rw [unit, ZMod.natCast_mod, Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_sub (by omega : t ≤ p+1), Nat.cast_add,Nat.cast_add,
    ZMod.natCast_self,zero_add,Nat.cast_one]

private theorem chi_val (p s : ℕ) :
    chi p s = ((s : ZMod p)^((p-1)/3)).val := by
  rw [chi, ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_mod]

private theorem pass_scaled [Fact p.Prime] (hf : Factor x y m.e m.h)
    (hp : p ∈ splitPrimes m) {a b : ℕ} {c : ZMod p} (hc : c ≠ 0)
    (ha : (x : ZMod p) + 2*y = c * a) (hb : (y : ZMod p) = c * b) :
    passes m p a b = true := by
  obtain ⟨_,h2,hd⟩ := prime_props hp
  have hentry (t : ℕ) : (x : ZMod p) + t*y = c * (entry p a b t : ZMod p) := by
    rw [cast_entry h2]
    linear_combination ha + ((t:ZMod p)-2)*hb
  apply List.all_eq_true.mpr
  intro t ht
  apply List.all_eq_true.mpr
  intro s hs
  have hq := cubic_character hf hd (root hp ht) (root hp hs)
  rw [hentry t, hentry s] at hq
  simp only [Bool.or_eq_true, beq_iff_eq]
  rcases hq with hx|hy|hq
  · exact .inl (.inl (.inr (entry_zero h2 ((mul_eq_zero.mp hx).resolve_left hc))))
  · exact .inl (.inr (entry_zero h2 ((mul_eq_zero.mp hy).resolve_left hc)))
  · right
    rw [mul_assoc, mul_assoc c, mul_pow c, mul_pow c] at hq
    have he := mul_left_cancel₀ (pow_ne_zero _ hc) hq
    rw [chi_val, chi_val, Nat.cast_mul, Nat.cast_mul, cast_unit hp ht, cast_unit hp hs, he]

theorem pass (hs : IsSolution 7 x y z ε 3) (hf : Factor x y ε h) (m : Mode)
    (he : ε = m.e) (hh : h = m.h) (p : ℕ) (hp : p ∈ splitPrimes m) :
    Pass m (x+2*y) y p := by
  subst ε h
  have hprime := (prime_props hp).1
  let : Fact p.Prime := ⟨hprime⟩
  have hne : (x : ZMod p) + 2*y ≠ 0 := by
    intro ha
    have hy : (y : ZMod p) ≠ 0 := by
      intro hy
      have hx : (x : ZMod p) = 0 := by simpa [hy] using ha
      have ht := (Int.isCoprime_iff_gcd_eq_one.mpr hs.hcop).isUnit_of_dvd'
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hx)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hy)
      exact (Nat.prime_iff_prime_int.mp hprime).not_isUnit ht
    have ht := pass_scaled (a := 0) (b := 1) hf hp hy (by simpa using ha) (by simp)
    rw [infinity hp] at ht
    contradiction
  refine ⟨?_, ?_⟩
  · apply IsCoprime.symm
    apply (Nat.prime_iff_prime_int.mp hprime).coprime_iff_not_dvd.mpr
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact hne
  · let s := ((y : ZMod p) / ((x : ZMod p) + 2*y)).val
    have hy : (y : ZMod p) = ((x : ZMod p) + 2*y)*s := by
      unfold s
      rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hne]
    have ht := pass_scaled (a := 1) hf hp hne (by simp) hy
    refine ⟨s, finite hp (ZMod.val_lt _) ht, ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    exact hy.symm

end CyclotomicForms.Section8.CubeSplit
