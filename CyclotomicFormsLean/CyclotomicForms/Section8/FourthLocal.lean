import CyclotomicForms.Section8.FourthFactor
import CyclotomicForms.Section8.FourthTable

/-!
# Passing from conjugate quartic characters to the slope y/(x+2y)

Both zero numerators remain admissible. The chart at infinity
contradicts the table when x+2y vanishes but y does not. Primitivity
rules out simultaneous vanishing of x and y.
-/
namespace CyclotomicForms.Section8.Fourth
variable {x y z : ℤ} {ε p : ℕ}

private theorem root_pair [Fact p.Prime] {r : ℕ × ℕ} (he : ε = 0 ∨ ε = 1)
    (hp : p ∈ primes ε) (hr : r ∈ roots p) :
    IsPrimitiveRoot (r.1 : ZMod p) 7 ∧ (r.1 : ZMod p)⁻¹ = r.2 := by
  obtain ⟨h7,h1,_,_,hm⟩ := root_props he hp hr
  have hp1 : 1 < p := (prime_props he hp).1.one_lt
  have hpow : (r.1 : ZMod p)^7 = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', h7, Nat.mod_eq_of_lt hp1]
  have hne : (r.1 : ZMod p) ≠ 1 := by
    rw [Ne, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp1]
    exact h1
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hpow hne), ?_⟩
  apply inv_eq_of_mul_eq_one_right
  rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', hm, Nat.mod_eq_of_lt hp1]

private theorem cast_entry (h : 2 < p) (a b t : ℕ) :
    (entry p a b t : ZMod p) = (a : ZMod p) + ((t : ZMod p)-2) * b := by
  rw [entry, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ p+t),
    Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_ofNat]

private theorem entry_zero (h : 2 < p) {a b t : ℕ}
    (he : (entry p a b t : ZMod p) = 0) : entry p a b t = 0 := by
  have hp : 0 < p := by omega
  have ht : entry p a b t < p := Nat.mod_lt _ hp
  exact (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp he) ht)

private theorem chi_val (p s : ℕ) :
    chi p s = ((s : ZMod p)^((p-1)/4)).val := by
  rw [chi, ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_mod]

private theorem pass_scaled [Fact p.Prime] (hs : IsSolution 7 x y z ε 4)
    (hp : p ∈ primes ε) {a b : ℕ} {c : ZMod p} (hc : c ≠ 0)
    (ha : (x : ZMod p) + 2*y = c * a) (hb : (y : ZMod p) = c * b) :
    passes ε p a b = true := by
  obtain ⟨_,h2,hd⟩ := prime_props hs.hε hp
  have h (t : ℕ) : (x : ZMod p) + t*y = c * (entry p a b t : ZMod p) := by
    rw [cast_entry h2]
    linear_combination ha + ((t:ZMod p)-2)*hb
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨ht,hi⟩ := root_pair hs.hε hp hr
  have hq := quartic_character hs hd ht
  dsimp only at hq ⊢
  rw [hi, h r.1, h r.2] at hq
  simp only [Bool.or_eq_true, beq_iff_eq]
  rcases hq with hx|hy|hq
  · exact .inl (.inl (entry_zero h2 ((mul_eq_zero.mp hx).resolve_left hc)))
  · exact .inl (.inr (entry_zero h2 ((mul_eq_zero.mp hy).resolve_left hc)))
  · right
    let n := (p-1)/4
    rw [mul_pow, mul_pow c, mul_left_comm (((-1 : ZMod p)^ε)^n)] at hq
    have he := mul_left_cancel₀ (pow_ne_zero n hc) hq
    have he' : (↑((p-1)^ε : ℕ) : ZMod p) = (-1 : ZMod p)^ε := by
      rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [chi_val, chi_val, chi_val, he', ← ZMod.val_mul, he]

theorem pass (hs : IsSolution 7 x y z ε 4) (p : ℕ) (hp : p ∈ primes ε) :
    Pass ε (x+2*y) y p := by
  have hprime := (prime_props hs.hε hp).1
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
    have ht := pass_scaled (a := 0) (b := 1) hs hp hy (by simpa using ha) (by simp)
    rw [infinity hs.hε hp] at ht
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
    have ht := pass_scaled (a := 1) hs hp hne (by simp) hy
    refine ⟨s, finite hs.hε hp (ZMod.val_lt _) ht, ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    exact hy.symm

end CyclotomicForms.Section8.Fourth

