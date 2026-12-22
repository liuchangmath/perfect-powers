import CyclotomicForms.Section3.Characters23Defs
import CyclotomicForms.Section3.Sharp23

/-! The real-subfield test uses a different list of split primes.
Even allowing the vanishing factor to vary with the prime, their product
exceeds the upper bound on |XY(X²-Y²)|. -/
namespace CyclotomicForms.Section3.Characters23

def primes : Finset ℕ := (pairs.map Prod.fst).toFinset

theorem prime_root {ℓ g : ℕ} (h : (ℓ,g) ∈ pairs) :
    ℓ.Prime ∧ IsPrimitiveRoot (g : ZMod ℓ) 23 := by
  have hd : ℓ.Prime ∧ (g : ZMod ℓ)^23 = 1 ∧ (g : ZMod ℓ) ≠ 1 := by
    simp only [pairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by norm_num, by decide⟩
  exact ⟨hd.1, IsPrimitiveRoot.iff_orderOf.mpr
    (((Nat.dvd_prime (by decide : Nat.Prime 23)).mp
      (orderOf_dvd_of_pow_eq_one hd.2.1)).resolve_left (mt orderOf_eq_one_iff.mp hd.2.2))⟩

theorem prime_mem {ℓ : ℕ} (h : ℓ ∈ primes) : ∃ g, (ℓ,g) ∈ pairs := by
  obtain ⟨⟨l,g⟩,hm,he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact ⟨g,he ▸ hm⟩

theorem primes_product :
    (2^28 : ℤ)^4 < 2 * ∏ ℓ ∈ primes, (ℓ : ℤ) := by
  norm_num [primes, pairs, List.toFinset_cons, Finset.prod_insert]

theorem product_divides {a : ℤ} (h : ∀ ℓ g, (ℓ,g) ∈ pairs → (ℓ : ℤ) ∣ a) :
    (∏ ℓ ∈ primes, (ℓ : ℤ)) ∣ a := by
  have hp (ℓ) (hl : ℓ ∈ primes) := (prime_root (prime_mem hl).choose_spec).1
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro ℓ hl r hr hne
    change IsCoprime (ℓ : ℤ) (r : ℤ)
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using (Nat.coprime_primes (hp ℓ hl) (hp r hr)).mpr hne
  · intro ℓ hl
    obtain ⟨g,hg⟩ := prime_mem hl
    exact h ℓ g hg

theorem impossible {X Y : ℤ} (hy : |Y| < X) (hy0 : Y ≠ 0) (hX : X < 2^28)
    (hall : ∀ ℓ g, (ℓ,g) ∈ pairs → (ℓ : ℤ) ∣ X * Y * (X^2 - Y^2)) : False := by
  have hx : 0 < X := lt_of_le_of_lt (abs_nonneg Y) hy
  have hd : 0 < X^2 - Y^2 := by
    rw [← sq_abs Y]
    exact sub_pos.mpr (pow_lt_pow_left₀ hy (abs_nonneg Y) (by decide))
  have hn := mul_ne_zero (mul_ne_zero hx.ne' hy0) hd.ne'
  have hl := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr (product_divides hall))
  have hu : 2 * |X * Y * (X^2 - Y^2)| ≤ X^4 := by
    rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_pos hd, ← sq_abs Y]
    rw [← sq_abs Y] at hd
    linarith only [sq_nonneg (X * |Y| - (X^2 - |Y|^2)), mul_nonneg (sq_nonneg |Y|) hd.le]
  have ht : X^4 < (2^28 : ℤ)^4 := pow_lt_pow_left₀ hX hx.le (by decide)
  linarith only [hl, hu, primes_product, ht]

end CyclotomicForms.Section3.Characters23
