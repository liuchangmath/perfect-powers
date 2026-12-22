import CyclotomicForms.Section6.FiveSymmetry

/-!
# Matching the real-unit exponents under conjugation

The sum relation and conjugacy of the quotients imply equal relative
norms for x and y. A discrepancy of one or two in the unit exponent
then produces a cube root of the unit in the fifth cyclotomic field.
-/
namespace CyclotomicForms.Section6.FiveMatch

open NumberField FiveSymmetry

private theorem gap {F : Type*} [Field F] {θ A B : F} {i j : Fin 3}
    (ht : θ ≠ 0) (hn : ∀ a : F, a^3 ≠ θ) (ha : A ≠ 0) (hb : B ≠ 0)
    (h : θ^(2*i.val) * A^3 = θ^(2*j.val) * B^3) (hlt : i < j) : False := by
  have hd : j.val = i.val + 1 ∨ j.val = i.val + 2 := by omega
  rcases hd with he | he
  · rw [he, mul_add, mul_one, pow_add, mul_assoc] at h
    have hh := mul_left_cancel₀ (pow_ne_zero _ ht) h
    apply hn (θ*B/A)
    rw [div_pow,mul_pow,div_eq_iff (pow_ne_zero _ ha),hh]
    ring
  · rw [he, mul_add, pow_add, mul_assoc] at h
    have hh := mul_left_cancel₀ (pow_ne_zero _ ht) h
    apply hn (A/(θ*B))
    rw [div_pow,div_eq_iff (pow_ne_zero _ (mul_ne_zero ht hb)),hh]
    ring

private theorem norm_form {θ x X : 𝓞 K} {i : ℕ}
    (hk : kappa (θ:K) = (θ:K)) (hx : x ≠ 0) (he : x = θ^i * X^3) :
    ∃ A : K, A ≠ 0 ∧ kappa (x:K) * (x:K) = (θ:K)^(2*i) * A^3 := by
  have hX : (X:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (by
    rintro rfl
    simp at he
    exact hx he)
  refine ⟨kappa (X:K) * (X:K), mul_ne_zero ((map_ne_zero_iff kappa kappa.injective).mpr
    hX) hX,?_⟩
  have hh : (x:K) = (θ:K)^i * (X:K)^3 := by
    simpa only [map_mul,map_pow] using congrArg (algebraMap (𝓞 K) K) he
  rw [hh,map_mul,map_pow,map_pow,hk,pow_mul']
  ring

theorem same {θ x y z X Y : 𝓞 K} {i j : Fin 3}
    (hu : IsUnit θ) (hk : kappa (θ:K) = (θ:K)) (hn : ∀ a : K, a^3 ≠ (θ:K))
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hs : x+y+z = 0)
    (h1 : x = θ^i.val*X^3) (h2 : y = θ^j.val*Y^3)
    (hr : kappa ((x:K)/(z:K)) = (y:K)/(z:K)) : i = j := by
  have hz' : (z:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hz
  have hs' : (x:K)+(y:K)+(z:K) = 0 := by
    simpa only [map_add,map_zero] using congrArg (algebraMap (𝓞 K) K) hs
  have hκ := congrArg kappa hs'
  rw [map_add,map_add,map_zero] at hκ
  rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff kappa kappa.injective).mpr hz') hz'] at hr
  have he : kappa (x:K) * (x:K) = kappa (y:K) * (y:K) := by
    linear_combination kappa (x:K) * hs' - (y:K) * hκ - hr
  obtain ⟨A,ha,hA⟩ := norm_form hk hx h1
  obtain ⟨B,hb,hB⟩ := norm_form hk hy h2
  rw [hA,hB] at he
  have ht : (θ:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hu.ne_zero
  rcases lt_trichotomy i j with h | h | h
  · exact (gap ht hn ha hb he h).elim
  · exact h
  · exact (gap ht hn hb ha he.symm h).elim

end CyclotomicForms.Section6.FiveMatch
