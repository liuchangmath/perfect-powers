import CyclotomicForms.Section3.OddJets
import CyclotomicForms.Section1.CyclotomicProduct

/-!
# §9. The four conjugates in the fifth-index cover

In any field containing a primitive fifth root, squaring and cubing
permute the four nonidentity roots and are inverse to each other.
-/
namespace CyclotomicForms.Section9

variable {K : Type*} [Field K] {w : K}

def orb (w : K) (i : Fin 4) : K := w ^ (i.val + 1)

theorem orb_prim (hw : IsPrimitiveRoot w 5) (i : Fin 4) : IsPrimitiveRoot (orb w i) 5 :=
  hw.pow_of_coprime (i.val + 1) (by fin_cases i <;> decide)

theorem orb_inj (hw : IsPrimitiveRoot w 5) : Function.Injective (orb w) := by
  intro i j h
  have he := hw.pow_inj (i := i.val + 1) (j := j.val + 1) (by omega) (by omega) h
  exact Fin.ext (Nat.add_right_cancel he)

theorem orb_all (hw : IsPrimitiveRoot w 5) {t : K} (ht : IsPrimitiveRoot t 5) :
    ∃ i, orb w i = t := by
  obtain ⟨n, hn, hnt⟩ := hw.eq_pow_of_pow_eq_one ht.pow_eq_one
  have hn0 : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega, pow_zero] at hnt
    exact ht.ne_one (by decide) hnt.symm
  refine ⟨⟨n - 1, by omega⟩, ?_⟩
  simpa only [orb, Nat.sub_add_cancel hn0] using hnt

theorem orb_dist (hw : IsPrimitiveRoot w 5) {i j : Fin 4} (h : i ≠ j) :
    ∃ t : K, IsPrimitiveRoot t 5 ∧ orb w i - orb w j = orb w i * (1 - t) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hi := orb_prim hw i
  have hj := orb_prim hw j
  have hn := hi.ne_zero (by decide)
  refine ⟨orb w j / orb w i, IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime ?_ ?_), ?_⟩
  · rw [div_pow, hi.pow_eq_one, hj.pow_eq_one, div_one]
  · exact fun he => h (orb_inj hw ((div_eq_one_iff_eq hn).mp he).symm)
  · rw [mul_sub, mul_one, mul_div_cancel₀ _ hn]

theorem prod_five (hw : IsPrimitiveRoot w 5) {X y z : ℤ} {ε q : ℕ}
    (hs : IsSolution 5 X y z ε q) :
    (∏ i : Fin 4, ((X : K) + y * orb w i)) = 5 ^ ε * (z : K) ^ q := by
  have h := cyclotomic_product hs.hp hs.hodd hw X y
  rw [hs.heq] at h
  push_cast at h
  exact h

theorem prod_ram (hw : IsPrimitiveRoot w 5) : (∏ i : Fin 4, (1 - orb w i)) = 5 := by
  have h := cyclotomic_product_one (by decide : Nat.Prime 5) (by decide) hw
  rw [Nat.cast_ofNat] at h
  exact h

theorem orb_two (hw : IsPrimitiveRoot w 5) : IsPrimitiveRoot (w ^ 2) 5 :=
  hw.pow_of_coprime 2 (by decide)

theorem orb_three (hw : IsPrimitiveRoot w 5) : IsPrimitiveRoot (w ^ 3) 5 :=
  hw.pow_of_coprime 3 (by decide)

private theorem pow_six (hw : IsPrimitiveRoot w 5) : w ^ 6 = w := by
  rw [pow_succ, hw.pow_eq_one, one_mul]

theorem orb_perm (hw : IsPrimitiveRoot w 5) (j : Fin 4) :
    ∃! i, orb w i ^ 2 = orb w j := by
  obtain ⟨i, hi⟩ := orb_all hw (orb_three (orb_prim hw j))
  refine ⟨i, ?_, ?_⟩
  · change orb w i ^ 2 = orb w j
    rw [hi, ← pow_mul]
    exact pow_six (orb_prim hw j)
  · intro k hk
    apply orb_inj hw
    rw [hi, ← hk, ← pow_mul]
    exact (pow_six (orb_prim hw k)).symm

theorem orb_perm_three (hw : IsPrimitiveRoot w 5) (j : Fin 4) :
    ∃! i, orb w i ^ 3 = orb w j := by
  obtain ⟨i, hi⟩ := orb_all hw (orb_two (orb_prim hw j))
  refine ⟨i, ?_, ?_⟩
  · change orb w i ^ 3 = orb w j
    rw [hi, ← pow_mul]
    exact pow_six (orb_prim hw j)
  · intro k hk
    apply orb_inj hw
    rw [hi, ← hk, ← pow_mul]
    exact (pow_six (orb_prim hw k)).symm

end CyclotomicForms.Section9
