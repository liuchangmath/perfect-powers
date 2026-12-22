import CyclotomicForms.Section9.FifthOrbit

/-!
# §9. Local estimates away from five

The four numerator factors have integral jets, and at most one can
have positive order. Its jet follows by dividing their product by the
other three units. This also proves the estimate at 2 and 3.
-/
namespace CyclotomicForms.Section9

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Section3
open scoped Classical

variable {ℓ : Nat.Primes} {w : PadicAlgCl ℓ.val} {X y z : ℤ} {ε q : ℕ}

private lemma jet_mul_unit {a b : PadicAlgCl ℓ.val} {m d : ℝ}
    (ha : JExact a m d) (hb : JExact b 0 0) : JExact (a * b) m d := by
  simpa only [add_zero, zero_add, min_eq_right ha.le] using ha.mul hb

private lemma jet_div_unit {a b : PadicAlgCl ℓ.val} {m d : ℝ}
    (ha : JExact a m d) (hb : JExact b 0 0) : JExact (a / b) m d := by
  simpa only [mul_zero, sub_zero, neg_zero, add_zero, zero_add, min_eq_right ha.le]
    using ha.div hb

private lemma jet_pow_unit {a : PadicAlgCl ℓ.val} (ha : JExact a 0 0) (k : ℕ) :
    JExact (a ^ k) 0 0 := by
  have h : JExact a 0 (0 - 0) := by simpa using ha
  simpa using h.pow_loss k

private lemma jet_prod_units (s : Finset (Fin 4)) (f : Fin 4 → PadicAlgCl ℓ.val)
    (hf : ∀ i ∈ s, JExact (f i) 0 0) : JExact (∏ i ∈ s, f i) 0 0 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact JExact.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact jet_mul_unit (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma five_tame_jet (h5 : ℓ.val ≠ 5) : JExact (5 : PadicAlgCl ℓ.val) 0 0 := by
  have hv := VExact.prime (p := ℓ.val) Nat.prime_five
  simp only [h5, ↓reduceIte] at hv
  simpa only [Nat.cast_ofNat] using (JBound.natCast 5).exact hv

theorem tame_root (h5 : ℓ.val ≠ 5) (hw : IsPrimitiveRoot w 5) : JExact w 0 0 := by
  have hv : VExact ℓ.val ((5 : ℕ) : PadicAlgCl ℓ.val) 0 := by
    rw [Nat.cast_ofNat]
    exact (five_tame_jet h5).val
  have hp : JExact (w ^ 5) 0 (0 - 0) := by
    rw [hw.pow_eq_one, sub_zero]
    exact JExact.one
  simpa using hp.of_pow hv

/-- Each factor of the product 5 has norm at most one, hence exactly one. -/
theorem tame_lambda (h5 : ℓ.val ≠ 5) (hw : IsPrimitiveRoot w 5) : JExact (1 - w) 0 0 := by
  have hu := JExact.one.bound.sub (tame_root h5 hw).bound
  apply hu.exact
  let f := fun i : Fin 4 => 1 - orb w i
  have hf (i : Fin 4) : ‖f i‖ ≤ 1 := by
    have h := JExact.one.bound.sub (tame_root h5 (orb_prim hw i)).bound
    simpa only [f, VBound, neg_zero, Real.rpow_zero] using h.val
  have he : ‖∏ i, f i‖ = 1 := by
    dsimp [f]
    rw [prod_ram hw]
    simpa only [VExact, neg_zero, Real.rpow_zero] using (five_tame_jet h5).val
  have hle : ‖∏ i ∈ Finset.univ.erase (0 : Fin 4), f i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hf i)
  have h₀ : ‖f 0‖ = 1 := by
    rw [← Finset.mul_prod_erase _ f (Finset.mem_univ (0 : Fin 4)), norm_mul] at he
    exact (hf 0).antisymm (he ▸ mul_le_of_le_one_right (norm_nonneg _) hle)
  simpa [f, orb, VExact] using h₀

theorem tame_one_add (h5 : ℓ.val ≠ 5) (hw : IsPrimitiveRoot w 5) :
    JExact (1 + w) 0 0 := by
  have hl := tame_lambda h5 hw
  have he : 1 + w = (1 - w ^ 2) / (1 - w) := by
    rw [eq_div_iff hl.val.ne]
    ring
  rw [he]
  exact jet_div_unit (tame_lambda h5 (orb_two hw)) hl

private lemma tame_linear_bound (h5 : ℓ.val ≠ 5) (hw : IsPrimitiveRoot w 5)
    (X y : ℤ) : JBound ((X : PadicAlgCl ℓ.val) + (y : PadicAlgCl ℓ.val) * w) 0 0 := by
  apply (JBound.intCast X).add
  simpa using (JBound.intCast y).mul (tame_root h5 hw).bound

private lemma norm_lt_of_bad {t : PadicAlgCl ℓ.val} (h : JBound t 0 0)
    (hn : ¬ JExact t 0 0) : ‖t‖ < 1 := by
  have hs : ‖t‖ ≤ 1 := by simpa [VBound] using h.val
  exact lt_of_le_of_ne hs (fun he => hn (h.exact (by simpa [VExact] using he)))

private lemma at_most_one (h5 : ℓ.val ≠ 5) (hw : IsPrimitiveRoot w 5)
    (hs : IsSolution 5 X y z ε q) (i j : Fin 4) (hne : i ≠ j)
    (hi : ¬ JExact ((X : PadicAlgCl ℓ.val) + (y : PadicAlgCl ℓ.val) * orb w i) 0 0) :
    JExact ((X : PadicAlgCl ℓ.val) + (y : PadicAlgCl ℓ.val) * orb w j) 0 0 := by
  by_cases hy : (ℓ.val : ℤ) ∣ y
  · have hx := unit_jet hs.x_ne_zero (coprime_not_both hs.swap.hcop hy)
    have hye := int_jet ℓ hs.y_ne_zero
    have hprod := hye.val.mul (tame_root h5 (orb_prim hw j)).val
    refine (tame_linear_bound h5 (orb_prim hw j) X y).exact
      (hx.val.add_of_lt hprod.bound ?_)
    linarith only [order_pos hs.y_ne_zero hy]
  by_contra hj
  have h₁ := norm_lt_of_bad (tame_linear_bound h5 (orb_prim hw i) X y) hi
  have h₂ := norm_lt_of_bad (tame_linear_bound h5 (orb_prim hw j) X y) hj
  obtain ⟨t, ht, hdiff⟩ := orb_dist hw hne
  have hroot := jet_mul_unit (tame_root h5 (orb_prim hw i)) (tame_lambda h5 ht)
  rw [← hdiff] at hroot
  have hy' : JExact (y : PadicAlgCl ℓ.val) 0 0 := by simpa using unit_jet hs.y_ne_zero hy
  have hunit : ‖(y : PadicAlgCl ℓ.val) * (orb w i - orb w j)‖ = 1 := by
    simpa [VExact] using (jet_mul_unit hy' hroot).val
  have hneg := h₂
  rw [← norm_neg] at hneg
  have hlt := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h₁ hneg)
  rw [← sub_eq_add_neg, add_sub_add_left_eq_sub, ← mul_sub, hunit] at hlt
  exact lt_irrefl _ hlt

private lemma choose_fifth (h5 : ℓ.val ≠ 5) (hw : IsPrimitiveRoot w 5)
    (hs : IsSolution 5 X y z ε q) :
    ∃ j : Fin 4, ∀ i : Fin 4, i ≠ j →
      JExact ((X : PadicAlgCl ℓ.val) + (y : PadicAlgCl ℓ.val) * orb w i) 0 0 := by
  by_cases hall : ∀ i : Fin 4,
      JExact ((X : PadicAlgCl ℓ.val) + (y : PadicAlgCl ℓ.val) * orb w i) 0 0
  · exact ⟨0, fun i _ => hall i⟩
  obtain ⟨j, hj⟩ := not_forall.mp hall
  exact ⟨j, fun i hi => at_most_one h5 hw hs j i hi.symm hj⟩

private lemma chosen_fifth (h5 : ℓ.val ≠ 5) (hw : IsPrimitiveRoot w 5)
    (hs : IsSolution 5 X y z ε q) {j : Fin 4}
    (hj : ∀ i : Fin 4, i ≠ j →
      JExact ((X : PadicAlgCl ℓ.val) + (y : PadicAlgCl ℓ.val) * orb w i) 0 0) :
    let m := (q : ℝ) * localOrder ℓ z
    JExact ((X : PadicAlgCl ℓ.val) + (y : PadicAlgCl ℓ.val) * orb w j)
      m (if m = 0 then 0 else m - 1) := by
  intro m
  let f (i : Fin 4) := (X : PadicAlgCl ℓ.val) + (y : PadicAlgCl ℓ.val) * orb w i
  let s := Finset.univ.erase j
  have hu := jet_prod_units s f (fun i hi => hj i (Finset.mem_erase.mp hi).1)
  have he : f j * ∏ i ∈ s, f i = (5 : PadicAlgCl ℓ.val) ^ ε * (z : PadicAlgCl ℓ.val) ^ q :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)).trans (prod_five hw hs)
  have hprod : JExact ((5 : PadicAlgCl ℓ.val) ^ ε * (z : PadicAlgCl ℓ.val) ^ q) m (m - 1) := by
    rw [mul_comm]
    exact jet_mul_unit ((int_jet ℓ hs.z_ne_zero).pow_loss q) (jet_pow_unit (five_tame_jet h5) ε)
  have hmain : JExact (f j) m (m - 1) := by
    rw [← he] at hprod
    simpa only [mul_div_cancel_right₀ _ hu.val.ne] using jet_div_unit hprod hu
  split
  · exact (tame_linear_bound h5 (orb_prim hw j) X y).exact hmain.val
  · exact hmain

theorem tame_fifth (h5 : ℓ.val ≠ 5) (hw : IsPrimitiveRoot w 5) (hs : IsSolution 5 X y z ε q) :
    ∃ j : Fin 4, ∀ t : PadicAlgCl ℓ.val, IsPrimitiveRoot t 5 →
      JExact t 0 0 ∧ JExact (1 + t) 0 0 ∧
        (let m := if t = orb w j then (q : ℝ) * localOrder ℓ z else 0
         JExact (((X : PadicAlgCl ℓ.val) + (y : PadicAlgCl ℓ.val) * t) / (1 - t) ^ ε)
           m (if m = 0 then 0 else m - 1)) := by
  obtain ⟨j, hj⟩ := choose_fifth h5 hw hs
  refine ⟨j, fun t ht => ⟨tame_root h5 ht, tame_one_add h5 ht, ?_⟩⟩
  apply jet_div_unit _ (jet_pow_unit (tame_lambda h5 ht) ε)
  by_cases he : t = orb w j
  · subst t
    simp only [↓reduceIte]
    exact chosen_fifth h5 hw hs hj
  · simp only [he, ↓reduceIte]
    obtain ⟨i, hi⟩ := orb_all hw ht
    rw [← hi]
    exact hj i (fun h => he (hi.symm.trans (congrArg (orb w) h)))

end CyclotomicForms.Section9
