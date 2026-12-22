import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# §3. Counting the two-torsion in an action of order eleven

The nonidentity two-torsion elements form orbits of size eleven when
the product over the action is trivial. The size of the two-torsion
subgroup is a power of two congruent to 1 modulo 11.
-/

namespace CyclotomicForms.Section3.RealOrbit23

private def twoPart (A : Type*) [CommGroup A] : Subgroup A where
  carrier := {x | x ^ 2 = 1}
  one_mem' := one_pow _
  mul_mem' := by
    intro x y hx hy
    change x ^ 2 = 1 at hx
    change y ^ 2 = 1 at hy
    change (x * y) ^ 2 = 1
    rw [mul_pow,hx,hy,one_mul]
  inv_mem' := by
    intro x hx
    change x ^ 2 = 1 at hx
    change x⁻¹ ^ 2 = 1
    rw [inv_pow,hx,inv_one]

variable {G A : Type*} [Group G] [Fintype G] [CommGroup A]

omit [Group G] in
private theorem fixed_one (ρ : G → A ≃* A) (hg : Nat.card G = 11)
    (hprod : ∀ a : A, ∏ g : G, ρ g a = 1) (a : A) (ha : a ^ 2 = 1)
    (h : ∀ g, ρ g a = a) : a = 1 := by
  have hc := hprod a
  simp only [h, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hg] at hc
  rw [show (11 : ℕ) = 2 * 5 + 1 by decide, pow_succ, pow_mul, ha, one_pow, one_mul] at hc
  exact hc

theorem lower_bound [Finite A] (ρ : G → A ≃* A)
    (h1 : ∀ a, ρ 1 a = a) (hm : ∀ g h a, ρ (g * h) a = ρ g (ρ h a))
    (hg : Nat.card G = 11) (hprod : ∀ a : A, ∏ g : G, ρ g a = 1)
    (he : Even (Nat.card A)) : 1024 ≤ Nat.card A := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : MulAction G (twoPart A) := {
    smul := fun g a => ⟨ρ g a.val, by
      change (ρ g a.val) ^ 2 = 1
      rw [← map_pow, show a.val ^ 2 = 1 from a.property, map_one]⟩
    one_smul := fun a => Subtype.ext (h1 a.val)
    mul_smul := fun g h a => Subtype.ext (hm g h a.val) }
  have hf : Nat.card (MulAction.fixedPoints G (twoPart A)) = 1 := by
    have hval (a : MulAction.fixedPoints G (twoPart A)) : a.val = 1 := by
      apply Subtype.ext
      exact fixed_one ρ hg hprod a.val.val a.val.property
        (fun g => congrArg Subtype.val (MulAction.mem_fixedPoints.mp a.property g))
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((hval a).trans (hval b).symm)⟩,
      ⟨⟨1, MulAction.mem_fixedPoints.mpr fun g => Subtype.ext (map_one (ρ g))⟩⟩⟩
  have hp : IsPGroup 11 G := IsPGroup.of_card (n := 1) (by simpa using hg)
  have hmod := hp.card_modEq_card_fixedPoints (twoPart A)
  rw [hf] at hmod
  have h2 : IsPGroup 2 (twoPart A) :=
    fun a => ⟨1, Subtype.ext (by simpa only [Subgroup.coe_pow, Subgroup.coe_one, pow_one] using
      (show a.val ^ 2 = 1 from a.property))⟩
  obtain ⟨m,hcard⟩ := IsPGroup.iff_card.mp h2
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := A) 2 (even_iff_two_dvd.mp he)
  have ha2 : a ^ 2 = 1 := ha ▸ pow_orderOf_eq_one a
  have hne : a ≠ 1 := by intro e; simp [e] at ha
  let _ : Nontrivial (twoPart A) :=
    ⟨⟨⟨a,ha2⟩, 1, fun h => hne (congrArg Subtype.val h)⟩⟩
  have hgt := Finite.one_lt_card (α := twoPart A)
  rw [hcard] at hmod hgt
  have h10 : 10 ≤ m := by
    by_contra! h
    interval_cases m <;> first | exact (by decide : ¬ 1 < (2:ℕ)^0) hgt |
      exact (by decide : ¬ _ ≡ 1 [MOD 11]) hmod
  apply le_trans _ (twoPart A).card_le_card_group
  rw [hcard]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) h10

end CyclotomicForms.Section3.RealOrbit23
