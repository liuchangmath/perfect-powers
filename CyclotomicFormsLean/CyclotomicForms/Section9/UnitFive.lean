import CyclotomicForms.Section3.OddJets
import CyclotomicForms.Section1.CyclotomicProduct

/-!
# The ramified local estimate at five (§9)

Differentiate the relation Φ₅(w)=0 with the approximate derivation rules.
Multiplication by 1-w turns the derivative into a unit times 5 and recovers
one quarter of the loss. The normalized numerator in the ramified case is
handled by expressing 5/(1-w) as an integral polynomial.
-/

namespace CyclotomicForms.Section9

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

noncomputable section

variable {ℓ : Nat.Primes} {X y z : ℤ} {ε q : ℕ} {w : PadicAlgCl ℓ.val}

private theorem phi_five (hw : IsPrimitiveRoot w 5) : 1 + w + w^2 + w^3 + w^4 = 0 := by
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    using hw.geom_sum_eq_zero (by decide)

private theorem five_value (ℓ : Nat.Primes) (h5 : ℓ.val = 5) :
    VExact ℓ.val (5 : PadicAlgCl ℓ.val) 1 := by
  rw [← show (ℓ.val : PadicAlgCl ℓ.val) = 5 by exact_mod_cast h5]
  exact VExact.self

private theorem w_value (hw : IsPrimitiveRoot w 5) : VExact ℓ.val w 0 := by
  have h : VExact ℓ.val (w ^ 5) 0 := by rw [hw.pow_eq_one]; exact VExact.one
  simpa using h.of_pow (by decide)

private theorem lambda_bound (h5 : ℓ.val = 5) (hw : IsPrimitiveRoot w 5) :
    VBound ℓ.val (1 - w) (1 / 4) := by
  have hw' := w_value hw
  have hv (n : ℕ) : VBound ℓ.val (w ^ n) 0 := by simpa using (hw'.pow n).bound
  have h : VBound ℓ.val ((1 - w) ^ 4) 1 := by
    rw [show (1-w)^4 = 5 * (w^2 - w - w^3) by linear_combination phi_five hw]
    simpa only [add_zero] using
      (five_value ℓ h5).bound.mul (((hv 2).sub hw'.bound).sub (hv 3))
  obtain ⟨a, ha⟩ := VExact.exists (p := ℓ.val) (sub_ne_zero.mpr (hw.ne_one (by decide)).symm)
  have hh := (ha.pow 4).bound_iff.mp h
  apply ha.bound_iff.mpr
  norm_num at hh
  linarith only [hh]

/-- The derivative estimate via (w-1) Φ₅'(w) = 5w⁴. -/
theorem root_five_jet (h5 : ℓ.val = 5) (hw : IsPrimitiveRoot w 5) :
    JExact w 0 (-(3 / 4)) := by
  have hv := w_value hw
  refine ⟨hv, fun j ↦ ?_⟩
  have h := j.proxy hv.bound
  have hp (n : ℕ) : j.Proxy (w ^ n) (n * (w : ℂ_[ℓ.val]) ^ (n - 1) * j.D w) 0 := by
    simpa only [mul_zero] using h.pow n
  have hsum := ((((Jet.Proxy.one.add h).add (hp 2)).add (hp 3)).add (hp 4)).err
  rw [phi_five hw, j.D_zero, zero_sub] at hsum
  have hmul := (lambda_bound h5 hw).coe.mul hsum
  have hcoef : VExact ℓ.val (5 * w ^ 4) 1 := by
    simpa only [mul_zero, add_zero] using (five_value ℓ h5).mul (hv.pow 4)
  apply hcoef.coe.cancel_left
  rw [show (1 : ℝ) + -(3/4) = 1/4 + 0 by norm_num]
  apply hmul.congr
  have hrel := congrArg (algebraMap (PadicAlgCl ℓ.val) ℂ_[ℓ.val]) (phi_five hw)
  norm_num [PadicComplex.coe_eq, map_ofNat] at hrel ⊢
  linear_combination j.D w * hrel

private theorem lambda_jet (h5 : ℓ.val = 5) (hw : IsPrimitiveRoot w 5) :
    JBound (1 - w) (1 / 4) (-(3 / 4)) :=
  ((JExact.one.bound.mono le_rfl (by norm_num : -(3 / 4 : ℝ) ≤ 0)).sub
    (root_five_jet h5 hw).bound).tighten (lambda_bound h5 hw)

/-- The complementary factor is integral and vanishes modulo 1-w. -/
private theorem five_div_lambda (h5 : ℓ.val = 5) (hw : IsPrimitiveRoot w 5) :
    JBound (5 / (1 - w)) (1 / 4) (-(3 / 4)) := by
  have hprod : (1 - w) * (1 - w^2) * (1 - w^3) * (1 - w^4) = 5 := by
    have hp := cyclotomic_product_one Nat.prime_five (by decide) hw
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ 1 - w ^ (i+1))] at hp
    norm_num [Finset.prod_range_succ] at hp
    exact hp
  have he : 5 / (1 - w) = (1 - w^2) * (1 - w^3) * (1 - w^4) := by
    rw [div_eq_iff (sub_ne_zero.mpr (hw.ne_one (by decide)).symm), ← hprod]
    ring
  rw [he]
  have hroot := root_five_jet h5 hw
  have hone : JBound (1 : PadicAlgCl ℓ.val) 0 (-(3/4)) :=
    JExact.one.bound.mono le_rfl (by norm_num)
  have hd (n : ℕ) : JBound (1 - w^n) 0 (-(3/4)) := by
    apply hone.sub
    have h : JExact w 0 (0 - 3/4) := by simpa using hroot
    simpa using (h.pow_loss n).bound
  have h2 : JBound (1 - w^2) (1 / 4) (-(3 / 4)) := by
    rw [show 1 - w^2 = (1 - w)*(1 + w) by ring]
    exact ((lambda_jet h5 hw).mul (hone.add hroot.bound)).mono (by norm_num) (by norm_num)
  exact ((h2.mul (hd 3)).mul (hd 4)).mono (by norm_num) (by norm_num)

private theorem unit_integer {n : ℤ} (h5 : ℓ.val = 5) (hn : n ≠ 0) (hd : ¬ (5 : ℤ) ∣ n) :
    JExact (n : PadicAlgCl ℓ.val) 0 (-(3 / 4)) :=
  (Section3.unit_jet (ℓ := ℓ) hn (by simpa [h5] using hd)).mono (by norm_num)

theorem unit_five (h5 : ℓ.val = 5) (hs : IsSolution 5 X y z ε q) (hw : IsPrimitiveRoot w 5) :
    JExact (((X : PadicAlgCl ℓ.val) + (y : PadicAlgCl ℓ.val) * w) / (1 - w)^ε) 0 (-(3/4)) ∧
    JExact w 0 (-(3/4)) ∧ JExact (1 + w) 0 (-(3/4)) := by
  have hl := lambda_jet h5 hw
  refine ⟨?_, root_five_jet h5 hw, ?_⟩
  · rcases hs.hε with rfl | rfl
    · have hd : ¬ (5 : ℤ) ∣ X + y := fun h ↦ (by decide : (0 : ℕ) ≠ 1)
        (hs.epsilon_eq_one_iff.mpr h)
      have hsum := unit_integer h5 hs.add_ne_zero hd
      have hprod := (JBound.intCast (p := ℓ.val) y).mul hl
      rw [pow_zero, div_one, show (X : PadicAlgCl ℓ.val) + (y : PadicAlgCl ℓ.val) * w =
        ((X + y : ℤ) : PadicAlgCl ℓ.val) - y * (1 - w) by push_cast; ring]
      exact (hsum.sub_of_lt hprod (by norm_num)).mono (by norm_num)
    · have hd := hs.epsilon_eq_one_iff.mp rfl
      have hnd : ¬ (5 : ℤ) ∣ y := not_dvd_left_of_dvd_sum Nat.prime_five hs.swap.hcop
        (by rwa [add_comm])
      obtain ⟨a, ha⟩ := hd
      have he : (X : PadicAlgCl ℓ.val) + y = 5 * (a : PadicAlgCl ℓ.val) := by
        norm_num at ha
        exact_mod_cast ha
      have hprod := (JBound.intCast (p := ℓ.val) a).mul (five_div_lambda h5 hw)
      rw [pow_one, show ((X : PadicAlgCl ℓ.val) + (y : PadicAlgCl ℓ.val) * w) / (1 - w) =
          -(y : PadicAlgCl ℓ.val) + a * (5 / (1 - w)) by
        field_simp [sub_ne_zero.mpr (hw.ne_one (by decide)).symm]
        linear_combination he]
      exact ((unit_integer h5 hs.y_ne_zero hnd).neg.add_of_lt hprod (by norm_num)).mono
        (by norm_num)
  · have ht := unit_integer (n := 2) h5 (by decide) (by decide)
    rw [show 1 + w = ((2 : ℤ) : PadicAlgCl ℓ.val) - (1 - w) by push_cast; ring]
    exact (ht.sub_of_lt hl (by norm_num)).mono (by norm_num)

end
end CyclotomicForms.Section9
