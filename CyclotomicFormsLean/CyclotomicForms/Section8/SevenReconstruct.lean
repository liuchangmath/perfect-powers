import CyclotomicForms.Section9.Reconstruction

/-!
# §8. Prime-power bases at index seven

For a normalized solution, the negative of y/x is a nontrivial seventh
root at every prime of the power base. At a prime power the six powers of
one lift suffice. The reconstruction is the rectangular algorithm of §9.
-/
namespace CyclotomicForms.Section8

variable {x y z t : ℤ} {ε q : ℕ}

/-- The local requirements on the canonical representative of y/x. -/
def IsSlope (z : ℤ) (q : ℕ) (t : ℤ) : Prop :=
  0 ≤ t ∧ t < |z| ^ q ∧ (-t) ^ 7 ≡ 1 [ZMOD |z| ^ q] ∧
    ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ z → ¬ (ℓ : ℤ) ∣ t + 1

private theorem power_divides (h : IsSolution 7 x y z ε q) : |z| ^ q ∣ x ^ 7 + y ^ 7 := by
  rw [← add_mul_F h.hodd, ← abs_pow, abs_dvd, h.heq]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem coprime_power (h : IsSolution 7 x y z ε q) : IsCoprime x (|z| ^ q) := by
  have hg : IsCoprime x (y ^ 7) := (Int.isCoprime_iff_gcd_eq_one.mpr h.hcop).pow_right
  have hf : IsCoprime x (x ^ 7 + y ^ 7) := by
    rw [add_comm, pow_succ x 6]
    exact hg.add_mul_right_right _
  obtain ⟨u, hu⟩ := power_divides h
  rw [hu] at hf
  exact hf.of_mul_right_left

theorem slope_of_congruence (h : IsSolution 7 x y z ε q)
    (ht : 0 ≤ t) (ht' : t < |z| ^ q) (hxy : x * t ≡ y [ZMOD |z| ^ q]) :
    IsSlope z q t := by
  refine ⟨ht, ht', ?_, ?_⟩
  · apply Int.modEq_iff_dvd.mpr
    have hc : IsCoprime (|z| ^ q) (x ^ 7) := (coprime_power h).symm.pow_right
    apply hc.dvd_of_dvd_mul_left
    have hdiff := Int.modEq_iff_dvd.mp (hxy.pow 7)
    convert dvd_sub (power_divides h) hdiff using 1
    ring
  · intro ℓ hℓ hd hd'
    have hl : (ℓ : ℤ) ∣ |z| ^ q := by
      rw [← abs_pow, dvd_abs]
      exact hd.pow (by have := h.hn; omega)
    have hdiff := Int.modEq_iff_dvd.mp (hxy.of_dvd hl)
    apply h.not_dvd_sum hℓ hd
    convert dvd_add (dvd_mul_of_dvd_right hd' x) hdiff using 1
    ring

theorem exists_reconstruction (h : IsSolution 7 x y z ε q) (hy : |y| < x)
    (hx : x < 330000) (hbig : 2 * (330000 : ℤ) ^ 2 < |z| ^ q) :
    ∃ t : ℤ, IsSlope z q t ∧ Section9.reconstruct (|z| ^ q) t 330000 = (x, y) := by
  obtain ⟨u, v, huv⟩ := coprime_power h
  have hn : 0 < |z| ^ q := pow_pos (abs_pos.mpr h.z_ne_zero) _
  have ht := Int.emod_nonneg (u * y) hn.ne'
  have ht' := Int.emod_lt_of_pos (u * y) hn
  have hxy : x * (u * y % (|z| ^ q)) ≡ y [ZMOD |z| ^ q] := by
    refine ((Int.mod_modEq _ _).mul_left x).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨v * y, by linear_combination -y * huv⟩
  have hx0 := (abs_nonneg y).trans_lt hy
  refine ⟨_, slope_of_congruence h ht ht' hxy, ?_⟩
  exact Section9.reconstruct_eq (A := 330000) (by linarith only [hbig])
    (by rw [abs_of_pos hx0]; exact hx.le) (hy.trans hx).le h.y_ne_zero hx0 h.hcop ht hxy

/-- Two seventh roots that coincide in the residue field coincide modulo
the full prime power. The divided difference reduces to 7 times a unit. -/
private theorem seventh_root_unique {u v : ℤ} {ℓ m : ℕ} [hl : Fact ℓ.Prime]
    (hl7 : ℓ ≠ 7) (hm : 0 < m)
    (hu : u ^ 7 ≡ 1 [ZMOD (ℓ : ℤ) ^ m]) (hv : v ^ 7 ≡ 1 [ZMOD (ℓ : ℤ) ^ m])
    (he : (u : ZMod ℓ) = (v : ZMod ℓ)) : u ≡ v [ZMOD (ℓ : ℤ) ^ m] := by
  have hseven : (7 : ZMod ℓ) ≠ 0 := by
    have hn : ¬ (ℓ : ℤ) ∣ ((7 : ℕ) : ℤ) := by
      rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hl.out (by decide)]
      exact hl7
    have := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
    simpa using this
  have hu0 : (u : ZMod ℓ) ≠ 0 := by
    have hu7 := (ZMod.intCast_eq_intCast_iff _ _ ℓ).mpr
      (hu.of_dvd (dvd_pow_self _ hm.ne'))
    intro hu0
    simp [hu0] at hu7
  let C := v ^ 6 + v ^ 5 * u + v ^ 4 * u ^ 2 + v ^ 3 * u ^ 3 +
    v ^ 2 * u ^ 4 + v * u ^ 5 + u ^ 6
  have hC : (C : ZMod ℓ) = 7 * (u : ZMod ℓ) ^ 6 := by
    dsimp [C]
    push_cast
    rw [← he]
    ring
  have hcop : IsCoprime (ℓ : ℤ) C := by
    rw [(Nat.prime_iff_prime_int.mp hl.out).coprime_iff_not_dvd,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, hC]
    exact mul_ne_zero hseven (pow_ne_zero _ hu0)
  apply Int.modEq_iff_dvd.mpr
  apply (hcop.pow_left (m := m)).dvd_of_dvd_mul_left
  rw [show C * (v - u) = v ^ 7 - u ^ 7 by dsimp [C]; ring]
  exact Int.modEq_iff_dvd.mp (hu.trans hv.symm)

/-- Local description of the CRT choices. A single lift of a nonidentity
root supplies all six nonidentity roots at every prime power. -/
theorem IsSlope.local_powers {u : ℤ} {ℓ m : ℕ}
    (hs : IsSlope z q t) (hl : ℓ.Prime) (hl7 : ℓ ≠ 7) (hm : 0 < m)
    (hd : (ℓ : ℤ) ∣ z) (hM : (ℓ : ℤ) ^ m ∣ |z| ^ q)
    (hu : u ^ 7 ≡ 1 [ZMOD (ℓ : ℤ) ^ m]) (hu1 : ¬ (ℓ : ℤ) ∣ u - 1) :
    ∃ i : ℕ, 0 < i ∧ i < 7 ∧ -t ≡ u ^ i [ZMOD (ℓ : ℤ) ^ m] := by
  let : Fact ℓ.Prime := ⟨hl⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hdM : (ℓ : ℤ) ∣ (ℓ : ℤ) ^ m := dvd_pow_self _ hm.ne'
  have hu7 : (u : ZMod ℓ) ^ 7 = 1 := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ ℓ).mpr (hu.of_dvd hdM)
  have hu' : (u : ZMod ℓ) ≠ 1 := by
    have h := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hu1
    simpa [sub_eq_zero] using h
  have hprim : IsPrimitiveRoot (u : ZMod ℓ) 7 :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hu7 hu')
  have htM := hs.2.2.1.of_dvd hM
  have ht7 : (-(t : ZMod ℓ)) ^ 7 = 1 := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ ℓ).mpr (htM.of_dvd hdM)
  obtain ⟨i, hi, hi'⟩ := hprim.eq_pow_of_pow_eq_one ht7
  have hi0 : 0 < i := by
    by_contra! he
    rw [show i = 0 by omega, pow_zero] at hi'
    apply hs.2.2.2 ℓ hl hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_one, hi']
    exact add_neg_cancel _
  refine ⟨i, hi0, hi, seventh_root_unique hl7 hm htM ?_ ?_⟩
  · rw [← pow_mul, Nat.mul_comm, pow_mul]
    simpa only [one_pow] using hu.pow i
  · push_cast
    exact hi'.symm

theorem IsSlope.six_powers {u : ℤ} {ℓ k : ℕ}
    (hs : IsSlope z q t) (hq : 0 < q) (hl : ℓ.Prime) (hl7 : ℓ ≠ 7) (hk : 0 < k)
    (hz : |z| = (ℓ : ℤ) ^ k) (hu : u ^ 7 ≡ 1 [ZMOD |z| ^ q])
    (hu1 : ¬ (ℓ : ℤ) ∣ u - 1) :
    ∃ i : Fin 6, t = (-(u ^ (i.val + 1))) % (|z| ^ q) := by
  have hd : (ℓ : ℤ) ∣ z := by
    rw [← dvd_abs, hz]
    exact dvd_pow_self _ hk.ne'
  have hM : (ℓ : ℤ) ^ (k * q) = |z| ^ q := by rw [hz, pow_mul]
  obtain ⟨i, hi, hi', he⟩ := hs.local_powers hl hl7 (Nat.mul_pos hk hq) hd
    (dvd_of_eq hM) (by rw [hM]; exact hu) hu1
  have ht := he.neg
  rw [neg_neg, hM] at ht
  change t % (|z| ^ q) = (-(u ^ i)) % (|z| ^ q) at ht
  rw [Int.emod_eq_of_lt hs.1 hs.2.1] at ht
  refine ⟨⟨i - 1, by omega⟩, ?_⟩
  simpa only [Nat.sub_add_cancel hi] using ht

/-- Each of the six canonical residues reconstructs outside the strict bound. -/
def sixTooLarge (n u : ℤ) : Bool :=
  decide (∀ i : Fin 6,
    330000 ≤ |(Section9.reconstruct n ((-(u ^ (i.val + 1))) % n) 330000).1|)

theorem base_certificate {x y z u : ℤ} {q ε ℓ k : ℕ}
    (hs : IsSolution 7 x y z ε q) (hn : |y| < x) (hx : x < 330000)
    (hl : ℓ.Prime) (hl7 : ℓ ≠ 7) (hk : 0 < k)
    (hz : |z| = (ℓ : ℤ)^k) (hbig : 2 * (330000 : ℤ)^2 < ((ℓ : ℤ)^k)^q)
    (hu : u^7 ≡ 1 [ZMOD ((ℓ : ℤ)^k)^q]) (hu1 : ¬ (ℓ : ℤ) ∣ u - 1)
    (hc : sixTooLarge (((ℓ : ℤ)^k)^q) u = true) : False := by
  rw [← hz] at hbig hu hc
  obtain ⟨t, ht, he⟩ := exists_reconstruction hs hn hx hbig
  obtain ⟨i, hi⟩ := ht.six_powers (lt_trans (by decide) hs.hn) hl hl7 hk hz hu hu1
  unfold sixTooLarge at hc
  have hbound := of_decide_eq_true hc i
  rw [← hi, he] at hbound
  have hpos := (abs_nonneg y).trans_lt hn
  exact not_le.mpr hx (by simpa only [abs_of_pos hpos] using hbound)

end CyclotomicForms.Section8
