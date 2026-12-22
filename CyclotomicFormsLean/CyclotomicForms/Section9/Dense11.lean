import CyclotomicForms.Section9.Double11
namespace CyclotomicForms.Section9.Dense11
open Vector11 MidTable
def word (s offset width : ℕ) : ℕ :=
  (s >>> offset) &&& (2 ^ width - 1)

def checkOne (b p e B u d g : ℕ) : Bool :=
  let n := p^(11*e)
  Packed11.primeOK p && decide (5 < p ∧ 0 < e ∧ b % p = 0 ∧ b^11 % n = 0 ∧
    10*b^11 < B^4 ∧ u^5 % n = 1 ∧ u%p ≠ 1) && vec n B u d && vec n B (u^2) g

def one (b s : ℕ) : Bool :=
  checkOne b (word s 13 25) (word s 38 3 + 1) (word s 41 68)
    (word s 109 272) (word s 381 110) (word s 491 110)

private theorem flip {x y u n : ℤ} {i j : ℕ}
    (h : -(x*u^i) ≡ y [ZMOD n]) (h5 : u^5 ≡ 1 [ZMOD n]) (hij : i+j=5) :
    -(y*u^j) ≡ x [ZMOD n] := by
  apply ((h.symm.mul_right (u^j)).neg).trans
  rw [neg_mul, neg_neg, mul_assoc, ← pow_add, hij]
  simpa only [mul_one] using h5.mul_left x

variable {x y z : ℤ} {ε p e B u d g : ℕ}

theorem checkOne_sound (hs : IsSolution 5 x y z ε 11) (hn : |x| ≠ |y|)
    (h : checkOne z.natAbs p e B u d g = true) : False := by
  simp only [checkOne,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,hp5,he,hd,hm,hB,hu,h1⟩,hD⟩,hG⟩ := h
  have hp' := Packed11.prime_sound hp
  have hpe : 0 < 11*e := by omega
  have hnp : 0 < p^(11*e) := pow_pos hp'.pos _
  have htop : 1 < p^(11*e) := one_lt_pow₀ hp'.one_lt hpe.ne'
  have h5 : (u:ℤ)^5 ≡ 1 [ZMOD (p:ℤ)^(11*e)] := by
    have hu' : u^5 ≡ 1 [MOD p^(11*e)] := hu.trans (Nat.mod_eq_of_lt htop).symm
    exact_mod_cast hu'
  have hu1 : ¬ (p:ℤ) ∣ (u:ℤ)-1 := by
    intro hu'
    have hf : u ≡ 1 [MOD p] := by
      have := (Int.modEq_iff_dvd.mpr hu').symm
      exact_mod_cast this
    exact h1 (Eq.trans hf (Nat.mod_eq_of_lt hp'.one_lt))
  have hpz : (p:ℤ) ∣ z := by
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact Nat.dvd_of_mod_eq_zero hd
  have hM : (p:ℤ)^(11*e) ∣ |z|^11 := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast Nat.dvd_of_mod_eq_zero hm
  have hz : 0 < |z|^11 := pow_pos (abs_pos.mpr hs.z_ne_zero) _
  have hbox : max |x| |y| ≤ (B:ℤ) := by
    apply (solution_box hs hn).1.trans
    have hupp : 10 * |z|^11 < (B:ℤ)^4 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hB
    exact (lt_of_not_ge (mt (le_radius hz.le (Int.natCast_nonneg B)).mp
      (not_le.mpr hupp))).le
  obtain ⟨hx,hy⟩ := max_le_iff.mp hbox
  obtain ⟨s,b,hsb⟩ := coprime_power hs
  let t := s*y % (|z|^11)
  have hxy : x*t ≡ y [ZMOD |z|^11] := by
    refine ((Int.mod_modEq _ _).mul_left x).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨b*y, by linear_combination -y*hsb⟩
  have ht := slope_of_congruence hs (Int.emod_nonneg _ hz.ne') (Int.emod_lt_of_pos _ hz) hxy
  obtain ⟨i,hi,hi',hiu⟩ := ht.local_powers hp' (by omega) hpe hpz hM h5 hu1
  have hh : -(x*(u:ℤ)^i) ≡ y [ZMOD (p:ℤ)^(11*e)] := by
    rw [← mul_neg]
    apply (hiu.symm.neg.mul_left x).trans
    rw [neg_neg]
    exact hxy.of_dvd hM
  interval_cases i
  · exact clear_slope hnp hs.x_ne_zero hx hy (by simpa using hh) hD
  · exact clear_slope hnp hs.x_ne_zero hx hy (by simpa using hh) hG
  · exact clear_slope hnp hs.y_ne_zero hy hx (by simpa using flip (j := 2) hh h5 rfl) hG
  · exact clear_slope hnp hs.y_ne_zero hy hx (by simpa using flip (j := 1) hh h5 rfl) hD

theorem bad (hs : IsSolution 5 x y z ε 11) (hp : p%10 ≠ 1) (hd : z.natAbs % p = 0) :
    False := by
  have aux : ∀ m : ℕ, m ∣ z.natAbs → m ≡ 1 [MOD 10] := by
    apply induction_on_primes
    · intro hl
      exact (hs.z_ne_zero (by simpa using hl)).elim
    · exact fun _ ↦ Nat.ModEq.refl _
    · intro l m hl ih h
      have dl : l ∣ z.natAbs := (dvd_mul_right _ _).trans h
      have dm : m ∣ z.natAbs := (dvd_mul_left _ _).trans h
      have dz : (l : ℤ) ∣ z := by rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
      have hl' : l ≡ 1 [MOD 10] := hs.prime_factor_modEq_one hl dz
      simpa only [one_mul] using hl'.mul (ih dm)
  exact hp (aux p (Nat.dvd_of_mod_eq_zero hd))

/-- Zero denotes the one-factor certificate. One selects a two-factor
certificate. Any larger tag is itself a forbidden divisor of the base. -/
def scan : ℕ → ℕ → ℕ → Bool
 | 0, _, _ => true
 | len+1, i,s =>
   let k := s % 8192
   let b := 10*i+1
   if k = 0 then one b s && scan len (i+1) (s >>> 601)
   else if k = 1 then Double11.valid b (s >>> 13) && scan len (i+1) (s >>> 2585)
   else decide (k % 10 ≠ 1 ∧ b % k = 0) && scan len (i+1) (s >>> 13)

theorem checked {len i s : ℕ} (h : scan len i s = true) : Clear 11 i (i + len) := by
  induction len generalizing i s with
  | zero => intro x y z ε k hs hn he hl hu; omega
  | succ len ih =>
    intro x y z ε k hs hn he hl hu
    have hb : z.natAbs = 10*k+1 := by
      rw [← Int.natCast_natAbs] at he
      exact_mod_cast he
    simp only [scan] at h
    split_ifs at h <;> rw [Bool.and_eq_true] at h
    · by_cases hk : i = k
      · subst k
        have ha := h.1
        rw [← hb] at ha
        exact checkOne_sound hs hn ha
      exact ih h.2 x y z ε k hs hn he (by omega) (by omega)
    · by_cases hk : i = k
      · subst k
        have ha := h.1
        rw [← hb] at ha
        exact Double11.sound hs hn ha
      exact ih h.2 x y z ε k hs hn he (by omega) (by omega)
    · by_cases hk : i = k
      · subst k
        obtain ⟨h1,h2⟩ := of_decide_eq_true h.1
        rw [← hb] at h2
        exact bad hs h1 h2
      exact ih h.2 x y z ε k hs hn he (by omega) (by omega)

end CyclotomicForms.Section9.Dense11
