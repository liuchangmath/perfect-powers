import CyclotomicForms.Section9.Vector11

/-!
# §9. Two prime-power factors at exponent eleven

The two lifted fifth roots give sixteen ordered pairs of local slopes.
Swapping the two solution coordinates inverts both roots. Thus eight
short-vector checks, all in the natural numbers, suffice.
-/
namespace CyclotomicForms.Section9.Double11
open Vector11

private def word (s offset width : ℕ) : ℕ :=
  (s >>> offset) &&& (2 ^ width - 1)

private def localOK (b p m u : ℕ) : Bool :=
  Packed11.primeOK p && decide (p ≠ 5 ∧ 0 < m ∧ p ∣ b ∧ p ^ m ∣ b ^ 11 ∧
    u ^ 5 ≡ 1 [MOD p ^ m] ∧ ¬ 1 ≡ u [MOD p])

private def slope (n u v c i j : ℕ) : ℕ :=
  u ^ i * c + v ^ j * (n + 1 - c)

private def check8 (n B u v c s : ℕ) : Bool :=
  let f := fun i j a => vec n B (slope n u v c i j) (word s a 204)
  f 1 1 940 && f 1 2 1144 && f 1 3 1348 && f 1 4 1552 &&
  f 2 1 1756 && f 2 2 1960 && f 2 3 2164 && f 2 4 2368

private def dataOK (b p m r k B u v c s : ℕ) : Bool :=
  let n := p ^ m * r ^ k
  localOK b p m u && localOK b r k v &&
    decide (B ^ 4 ≤ 10 * b ^ 11 ∧ 10 * b ^ 11 < (B + 1) ^ 4 ∧
      c ≤ n + 1 ∧ c ≡ 1 [MOD p ^ m] ∧ c ≡ 0 [MOD r ^ k]) &&
    check8 n B u v c s

/-- One 2572-bit record, with no tag. From the low end the fields are
`p,e-1,r,g-1,B,u,v,c` of widths 25,3,25,3,68,272,272,272, then eight
204-bit denominators in lexicographic order. The two prime powers have
exponents `11*e` and `11*g`. -/
def valid (b s : ℕ) : Bool :=
  dataOK b (word s 0 25) (11 * (word s 25 3 + 1))
    (word s 28 25) (11 * (word s 53 3 + 1))
    (word s 56 68) (word s 124 272) (word s 396 272) (word s 668 272) s

private theorem choose_root {x y z t : ℤ} {p m u : ℕ}
    (hs : IsSlope z 11 t) (hxy : x * t ≡ y [ZMOD |z| ^ 11])
    (h : localOK z.natAbs p m u = true) :
    0 < p ^ m ∧ (u : ℤ) ^ 5 ≡ 1 [ZMOD ↑(p ^ m)] ∧
    ∃ i : ℕ, 0 < i ∧ i < 5 ∧ -(x * (u : ℤ) ^ i) ≡ y [ZMOD ↑(p ^ m)] := by
  simp only [localOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hP, h5, hm, hd, hM, hu, hu'⟩ := h
  have hp := Packed11.prime_sound hP
  have hd' : (p : ℤ) ∣ |z| := by simpa using Int.natCast_dvd_natCast.mpr hd
  have hM' : (p : ℤ) ^ m ∣ |z| ^ 11 := by simpa using Int.natCast_dvd_natCast.mpr hM
  have hut : (u : ℤ) ^ 5 ≡ 1 [ZMOD (p : ℤ) ^ m] := by
    simpa using Int.natCast_modEq_iff.mpr hu
  have hne : ¬ (p : ℤ) ∣ (u : ℤ) - 1 := by
    intro he
    exact hu' (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by simpa using he)))
  obtain ⟨i, hi, hi', he⟩ := hs.local_powers hp h5 hm ((dvd_abs _ _).mp hd') hM' hut hne
  refine ⟨pow_pos hp.pos _, by simpa using hut, i, hi, hi', ?_⟩
  rw [Int.natCast_pow]
  have he' := (he.symm.mul_left x).neg
  rw [mul_neg, neg_neg] at he'
  exact he'.trans (hxy.of_dvd hM')

private theorem invert {x y u n : ℤ} {i : ℕ}
    (hi : i < 5) (hu : u ^ 5 ≡ 1 [ZMOD n])
    (he : -(x * u ^ i) ≡ y [ZMOD n]) :
    -(y * u ^ (5 - i)) ≡ x [ZMOD n] := by
  have h := (he.symm.mul_right (u ^ (5 - i))).neg
  rw [neg_mul, neg_neg, mul_assoc, ← pow_add, Nat.add_sub_of_le hi.le] at h
  exact h.trans (by simpa using hu.mul_left x)

private theorem crt {x y : ℤ} {P R u v c i j : ℕ}
    (hc : c ≤ P * R + 1) (hP : c ≡ 1 [MOD P]) (hR : c ≡ 0 [MOD R])
    (hu : -(x * (u : ℤ) ^ i) ≡ y [ZMOD (P : ℤ)])
    (hv : -(x * (v : ℤ) ^ j) ≡ y [ZMOD (R : ℤ)]) :
    -(x * (slope (P * R) u v c i j : ℤ)) ≡ y [ZMOD (↑(P * R) : ℤ)] := by
  have h1 : (c : ℤ) ≡ 1 [ZMOD (P : ℤ)] := by simpa using Int.natCast_modEq_iff.mpr hP
  have h0 : (c : ℤ) ≡ 0 [ZMOD (R : ℤ)] := by simpa using Int.natCast_modEq_iff.mpr hR
  have hcop : IsCoprime (P : ℤ) (R : ℤ) := by
    obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp h1
    obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp h0
    exact ⟨a, -b, by linear_combination hb - ha⟩
  have nP : (P : ℤ) * R ≡ 0 [ZMOD (P : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have nR : (P : ℤ) * R ≡ 0 [ZMOD (R : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have tP : (slope (P * R) u v c i j : ℤ) ≡ (u : ℤ) ^ i [ZMOD (P : ℤ)] := by
    unfold slope
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_sub hc]
    simpa using (h1.mul_left ((u : ℤ) ^ i)).add
      ((((nP.add (Int.ModEq.refl 1)).sub h1)).mul_left ((v : ℤ) ^ j))
  have tR : (slope (P * R) u v c i j : ℤ) ≡ (v : ℤ) ^ j [ZMOD (R : ℤ)] := by
    unfold slope
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_sub hc]
    simpa using (h0.mul_left ((u : ℤ) ^ i)).add
      ((((nR.add (Int.ModEq.refl 1)).sub h0)).mul_left ((v : ℤ) ^ j))
  rw [Int.natCast_mul]
  exact Int.modEq_iff_dvd.mpr (hcop.mul_dvd
    (Int.modEq_iff_dvd.mp ((tP.mul_left x).neg.trans hu))
    (Int.modEq_iff_dvd.mp ((tR.mul_left x).neg.trans hv)))

private theorem pick {n B u v c s i j : ℕ}
    (h : check8 n B u v c s = true)
    (hi : 0 < i) (hi' : i ≤ 2) (hj : 0 < j) (hj' : j < 5) :
    ∃ d, vec n B (slope n u v c i j) d = true := by
  simp only [check8, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h11, h12⟩, h13⟩, h14⟩, h21⟩, h22⟩, h23⟩, h24⟩ := h
  interval_cases i <;> interval_cases j
  · exact ⟨_, h11⟩
  · exact ⟨_, h12⟩
  · exact ⟨_, h13⟩
  · exact ⟨_, h14⟩
  · exact ⟨_, h21⟩
  · exact ⟨_, h22⟩
  · exact ⟨_, h23⟩
  · exact ⟨_, h24⟩

private theorem data_sound {x y z : ℤ} {ε p m r k B u v c s : ℕ}
    (hs : IsSolution 5 x y z ε 11) (hn : |x| ≠ |y|)
    (h : dataOK z.natAbs p m r k B u v c s = true) : False := by
  simp only [dataOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hu, hv⟩, hl, hh, hc, hP, hR⟩, hcheck⟩ := h
  have hz : 0 < |z| ^ 11 := pow_pos (abs_pos.mpr hs.z_ne_zero) _
  have hlo : (B : ℤ) ^ 4 ≤ 10 * |z| ^ 11 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hl
  have hhi : 10 * |z| ^ 11 < ((B : ℤ) + 1) ^ 4 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hh
  have h₁ := (le_radius hz.le (Int.natCast_nonneg B)).mpr hlo
  have h₂ : ¬ (B : ℤ) + 1 ≤ radius (|z| ^ 11) :=
    mt (le_radius hz.le (by positivity : (0 : ℤ) ≤ B + 1)).mp (not_le.mpr hhi)
  have hB : radius (|z| ^ 11) = B := by omega
  have hbound := (solution_box hs hn).1
  rw [hB] at hbound
  obtain ⟨hx, hy⟩ := max_le_iff.mp hbound
  obtain ⟨a,b,hab⟩ := coprime_power hs
  let t := a * y % (|z| ^ 11)
  have hxy : x * t ≡ y [ZMOD |z| ^ 11] := by
    refine ((Int.mod_modEq _ _).mul_left x).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨b * y, by linear_combination -y * hab⟩
  have ht := slope_of_congruence hs (Int.emod_nonneg _ hz.ne') (Int.emod_lt_of_pos _ hz) hxy
  obtain ⟨hp, hu5, i, hi, hi', hau⟩ := choose_root ht hxy hu
  obtain ⟨hr, hv5, j, hj, hj', hav⟩ := choose_root ht hxy hv
  by_cases hi2 : i ≤ 2
  · obtain ⟨_, hw⟩ := pick hcheck hi hi2 hj hj'
    exact clear_slope (mul_pos hp hr) hs.x_ne_zero hx hy (crt hc hP hR hau hav) hw
  obtain ⟨_, hw⟩ := pick (i := 5 - i) (j := 5 - j) hcheck
    (by omega) (by omega) (by omega) (by omega)
  exact clear_slope (mul_pos hp hr) hs.y_ne_zero hy hx
    (crt hc hP hR (invert hi' hu5 hau) (invert hj' hv5 hav)) hw

theorem sound {x y z : ℤ} {ε s : ℕ} (hs : IsSolution 5 x y z ε 11)
    (hn : |x| ≠ |y|) (h : valid z.natAbs s = true) : False :=
  data_sound hs hn h

end CyclotomicForms.Section9.Double11
