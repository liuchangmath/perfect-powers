import CyclotomicForms.Section9.FastTable
import CyclotomicForms.Section9.ShortCert

/-!
# §9. Short vectors for a pair of prime powers

For each pair of local fifth roots we use the unreduced CRT expression.
There is no modular reduction of this slope in the certificate checker.
The radius is checked against the full base even when the two selected
powers account for only part of the modulus.
-/

namespace CyclotomicForms.Section9

/-- The witness for exponents `i, j ∈ {1,2,3,4}` is at zero-based position
`(i - 1) * 4 + (j - 1)`.  The primality of `p` and `r` is checked separately. -/
def pairOK (b : ℤ) (q p m r k : ℕ) (B u v c : ℤ) (ws : List (ℤ × ℤ)) : Bool :=
  decide (0 ≤ B ∧ B ^ 4 ≤ 10 * b ^ q ∧ 10 * b ^ q < (B + 1) ^ 4 ∧
    p ≠ 5 ∧ 0 < m ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ^ m ∣ b ^ q ∧
    u ^ 5 ≡ 1 [ZMOD (p : ℤ) ^ m] ∧ ¬ (p : ℤ) ∣ u - 1 ∧
    r ≠ 5 ∧ 0 < k ∧ (r : ℤ) ∣ b ∧ (r : ℤ) ^ k ∣ b ^ q ∧
    v ^ 5 ≡ 1 [ZMOD (r : ℤ) ^ k] ∧ ¬ (r : ℤ) ∣ v - 1 ∧
    c ≡ 1 [ZMOD (p : ℤ) ^ m] ∧ c ≡ 0 [ZMOD (r : ℤ) ^ k] ∧ ws.length = 16) &&
  ws.zipIdx.all fun w =>
    shortCheck ((p : ℤ) ^ m * (r : ℤ) ^ k) B
      (-(u ^ (w.2 / 4 + 1) * c + v ^ (w.2 % 4 + 1) * (1 - c))) w.1

private theorem pair_congruence {t n m u v c : ℤ} {i j : ℕ}
    (h₁ : -t ≡ u ^ i [ZMOD n]) (h₂ : -t ≡ v ^ j [ZMOD m])
    (hc : c ≡ 1 [ZMOD n]) (hc' : c ≡ 0 [ZMOD m]) :
    IsCoprime n m ∧ -(u ^ i * c + v ^ j * (1 - c)) ≡ t [ZMOD n * m] := by
  have hcop : IsCoprime n m := by
    obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp hc
    obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp hc'
    exact ⟨a, -b, by linear_combination hb - ha⟩
  have h₃ : -t ≡ u ^ i * c + v ^ j * (1 - c) [ZMOD n] := by
    apply h₁.trans
    simpa using ((Int.ModEq.refl (u ^ i)).mul hc).symm.add
      ((Int.ModEq.refl (v ^ j)).mul ((Int.ModEq.refl 1).sub hc)).symm
  have h₄ : -t ≡ u ^ i * c + v ^ j * (1 - c) [ZMOD m] := by
    apply h₂.trans
    simpa using ((Int.ModEq.refl (u ^ i)).mul hc').symm.add
      ((Int.ModEq.refl (v ^ j)).mul ((Int.ModEq.refl 1).sub hc')).symm
  have he : -t ≡ u ^ i * c + v ^ j * (1 - c) [ZMOD n * m] :=
    Int.modEq_iff_dvd.mpr (hcop.mul_dvd (Int.modEq_iff_dvd.mp h₃) (Int.modEq_iff_dvd.mp h₄))
  exact ⟨hcop, by simpa only [neg_neg] using he.neg.symm⟩

section
variable {x y n t B : ℤ}

private theorem reject_pair_short {w : ℤ × ℤ} (hn : 0 < n) (hx : x ≠ 0)
    (hx' : |x| ≤ B) (hy : |y| ≤ B)
    (hxy : x * t ≡ y [ZMOD n]) (h : shortCheck n B t w) : False := by
  obtain ⟨d,c⟩ := w
  simp only [shortCheck, decide_eq_true_eq] at h
  obtain ⟨hg,hd,hb⟩ := h
  let r := d*t + c*n
  have hdet : d*y - x*r = 0 := by
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hxy
    have hv : n ∣ d*y - x*r := by
      refine ⟨d*k - x*c, ?_⟩
      unfold r
      linear_combination d*hk
    have hs : |d*y-x*r| < n := by
      refine (abs_sub _ _).trans_lt ?_
      rw [abs_mul,abs_mul,mul_comm |x|]
      exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg d))
        (mul_le_mul_of_nonneg_left hx' (abs_nonneg r))) (by rw [← add_mul]; exact hb)
    by_contra he
    exact not_le_of_gt hs (Int.le_of_dvd (abs_pos.mpr he) ((dvd_abs _ _).mpr hv))
  obtain ⟨k,hk,_⟩ := lattice_multiple hn.ne' (Int.isCoprime_iff_gcd_eq_one.mpr hg)
      (show r = d*t + c*n from rfl) hxy hdet
  have hk' : k ≠ 0 := by intro he; simp [he] at hk; exact hx hk
  rw [hk,abs_mul] at hx'
  exact not_le_of_gt hd ((le_mul_of_one_le_left (abs_nonneg d)
    (show 1 ≤ |k| by have := abs_pos.mpr hk'; omega)).trans hx')

end

theorem reject_pair {x y z B u v c : ℤ} {ε q p m r k : ℕ} {ws : List (ℤ × ℤ)}
    (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|)
    (hp : p.Prime) (hr : r.Prime)
    (hc : pairOK |z| q p m r k B u v c ws = true) : False := by
  simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hb, hl, hupp, hp5, hm, hd, hM, hu, hu',
    hr5, hk, hd', hN, hv, hv', hc, hc', hlen⟩, hrows⟩ := hc
  have hz : 0 < |z| ^ q := pow_pos (abs_pos.mpr hs.z_ne_zero) _
  have h₁ := (le_radius hz.le hb).mpr hl
  have h₂ : ¬ B + 1 ≤ radius (|z| ^ q) :=
    mt (le_radius hz.le (by omega : 0 ≤ B + 1)).mp (not_le.mpr hupp)
  have hB : B = radius (|z| ^ q) := by omega
  obtain ⟨s, b, hsb⟩ := coprime_power hs
  let t := s * y % (|z| ^ q)
  have hxy : x * t ≡ y [ZMOD |z| ^ q] := by
    refine ((Int.mod_modEq _ _).mul_left x).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨b * y, by linear_combination -y * hsb⟩
  have ht := slope_of_congruence hs (Int.emod_nonneg _ hz.ne') (Int.emod_lt_of_pos _ hz) hxy
  obtain ⟨i, hi, hi', hu''⟩ := ht.local_powers hp hp5 hm ((dvd_abs _ _).mp hd) hM hu hu'
  obtain ⟨j, hj, hj', hv''⟩ := ht.local_powers hr hr5 hk ((dvd_abs _ _).mp hd') hN hv hv'
  obtain ⟨hcop, he⟩ := pair_congruence hu'' hv'' hc hc'
  have hcrt := (he.mul_left x).trans (hxy.of_dvd (hcop.mul_dvd hM hN))
  let a := (i - 1) * 4 + (j - 1)
  have ha : a < ws.zipIdx.length := by rw [List.length_zipIdx, hlen]; unfold a; omega
  have hrow := List.all_eq_true.mp hrows _ (List.getElem_mem ha)
  rw [List.getElem_zipIdx, zero_add] at hrow
  dsimp only at hrow
  rw [show a / 4 + 1 = i by unfold a; omega, show a % 4 + 1 = j by unfold a; omega,
    hB] at hrow
  obtain ⟨hx, hy⟩ := max_le_iff.mp (solution_box hs hn).1
  exact reject_pair_short
    (mul_pos (pow_pos (by exact_mod_cast hp.pos) _) (pow_pos (by exact_mod_cast hr.pos) _))
    hs.x_ne_zero hx hy hcrt hrow

end CyclotomicForms.Section9
