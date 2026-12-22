import CyclotomicForms.Section9.Composite

/-! An alternative reconstruction certificate for §9. One prime power
dividing the full modulus often suffices. A pair of coefficients (d,c)
defines the short vector (d, d*t+c*n). The determinant forces the
solution to be a multiple of this vector, whose first coordinate is too large. -/

namespace CyclotomicForms.Section9

variable {x y z n t B : ℤ} {ε q : ℕ}

def shortCheck (n B t : ℤ) (w : ℤ × ℤ) : Bool :=
  decide (Int.gcd w.1 w.2 = 1 ∧ B < |w.1| ∧
    (|w.1| + |w.1*t+w.2*n|) * B < n)

private theorem reject_short {w : ℤ × ℤ} (hn : 0 < n) (hx : x ≠ 0)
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

def shortFour (n B u : ℤ) (a b c d : ℤ × ℤ) : Bool :=
  shortCheck n B (-u) a && shortCheck n B (-(u^2)) b &&
  shortCheck n B (-(u^3)) c && shortCheck n B (-(u^4)) d

theorem reject_at_power {p m : ℕ} {u : ℤ} {a b c d : ℤ × ℤ}
    (hs : IsSolution 5 x y z ε q) (hn : |x| ≠ |y|)
    (hp : p.Prime) (hp5 : p ≠ 5) (hm : 0 < m)
    (hd : (p:ℤ) ∣ |z|) (hM : (p:ℤ)^m ∣ |z|^q)
    (hu : u ^ 5 ≡ 1 [ZMOD (p:ℤ)^m]) (hu' : ¬ (p:ℤ) ∣ u-1)
    (hc : shortFour ((p:ℤ)^m) (radius (|z|^q)) u a b c d = true) : False := by
  obtain ⟨s,v,hsv⟩ := coprime_power hs
  have hz : 0 < |z| ^ q := pow_pos (abs_pos.mpr hs.z_ne_zero) _
  let t := s*y % (|z|^q)
  have hxy : x * t ≡ y [ZMOD |z| ^ q] := by
    refine ((Int.mod_modEq _ _).mul_left x).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨v*y, by linear_combination -y * hsv⟩
  have ht := slope_of_congruence hs (Int.emod_nonneg _ hz.ne') (Int.emod_lt_of_pos _ hz) hxy
  obtain ⟨i,h1,h2,he⟩ := ht.local_powers hp hp5 hm ((dvd_abs _ _).mp hd) hM hu hu'
  have hi := he.neg
  rw [neg_neg] at hi
  have hh := (hi.symm.mul_left x).trans (hxy.of_dvd hM)
  obtain ⟨hx,hy⟩ := max_le_iff.mp (solution_box hs hn).1
  have hpos : 0 < (p:ℤ)^m := pow_pos (by exact_mod_cast hp.pos) _
  simp only [shortFour, Bool.and_eq_true] at hc
  have hbad := fun {w} => reject_short (w := w) hpos hs.x_ne_zero hx hy hh
  interval_cases i
  · rw [pow_one] at hbad
    exact hbad hc.1.1.1
  · exact hbad hc.1.1.2
  · exact hbad hc.1.2
  · exact hbad hc.2

end CyclotomicForms.Section9
