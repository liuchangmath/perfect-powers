import CyclotomicForms.Section9.Packed11

/-! A short primitive vector checked entirely by natural-number operations. -/
namespace CyclotomicForms.Section9.Vector11

def vec (n B t d : ℕ) : Bool :=
  let r := d*t%n
  decide (B < d ∧ Nat.gcd d r = 1 ∧ (d+r)*B < n)

theorem clear_slope {x y : ℤ} {n B t d : ℕ} (hn : 0 < n) (hx : x ≠ 0)
    (hx' : |x| ≤ (B : ℤ)) (hy : |y| ≤ (B : ℤ))
    (hxy : -(x * (t : ℤ)) ≡ y [ZMOD (n : ℤ)]) (h : vec n B t d = true) : False := by
  let r := d*t%n
  have hh : B < d ∧ Nat.gcd d r = 1 ∧ (d+r)*B < n := of_decide_eq_true h
  have hr : (r : ℤ) ≡ (d:ℤ) * t [ZMOD (n:ℤ)] := by
    unfold r
    rw [Int.natCast_emod, Int.natCast_mul]
    exact Int.mod_modEq _ _
  have hdv : (n:ℤ) ∣ (d:ℤ)*y + x*(r:ℤ) := by
    have hm := ((hxy.symm.mul_left (d:ℤ)).add (hr.mul_left x))
    rw [show (d:ℤ) * -(x * t) + x*(d*t) = 0 by ring] at hm
    simpa using Int.modEq_iff_dvd.mp hm.symm
  have hsz : |(d:ℤ)*y + x*(r:ℤ)| < (n:ℤ) := by
    apply (abs_add_le ..).trans_lt
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, mul_comm |x|]
    have h1 := mul_le_mul_of_nonneg_left hy (Int.natCast_nonneg d)
    have h2 := mul_le_mul_of_nonneg_left hx' (Int.natCast_nonneg r)
    apply (add_le_add h1 h2).trans_lt
    rw [← add_mul]
    exact_mod_cast hh.2.2
  have hz : (d:ℤ)*y + x*(r:ℤ) = 0 := by
    by_contra hne
    exact not_le_of_gt hsz (Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdv))
  have hcop : IsCoprime (d:ℤ) (r:ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using hh.2.1
  have hxD : (d:ℤ) ∣ x := by
    obtain ⟨a,b,ha⟩ := hcop
    exact ⟨a*x-b*y,by linear_combination -x*ha + b*hz⟩
  have hle := Int.le_of_dvd (abs_pos.mpr hx) ((dvd_abs _ _).mpr hxD)
  exact not_lt_of_ge (hle.trans hx') (by exact_mod_cast hh.1)

end CyclotomicForms.Section9.Vector11
