import CyclotomicForms.Section10.PureBox

/-! The pure fifth-power factor forces even quadratic coordinates.
The half coordinates then satisfy a smaller rectangular bound. -/

namespace CyclotomicForms.Section10
open Section11.Residue FifthResidue

variable {x y a b : ℤ} {j : ℕ} {v : Fin 4 → ℤ}

theorem FifthFactor.pure_coordinates (hf : FifthFactor x y j 0 0 v) :
    V.mk x y 0 0 = (prefactor 0 j 0).prod (fifth (ofCoeffs v)) := by
  obtain ⟨ζ,hζ,he⟩ := hf
  apply ext_at hζ
  intro i
  have hw := hζ.pow_of_coprime (i.val + 1) (by fin_cases i <;> decide)
  have h := he i
  dsimp only [pow_zero,one_mul,mul_one] at h
  have hxy : (V.mk x y 0 0).atRoot (ζ^(i.val+1)) =
      (x : ℂ) + ζ^(i.val+1) * y := by simp [V.atRoot, mul_comm]
  have hw' : (V.mk 0 1 0 0).atRoot (ζ^(i.val+1)) = ζ^(i.val+1) := by simp [V.atRoot]
  rw [hxy,h]
  simp only [prefactor,fifth,prod_at hw,power_at hw,factor_at hw,hw',ofCoeffs_at]
  simp only [pow_zero,zpow_natCast,one_mul,mul_one]
  ring

namespace PureEven

private def rel (x y : V) : Prop :=
  x.a ≡ y.a [ZMOD 2] ∧ x.b ≡ y.b [ZMOD 2] ∧ x.c ≡ y.c [ZMOD 2] ∧ x.d ≡ y.d [ZMOD 2]

private theorem prod {u u' w w' : V} (h : rel u u') (k : rel w w') :
    rel (u.prod w) (u'.prod w') := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨k₁,k₂,k₃,k₄⟩ := k
  simp only [rel,V.prod]
  repeat' first | assumption | constructor | apply Int.ModEq.sub | apply Int.ModEq.add |
    apply Int.ModEq.mul

private theorem test :
    ∀ i a b c d : Fin 2, let w := (V.mk a b c d)
      2 ∣ ((prefactor 0 i 0).prod (fifth w)).c → 2 ∣ numB w.coeffs := by decide +kernel

private def rem (n : ℤ) : Fin 2 := ⟨(n%2).toNat,by omega⟩

private theorem reduction (n : ℤ) : n ≡ ((rem n).val : ℤ) [ZMOD 2] := by
  unfold rem Int.ModEq
  dsimp only
  omega

theorem b_even (hf : FifthFactor x y j 0 0 v) (hj : j = 0 ∨ j = 1) : 2 ∣ numB v := by
  let w := V.mk (rem (v 0)) (rem (v 1)) (rem (v 2)) (rem (v 3))
  have h : rel (ofCoeffs v) w := ⟨reduction _, reduction _, reduction _, reduction _⟩
  have h2 := prod h h
  have h5 : rel (fifth (ofCoeffs v)) (fifth w) := prod (prod h2 h2) h
  have hp : rel (prefactor 0 j 0) (prefactor 0 j 0) := ⟨.refl _,.refl _,.refl _,.refl _⟩
  have hc := (prod hp h5).2.2.1
  rw [show ((prefactor 0 j 0).prod (fifth (ofCoeffs v))).c = 0 from
    congrArg V.c hf.pure_coordinates.symm] at hc
  have hw := test ⟨j,by omega⟩ (rem (v 0)) (rem (v 1)) (rem (v 2)) (rem (v 3))
    (Int.modEq_zero_iff_dvd.mp hc.symm)
  have hn : numB v ≡ numB w.coeffs [ZMOD 2] := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := h
    exact (((h₀.mul h₁).add (h₁.mul h₂)).add (h₂.mul h₃)).sub
      (((h₀.mul h₂).add (h₀.mul h₃)).add (h₁.mul h₃))
  exact Int.modEq_zero_iff_dvd.mp (hn.trans (Int.modEq_zero_iff_dvd.mpr hw))

end PureEven

theorem FifthFactor.pure_even (hf : FifthFactor x y j 0 0 v) (hj : j = 0 ∨ j = 1) :
    2 ∣ numA v ∧ 2 ∣ numB v := by
  have hb := PureEven.b_even hf hj
  refine ⟨?_,hb⟩
  unfold numA numB at *
  omega

/-- Positivity of 75(M₀+M₁)−64a⁵ on the narrow cone. -/
private theorem fifth_cone (ha : 0 < a) (hn : 11*|b| < a) :
    64*a^5 ≤ 75*(M₀ a b + M₁ a b) := by
  have h1 : 0 ≤ 11*a^2 + 375*a*b + 3200*b^2 := by
    linarith only [sq_nonneg (22*a+375*b),sq_nonneg b]
  have h2 : 0 ≤ 550*a^2 + 3750*a*b + 9000*b^2 := by
    linarith only [sq_nonneg (4*a+15*b),sq_nonneg a,sq_nonneg b]
  have h3 : 0 ≤ a+5*b := by linarith only [neg_le_abs b,hn,ha]
  rw [← sub_nonneg, show 75*(M₀ a b + M₁ a b) - 64*a^5 =
    a^3*(11*a^2 + 375*a*b + 3200*b^2) +
    a*b^2*(550*a^2 + 3750*a*b + 9000*b^2) +
    375*b^4*(a+5*b) by unfold M₀ M₁ Q; ring]
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) h1)
    (mul_nonneg (by positivity) h2)) (mul_nonneg (by positivity) h3)

theorem PureNorm.fifth_le (hp : PureNorm x y a b) (ha : 0 < a) (hy : |y| < x) :
    a^5 ≤ 75*x^2 := by
  have h := fifth_cone ha (hp.narrow_cone ha)
  rw [hp.identities.1,hp.identities.2] at h
  have ht := pow_le_pow_left₀ (abs_nonneg _) hy.le 2
  rw [sq_abs] at ht
  linarith only [h,ht]

open Real in
theorem PureNorm.sharp_box (hp : PureNorm x y a b) (ha : 0 < a) (hy : |y| < x)
    (hH : log x < 78.43) : a < 10^14 := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hx : 0 < (x:ℝ) := by exact_mod_cast (abs_nonneg _).trans_lt hy
  have hR : (a:ℝ)^5 ≤ (3*5^2) * (x:ℝ)^2 := by
    exact_mod_cast show a^5 ≤ (3*5^2) * x^2 from hp.fifth_le ha hy
  have hlog := log_le_log (pow_pos ha' _) hR
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow] at hlog
  norm_num at hlog
  have hu : log (a:ℝ) < log (10^14) := by
    rw [show (10:ℝ) = 2*5 by norm_num,log_pow,log_mul (by positivity) (by positivity)]
    norm_num
    linarith only [hlog,hH,log_two_gt_d9,log_five_gt_d9,log_three_lt_d9]
  exact_mod_cast (log_lt_log_iff ha' (by positivity)).mp hu

theorem pure_half_box (hy : |y| < x) (hH : Real.log x < 78.43)
    (hc : Coefficients a b) (hp : PureNorm x y a b) (ha : 2 ∣ a) (hb : 2 ∣ b) :
    0 < a / 2 ∧ a / 2 < 50000000000000 ∧ |b / 2| < 4550000000000 := by
  have h := hp.sharp_box hc.pos hy hH
  have hn := hp.narrow_cone hc.pos
  have hL := neg_le_abs b
  have hR := le_abs_self b
  rw [abs_lt]
  omega

/-- Retain the actual pure factor and its coefficients when eliminating the two
non-pure branches. The modulo-25 alternatives separate them for a primitive pair. -/
theorem fifth_pure_factor {z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 5)
    (hn : |x| ≠ |y|) :
    ε = 0 ∧ ∃ (j : ℕ) (v : Fin 4 → ℤ), FifthFactor x y j 0 0 v ∧ (j=0 ∨ j=1) ∧
      Coefficients (numA v) (numB v) ∧ PureNorm x y (numA v) (numB v) ∧
      2 ∣ numA v ∧ 2 ∣ numB v ∧ (25 ∣ y ∨ 25 ∣ x) ∧
      (numA v)^2-5*(numB v)^2 = 4*|z| := by
  obtain ⟨rfl,_,_,_,_,_,hdiv⟩ := fifth_pure_only hs hn
  obtain ⟨j,k,v,hj,hk,hf⟩ := fifth_descent hs
  have he : k = 0 ∧ (j = 0 ∨ j = 1) := by
    rcases fifth_filter hs hj hk hf with h|h|h|h
    · exact ⟨h.2.1,.inl h.2.2.1⟩
    · exact ⟨h.2.1,.inr h.2.2.1⟩
    · have hd := h.2.2.2
      have hp : ¬ (25:ℤ) ∣ x ∨ ¬ (25:ℤ) ∣ y := by
        by_contra! hu
        have hg := Int.dvd_gcd (c:=25) hu.1 hu.2
        rw [hs.hcop] at hg
        omega
      omega
    · omega
  obtain ⟨rfl,hj'⟩ := he
  have hp : PureNorm x y (numA v) (numB v) := by simpa [PureNorm] using hf.norm_pair
  obtain ⟨ha,heq⟩ := norm_numerator hs (.inl ⟨rfl,.inl hp⟩)
  have hc := coefficients_of_norm hs ha heq (.inr (.inr hp))
  obtain ⟨ha',hb'⟩ := hf.pure_even hj'
  exact ⟨rfl,j,v,hf,hj',hc,hp,ha',hb',hdiv,heq⟩

end CyclotomicForms.Section10
