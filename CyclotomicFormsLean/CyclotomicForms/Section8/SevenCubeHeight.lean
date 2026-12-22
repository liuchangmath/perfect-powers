import CyclotomicForms.Section8.SevenRational

/-!
# A refined rational comparison at (7,3)

The average over the two signs improves at repeated prime factors of
the base. We keep this as a gain for an arbitrary square divisor d².
We also retain the full gain at the index prime rather than using the
smaller rate for primes of the base.
-/
namespace CyclotomicForms.Section8.SevenCube

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Section2 Section3 Real
noncomputable section

variable {x y z d : ℤ} {ε : ℕ} {ℓ : Nat.Primes} {r : PadicAlgCl ℓ.val}

private theorem rate_at {Q : ℕ} {g : ℝ} (hr : 0 ≤ 1 - 1 / (Q : ℝ)^2)
    (h : (2 + 3 * g)^2 <
      (2 * (0.9646786 + 0.7329972))^2 * (1 - 1 / (Q : ℝ)^2)) :
    g < oddFlagRate Q := by
  have ha : 2 * (0.9646786 + 0.7329972) ≤ 2 * (shortRho + longRho) := by
    linarith only [shortRho_lower, longRho_lower]
  have hb := (show (0 : ℝ) ≤ 2 * (0.9646786 + 0.7329972) by norm_num).trans ha
  have hprod := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha 2) hr
  have hs : 2 + 3 * g < 2 * (shortRho + longRho) * √(1 - 1 / (Q : ℝ)^2) := by
    apply lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hb (sqrt_nonneg _))
    rw [mul_pow, sq_sqrt hr]
    exact h.trans_le hprod
  unfold oddFlagRate
  linarith only [hs]

private theorem rate3 : 0.400389 < oddFlagRate 3 := rate_at (by norm_num) (by norm_num)
private theorem rate6 : 0.449287 < oddFlagRate 6 := rate_at (by norm_num) (by norm_num)

private def G (ε : ℕ) (z d : ℤ) (l : ℕ) : ℝ :=
  1.201167 * (z.natAbs.factorization l : ℝ) + 0.293 * (d.natAbs.factorization l : ℝ) +
    (if l = 7 then 0.626 * (ε : ℝ) else 0) - (if l = 2 then 1 else 0) -
    (if l = 3 then 1/2 else 0)

private theorem square_factor (hz : z ≠ 0) (hd : d^2 ∣ z) (l : ℕ) :
    2 * d.natAbs.factorization l ≤ z.natAbs.factorization l := by
  have hu : d.natAbs^2 ∣ z.natAbs := by
    rw [← Int.natAbs_pow]
    exact Int.natAbs_dvd_natAbs.mpr hd
  have hv := Int.natAbs_ne_zero.mpr hz
  have hh := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hv hu) hv).mpr hu l
  simpa only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using hh

private theorem at_base (hs : IsSolution 7 x y z ε 3) (hd : d^2 ∣ z)
    (hr : r^2 = -(x : PadicAlgCl ℓ.val)^7 / (y : PadicAlgCl ℓ.val)^7)
    (hz : (ℓ.val : ℤ) ∣ z) :
    PairGain ℓ r (G ε z d ℓ.val) := by
  have hv : ℓ.val % 14 = 1 := hs.prime_factor_modEq_one ℓ.property hz
  have hp := ℓ.property.two_le
  have h2 : ℓ.val ≠ 2 := by omega
  have h3 : ℓ.val ≠ 3 := by omega
  have h7 : ℓ.val ≠ 7 := by omega
  have hm : contactOrder ℓ 7 3 ε x y z = 3 * localOrder ℓ z := by
    simp [contactOrder, order_zero (hs.not_dvd_sum ℓ.property hz), h7]
  have hjet := odd_contact_jet hs hr (hs.swap.not_dvd_x ℓ.property hz)
  rw [hm] at hjet
  simp only [G, h2, h3, h7, ↓reduceIte, add_zero, sub_zero]
  change PairGain ℓ r (1.201167 * localOrder ℓ z + 0.293 * localOrder ℓ d)
  have ht := order_pos hs.z_ne_zero hz
  by_cases h : (ℓ.val : ℤ) ∣ d
  · have hd' : 2 * localOrder ℓ d ≤ localOrder ℓ z := by
      unfold localOrder
      exact_mod_cast square_factor hs.z_ne_zero hd ℓ.val
    have h6 : 6 ≤ 3 * localOrder ℓ z := by
      linarith only [hd',order_pos (ne_zero_of_dvd_ne_zero hs.z_ne_zero
        ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd)) h]
    apply pair_active h2 h3 (Q := 6) (by decide) (by simpa using h6) hjet
    linarith only [hd', ht, mul_le_mul_of_nonneg_left rate6.le (by linarith : 0 ≤ 3 * localOrder ℓ z)]
  · apply pair_active h2 h3 (Q := 3) (by decide) (by push_cast; linarith) hjet
    rw [order_zero h]
    linarith only [mul_le_mul_of_nonneg_left rate3.le (by linarith : 0 ≤ 3 * localOrder ℓ z)]

private theorem pair (hs : IsSolution 7 x y z ε 3) (hd : d^2 ∣ z)
    (hr : r^2 = -(x : PadicAlgCl ℓ.val)^7 / (y : PadicAlgCl ℓ.val)^7) :
    PairGain ℓ r (G ε z d ℓ.val) := by
  by_cases hz : (ℓ.val : ℤ) ∣ z
  · exact at_base hs hd hr hz
  have hz0 := order_zero hz
  have hd0 := order_zero (show ¬ (ℓ.val : ℤ) ∣ d from
    fun h => hz ((h.pow (by decide : 2 ≠ 0)).trans hd))
  by_cases he : ℓ.val = 7 ∧ ε = 1
  · have hsum : (ℓ.val : ℤ) ∣ x+y := by rw [he.1]; exact hs.epsilon_eq_one_iff.mp he.2
    have hy := not_dvd_left_of_dvd_sum ℓ.property hs.swap.hcop
      (show (ℓ.val : ℤ) ∣ y+x by rwa [add_comm])
    have hm : 2 ≤ contactOrder ℓ 7 3 ε x y z := by
      unfold contactOrder
      rw [he.2, ite_eq_left he.1, hz0, Nat.cast_one, mul_zero]
      linarith only [order_pos hs.add_ne_zero hsum]
    apply pair_active (by omega) (by omega) (Q := 2) le_rfl (by simpa using hm)
      (odd_contact_jet hs hr hy)
    unfold localOrder at hd0 hz0
    have h2 : ℓ.val ≠ 2 := by omega
    have h3 : ℓ.val ≠ 3 := by omega
    rw [G, hz0, hd0, ite_eq_left he.1, ite_eq_right h2, ite_eq_right h3, he.2, Nat.cast_one]
    rw [he.2] at hm
    linarith only [mul_le_mul hm odd_rate_two.le (by norm_num) (by linarith)]
  have heq : G ε z d ℓ.val = oddGain 7 3 ε z ℓ.val := by
    unfold localOrder at hz0 hd0
    by_cases h7 : ℓ.val = 7
    · have hε := hs.hε.resolve_right (fun h => he ⟨h7,h⟩)
      simp [G, oddGain, hz0, hd0, hε]
    simp [G, oddGain, hz0, hd0, h7]
  rw [heq]
  exact odd_pair hs (by decide) (by decide) hr

private theorem mean_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    ((a+b)/2)^n ≤ (a^n+b^n)/2 := by
  have h := (convexOn_pow (𝕜 := ℝ) n).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (a+b)/2 = (1/2)*a+(1/2)*b by ring]
  linarith only [h]

private theorem mean_logs {a b X Y F : ℝ}
    (hx : 0 < X) (hy : 0 ≤ Y) (ha : 0 < a) (hb : 0 ≤ b)
    (ha' : a^3 = X^7) (hb' : b^3 = Y^7) (hf : 0 < F)
    (hu : X^7 + Y^7 ≤ (X+Y) * F) :
    log (a+b) ≤ log 2 + (7/18)*log F := by
  have h1 := log_le_log (pow_pos (by positivity : 0 < (a+b)/2) 3) (mean_pow ha.le hb 3)
  rw [ha',hb',log_pow,log_div (by positivity) (by norm_num)] at h1
  have h2 := log_le_log (pow_pos (by positivity : 0 < (X+Y)/2) 7) (mean_pow hx.le hy 7)
  rw [log_pow] at h2
  have h3 := log_le_log (by positivity : 0 < (X^7+Y^7)/2)
    (show (X^7+Y^7)/2 ≤ (X+Y)/2 * F by linarith only [hu])
  rw [log_mul (by positivity) hf.ne'] at h3
  push_cast at h1 h2
  linarith only [h1,h2,h3]

private theorem cube_arch (hs : IsSolution 7 x y z ε 3) (hy : |y| < x)
    {a b : Qbar} (ha : a^2 = -(x:Qbar)^7) (hb : b^2 = (y:Qbar)^7)
    (i : Bool) (σ : Qbar →+* ℂ) :
    log (‖σ (signedRoot a i)‖ ^ ((2:ℝ)/Shape.hex.n) + ‖σ b‖ ^ ((2:ℝ)/Shape.hex.n)) ≤
      log 2 + (7/18) * (3 * log (|z|:ℤ) + ε * log 7) := by
  have hx0 := (abs_nonneg y).trans_lt hy
  have hx : 0 < (x:ℝ) := by exact_mod_cast hx0
  have A : ‖σ a‖^2 = (x:ℝ)^7 := by
    rw [← norm_pow, ← map_pow, ha, map_neg, map_pow, map_intCast, norm_neg, norm_pow,
      Complex.norm_intCast, abs_of_nonneg hx.le]
  have B : ‖σ b‖^2 = |(y:ℝ)|^7 := by
    rw [← norm_pow, ← map_pow, hb, map_pow, map_intCast, norm_pow, Complex.norm_intCast]
  have a0 : 0 < ‖σ a‖ := lt_of_le_of_ne (norm_nonneg _) (by
    intro e
    have h := pow_pos hx 7
    rw [← A, ← e] at h
    norm_num at h)
  have he : (x:ℤ)^7 + |y|^7 ≤ (x+|y|) * F 7 x y := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h, add_mul_F hs.hodd]
    have hh : x^6 ≤ F 7 x y := F_lower_neg (by decide) hx0.le h
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy.le 6) (abs_nonneg y)
    have hw := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ x+|y|)
    linarith only [ht,hw]
  have hf : 0 < F 7 x y := by
    have := hs.index_lt_F (by decide) (by rw [abs_of_pos hx0]; exact hy.ne')
    omega
  have hf' : (F 7 x y : ℝ) = (7:ℝ)^ε * (↑(|z|:ℤ):ℝ)^3 := by
    have hw := abs_of_pos hf
    rw [hs.heq, abs_mul, abs_pow, abs_pow] at hw
    norm_num at hw
    rw [hs.heq, ← hw]
    push_cast
    ring
  have h0 : 0 < (↑(|z|:ℤ):ℝ) := by exact_mod_cast abs_pos.mpr hs.z_ne_zero
  have hlog := congrArg log hf'
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, add_comm] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hn : ‖σ (signedRoot a i)‖ = ‖σ a‖ := by cases i <;> simp [signedRoot]
  rw [hn, show (Shape.hex.n:ℝ) = 3 by norm_num [Shape.n], ← hlog]
  refine mean_logs hx (abs_nonneg (y:ℝ)) (by positivity) (by positivity) ?_ ?_
    (by exact_mod_cast hf) (by exact_mod_cast he)
  · rw [← rpow_mul_natCast (norm_nonneg _),
      show (2/3:ℝ)*(↑(3:ℕ):ℝ) = ↑(2:ℕ) by norm_num, rpow_natCast, A]
  · rw [← rpow_mul_natCast (norm_nonneg _),
      show (2/3:ℝ)*(↑(3:ℕ):ℝ) = ↑(2:ℕ) by norm_num, rpow_natCast, B]

private theorem cover (hs : IsSolution 7 x y z ε 3) (hy : |y| < x) (hd : d^2 ∣ z) :
    Envelope .hex 4 (max 9 (log 2 + (7/18) * (3 * log (|z|:ℤ) + ε * log 7)))
      (primes (G ε z d)) 4 := by
  obtain ⟨a,b,ha,hb⟩ := odd_roots 7 x y
  obtain ⟨w,hw⟩ := hex_root
  refine ⟨w, oddRatios (a / b), Bool, inferInstance, inferInstance, signedRoot a, fun _ => b, 0,
    hw, odd_ratios_card _, odd_ratios_stable ha hb w, odd_ratios_good hs ha hb,
    odd_ratio_mem a b, ?_, ?_, fun i σ => (cube_arch hs hy ha hb i σ).trans (le_max_right ..), ?_⟩
  · simp [Function.HasFiniteSupport]
  · simp [primeSum]
  intro ℓ σ
  have hr : (σ a / σ b)^2 = -(x : PadicAlgCl ℓ.val)^7 / (y : PadicAlgCl ℓ.val)^7 := by
    rw [div_pow, ← map_pow, ← map_pow, ha, hb, map_neg, map_pow, map_pow,
      map_intCast, map_intCast]
  obtain ⟨u, v, hu, hv, hsum⟩ := pair hs hd hr
  refine ⟨fun i => if i then u else v, fun i => ⟨?_, (odd_content hs.hcop ha hb ℓ σ i).le⟩, ?_⟩
  · cases i
    · simpa [signedRoot, neg_div] using hv
    · simpa [signedRoot] using hu
  · simpa [Section2.primes, Fintype.sum_bool, odd_content hs.hcop ha hb] using hsum

open Finset

private theorem log_sum (a : ℤ) {s : Finset ℕ} (ha : a.natAbs.factorization.support ⊆ s) :
    ∑ ℓ ∈ s, (a.natAbs.factorization ℓ : ℝ) * log ℓ = log (|a| : ℤ) := by
  rw [← Int.natCast_natAbs, Int.cast_natCast, log_nat_eq_sum_factorization]
  unfold Finsupp.sum
  symm
  apply Finset.sum_subset ha
  intro ℓ _ hℓ
  have he : a.natAbs.factorization ℓ = 0 := Finsupp.notMem_support_iff.mp hℓ
  simp [he]

private theorem delta_sum {s : Finset ℕ} {k : ℕ} (h : k ∈ s) (c : ℝ) :
    ∑ ℓ ∈ s, (if ℓ = k then c else 0) * log ℓ = c * log k := by
  simp [ite_mul, h]

private theorem gain_sum (ε : ℕ) (hz : z ≠ 0) (hd : d^2 ∣ z) :
    ∑ l ∈ oddSupport 7 z, G ε z d l * log l =
      1.201167 * log (|z|:ℤ) + 0.293 * log (|d|:ℤ) +
      0.626 * ε * log 7 - log 2 - log 3 / 2 := by
  have h7 : 7 ∈ oddSupport 7 z := by simp [oddSupport]
  have h2 : 2 ∈ oddSupport 7 z := by simp [oddSupport]
  have h3 : 3 ∈ oddSupport 7 z := by simp [oddSupport]
  have hZ : z.natAbs.factorization.support ⊆ oddSupport 7 z := by
    intro a ha
    simp only [oddSupport, mem_insert]
    exact Or.inr (Or.inr (Or.inr ha))
  have hD : d.natAbs.factorization.support ⊆ oddSupport 7 z := by
    intro a ha
    apply hZ
    simp only [Finsupp.mem_support_iff] at ha ⊢
    have := square_factor hz hd a
    omega
  simp only [G, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib,
    delta_sum h7, delta_sum h2, delta_sum h3]
  simp only [mul_assoc, ← Finset.mul_sum, log_sum z hZ, log_sum d hD]
  push_cast
  ring

theorem comparison (hs : IsSolution 7 x y z ε 3) (hn : |x| ≠ |y|) (hd : d^2 ∣ z) :
    1.201167 * log (|z|:ℤ) + 0.293 * log (|d|:ℤ) + 0.626 * ε * log 7 <
      max 9 (log 2 + (7/18) * (3 * log (|z|:ℤ) + ε * log 7)) + 3.026 := by
  obtain ⟨X,Y,h,_,_,_,hy,_⟩ := hs.normalization hn
  have h0 {l : ℕ} (hl : l ∉ oddSupport 7 z) : G ε z d l = 0 := by
    simp only [oddSupport,mem_insert,not_or,Finsupp.notMem_support_iff] at hl
    have hh := square_factor hs.z_ne_zero hd l
    have hd0 : d.natAbs.factorization l = 0 := by omega
    simp [G,hl.1,hl.2.1,hl.2.2.1,hl.2.2.2,hd0]
  have hb := hex_sum (cover h hy hd) (by norm_num)
    (fun _ hh => odd_support_prime hs.hp hh) (fun hh => h0 hh)
  rw [show (3:ℝ) * (↑(4:ℕ):ℝ) / 2 = 6 by norm_num,
    gain_sum ε hs.z_ne_zero hd, log_sqrt (by norm_num)] at hb
  have h6 : log 6 = log 2 + log 3 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have hc := odd_cost
  rw [h6] at hb hc
  linarith only [hb,hc]

private theorem log_square (hz : z ≠ 0) (hd : d^2 ∣ z) :
    0 ≤ log (|d|:ℤ) ∧ 2 * log (|d|:ℤ) ≤ log (|z|:ℤ) := by
  have hn : d ≠ 0 := ne_zero_of_dvd_ne_zero hz
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd)
  have hp : 1 ≤ (↑(|d|:ℤ):ℝ) := by exact_mod_cast (show 1 ≤ |d| by have := abs_pos.mpr hn; omega)
  have hi : |d|^2 ≤ |z| := Int.le_of_dvd (abs_pos.mpr hz) (by
    rw [← abs_pow, abs_dvd, dvd_abs]
    exact hd)
  have he : (↑(|d|:ℤ):ℝ)^2 ≤ (↑(|z|:ℤ):ℝ) := by exact_mod_cast hi
  have hl := log_le_log (pow_pos (zero_lt_one.trans_le hp) 2) he
  rw [log_pow, Nat.cast_ofNat] at hl
  exact ⟨log_nonneg hp,hl⟩

private theorem numerical {X Z D e : ℝ}
    (hc : 1.201167*Z + 0.293*D + 0.626*e*log 7 <
      max 9 (log 2 + 7/18 * (3*Z + e*log 7)) + 3.026)
    (hl : 6*X - log 2 ≤ 3*Z + e*log 7)
    (he : 0 ≤ e) (he' : e ≤ 1) (hd : 0 ≤ D) (hd' : 2*D ≤ Z) :
    X + 4.24*D + 6.3*e < 54.02 ∧ Z + 8.49*D + 13.3*e < 107.81 := by
  have h7 : (1.94:ℝ) ≤ log 7 ∧ log 7 ≤ 2 :=
    Section9.log_interval 0 3 0 2 0 0 (by norm_num) (by norm_num) (by norm_num)
  have he7 := mul_le_mul_of_nonneg_left h7.1 he
  rcases max_choice (9:ℝ) (log 2 + 7/18 * (3*Z + e*log 7)) with hm | hm <;>
    rw [hm] at hc <;> constructor <;>
    linarith only [hc,hl,he,he',hd,hd',he7,log_two_lt_d9]

/-- A height bound which also limits every square divisor of the base. -/
theorem weighted_height (hs : IsSolution 7 x y z ε 3) (hn : |x| ≠ |y|) (hd : d^2 ∣ z) :
    log (max |x| |y| : ℤ) + 4.24*log (|d|:ℤ) + 6.3*ε < 54.02 ∧
      log (|z|:ℤ) + 8.49*log (|d|:ℤ) + 13.3*ε < 107.81 := by
  have hl := log_power_lower hs hn
  norm_num only [Nat.cast_ofNat, show (7:ℝ) - 1 = 6 by norm_num] at hl
  have hd' := log_square hs.z_ne_zero hd
  exact numerical (comparison hs hn hd) hl (by positivity)
    (by exact_mod_cast (show ε ≤ 1 by rcases hs.hε with h|h <;> omega)) hd'.1 hd'.2

theorem height (hs : IsSolution 7 x y z ε 3) (hn : |x| ≠ |y|) :
    log (max |x| |y| : ℤ) + 6.3*ε < 54.02 ∧ log (|z|:ℤ) + 13.3*ε < 107.81 := by
  simpa using weighted_height hs hn (d := 1) (by simp)

end
end CyclotomicForms.Section8.SevenCube
