import CyclotomicForms.Section9.Reconstruction

/-!
# §9. Bases with two distinct prime factors for q = 23

A CRT coefficient c congruent to 1 and 0 at the two prime powers combines
their four local roots into sixteen possible slopes. The certificates below
check these congruences, both local roots and all sixteen reconstructions
for each of the six composite bases that are not prime powers.
-/
namespace CyclotomicForms.Section9

/-- The negative of a CRT combination, reduced to the canonical interval. -/
def crtSlope (n u v c : ℤ) (i j : ℕ) : ℤ :=
  (-(u ^ i * c + v ^ j * (1 - c))) % n

private theorem crt_combine {t n m u v c : ℤ} {i j : ℕ}
    (ht : 0 ≤ t) (ht' : t < n * m)
    (h₁ : -t ≡ u ^ i [ZMOD n]) (h₂ : -t ≡ v ^ j [ZMOD m])
    (hc : c ≡ 1 [ZMOD n]) (hc' : c ≡ 0 [ZMOD m]) :
    t = crtSlope (n * m) u v c i j := by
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
  have he' := he.neg
  rw [neg_neg] at he'
  exact (Int.emod_eq_of_lt ht ht').symm.trans he'

/-- Every reconstructed denominator is outside the allowed box. -/
def crtReject (n u v c : ℤ) : Prop :=
  ∀ i j : Fin 4, radius n <
    |(reconstruct n (crtSlope n u v c (i.val + 1) (j.val + 1)) (radius n)).1|

instance (n u v c : ℤ) : Decidable (crtReject n u v c) := by
  unfold crtReject
  infer_instance

theorem exclude_two_primes {x y z u v c : ℤ} {ε q p r : ℕ}
    (hs : IsSolution 5 x y z ε q) (hy : |y| < x) (hz : |z| = (p : ℤ) * r)
    (hp : p.Prime) (hp5 : p ≠ 5) (hr : r.Prime) (hr5 : r ≠ 5)
    (hu : u ^ 5 ≡ 1 [ZMOD (p : ℤ) ^ q]) (hu' : ¬ (p : ℤ) ∣ u - 1)
    (hv : v ^ 5 ≡ 1 [ZMOD (r : ℤ) ^ q]) (hv' : ¬ (r : ℤ) ∣ v - 1)
    (hc : c ≡ 1 [ZMOD (p : ℤ) ^ q]) (hc' : c ≡ 0 [ZMOD (r : ℤ) ^ q])
    (hcheck : crtReject (((p : ℤ) * r) ^ q) u v c) : False := by
  have hx := (abs_nonneg _).trans_lt hy
  have hnt : |x| ≠ |y| := by rw [abs_of_pos hx]; exact hy.ne'
  have hx' := (max_le_iff.mp (solution_box hs hnt).1).1
  obtain ⟨t, hsl, hrec⟩ := exists_reconstruction hs hy
  have hd : (p : ℤ) ∣ z := by rw [← dvd_abs, hz]; exact dvd_mul_right _ _
  have hd' : (r : ℤ) ∣ z := by rw [← dvd_abs, hz]; exact dvd_mul_left _ _
  have hq : 0 < q := lt_trans (by decide) hs.hn
  obtain ⟨i, hi, hi', hiu⟩ := hsl.local_powers hp hp5 hq hd
    (by rw [hz, mul_pow]; exact dvd_mul_right _ _) hu hu'
  obtain ⟨j, hj, hj', hjv⟩ := hsl.local_powers hr hr5 hq hd'
    (by rw [hz, mul_pow]; exact dvd_mul_left _ _) hv hv'
  have ht := hsl.2.1
  rw [hz, mul_pow] at ht
  have he := crt_combine hsl.1 ht hiu hjv hc hc'
  rw [← mul_pow, ← hz] at he
  rw [he] at hrec
  have hb := hcheck ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩
  dsimp only at hb
  rw [← hz, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, hrec] at hb
  exact not_lt.mpr hx' hb

/-- All the two-prime bases up to 1400 surviving the prime-divisor
condition at q = 23. Each application checks a pair of lifted fifth
roots, a CRT coefficient, and the sixteen Euclidean computations. -/
theorem exclude_two_primes_23 {x y z : ℤ} {ε : ℕ}
    (hs : IsSolution 5 x y z ε 23) (hy : |y| < x)
    (hz : |z| = 341 ∨ |z| = 451 ∨ |z| = 671 ∨
      |z| = 781 ∨ |z| = 1111 ∨ |z| = 1271) : False := by
  rcases hz with hz | hz | hz | hz | hz | hz
  · apply exclude_two_primes (p := 11) (r := 31)
      (u := 536507239227553939702603)
      (v := 5869333920594555862569608338986623)
      (c := 12919166959349915052969947359387924039630475885527314521903)
      hs hy (by norm_num [hz]) <;> decide +kernel
  · apply exclude_two_primes (p := 11) (r := 41)
      (u := 536507239227553939702603)
      (v := 2289906737722381618393191434230032901)
      (c := 1514180393849503590621209180470758740562121010016880321075142)
      hs hy (by norm_num [hz]) <;> decide +kernel
  · apply exclude_two_primes (p := 11) (r := 61)
      (u := 536507239227553939702603)
      (v := 105178304847522284396425697986114440399755)
      (c := 102306468651949111648813192872832133228545184907255871267042793537)
      hs hy (by norm_num [hz]) <;> decide +kernel
  · apply exclude_two_primes (p := 11) (r := 71)
      (u := 536507239227553939702603)
      (v := 83993833909278925397234435953168552859248)
      (c := 1700659538441722724473712700556488970721797444776284731106121552264)
      hs hy (by norm_num [hz]) <;> decide +kernel
  · apply exclude_two_primes (p := 11) (r := 101)
      (u := 536507239227553939702603)
      (v := 4825186794183354557767692104211981305876318491)
      (c := 6752338807264092083680743070939091548431270864797166746178699159288574)
      hs hy (by norm_num [hz]) <;> decide +kernel
  · apply exclude_two_primes (p := 31) (r := 41)
      (u := 5869333920594555862569608338986623)
      (v := 2289906737722381618393191434230032901)
      (c := 115858415978209976724320340433389799844548461985693601081414655067026038)
      hs hy (by norm_num [hz]) <;> decide +kernel

end CyclotomicForms.Section9
