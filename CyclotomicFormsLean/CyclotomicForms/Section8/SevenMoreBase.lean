import CyclotomicForms.Section8.SevenRational
import CyclotomicForms.Section8.SevenReconstruct
import CyclotomicForms.Section3.Packed

/-!
# Divisor certificates for the seventh form

A single prime power dividing the right-hand side suffices.  A short
vector (d,r) with |r| ≥ d > 0 on the congruence lattice excludes a
normalized point (x,y): their determinant is zero by its size, whereas
|y| < x forces its absolute value to be positive.
-/
namespace CyclotomicForms.Section8.SevenMore

open Section3.Packed

variable {x y z t A u n r d : ℤ} {q ε ℓ m : ℕ}

private theorem short_line (hy : |y| < x) (hx : x ≤ A)
    (hd : 0 < d) (hr : d ≤ |r|) (hb : (d + |r|) * A < n)
    (hxy : x * t ≡ y [ZMOD n]) (hdr : d * t ≡ r [ZMOD n]) : False := by
  have hdet : n ∣ d * y - x * r := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hxy
    obtain ⟨l, hl⟩ := Int.modEq_iff_dvd.mp hdr
    refine ⟨d * k - x * l, ?_⟩
    linear_combination d * hk - x * hl
  have hx0 := (abs_nonneg y).trans_lt hy
  have hlt : |d*y| < |x*r| := by
    rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_pos hx0, mul_comm x]
    exact (mul_lt_mul_of_pos_left hy hd).trans_le (mul_le_mul_of_nonneg_right hr hx0.le)
  have hne : d * y - x * r ≠ 0 :=
    sub_ne_zero.mpr (fun h => hlt.ne (congrArg abs h))
  have hb' : |d * y - x * r| < n := by
    apply (abs_sub _ _).trans_lt
    rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_pos hx0, mul_comm x]
    refine lt_of_le_of_lt ?_ hb
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hy.le.trans hx) hd.le)
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  exact not_le.mpr hb' (Int.le_of_dvd (abs_pos.mpr hne) (by rwa [dvd_abs]))

def centered (n a : ℤ) : ℤ :=
  let b := a % n
  if 2 * b ≤ n then b else b - n

private theorem centered_mod (n a : ℤ) : a ≡ centered n a [ZMOD n] := by
  unfold centered
  dsimp only
  split
  · exact (Int.mod_modEq _ _).symm
  · exact (Int.mod_modEq _ _).symm.trans
      (Int.modEq_iff_dvd.mpr (by rw [sub_right_comm, sub_self, zero_sub]; simp))

def testLine (A n t d : ℤ) : Bool :=
  let r := centered n (d*t)
  decide (0 < d ∧ d ≤ |r| ∧ (d + |r|) * A < n)

/-- The low 128 bits of a row encode a lift u, followed by six
denominators for the slopes -u through -u^6. -/
def part (row j : ℕ) : ℕ := (row >>> (128*j)) % 340282366920938463463374607431768211456

def checkRoot (A : ℤ) (m ℓ row : ℕ) : Bool :=
  let n := (ℓ : ℤ)^m
  let u := (part row 0 : ℤ)
  decide (u^7 ≡ 1 [ZMOD n] ∧ ¬ (ℓ : ℤ) ∣ u-1) &&
    allBelow 6 fun j => testLine A n (-(u^(j+1))) (part row (j+1))

theorem reject (hs : IsSolution 7 x y z ε q) (hy : |y| < x) (hx : x ≤ A)
    (hl : ℓ.Prime) (hl7 : ℓ ≠ 7) (hm : 0 < m) (hd : (ℓ : ℤ) ∣ z)
    (hM : (ℓ : ℤ)^m ∣ |z|^q) (row : ℕ) (hc : checkRoot A m ℓ row = true) : False := by
  obtain ⟨a,b,hab⟩ := coprime_power hs
  have hn : 0 < |z|^q := pow_pos (abs_pos.mpr hs.z_ne_zero) _
  let t := a * y % (|z|^q)
  have hxy : x * t ≡ y [ZMOD |z|^q] := by
    refine ((Int.mod_modEq _ _).mul_left x).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨b * y, by linear_combination -y * hab⟩
  have ht := slope_of_congruence hs (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn) hxy
  simp only [checkRoot, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨i,hi,hi',he⟩ := ht.local_powers hl hl7 hm hd hM hc.1.1 hc.1.2
  have hh := at_index hc.2 (i := i-1) (by omega)
  simp only [testLine, Nat.sub_add_cancel hi, decide_eq_true_eq] at hh
  have ht' := he.neg
  rw [neg_neg] at ht'
  exact short_line hy hx hh.1 hh.2.1 hh.2.2
    (((ht'.mul_left x).symm.trans (hxy.of_dvd hM))) (centered_mod _ _)

def checkRow (A : ℤ) (q ℓ row : ℕ) : Bool :=
  decide (1 < part row 0 ∧ part row 0 < ℓ ∧ part row 0 ∣ ℓ) || checkRoot A q ℓ row

def checkBlock (A : ℤ) (q a b packed : ℕ) : Bool :=
  allBelow (b-a) fun i =>
    checkRow A q (14*(a+i)+1) (packed >>> (896*i))

def Clear (A : ℤ) (q a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → (14*i+1).Prime → ∃ row, checkRoot A q (14*i+1) row = true

theorem clear_block {a b packed : ℕ} (h : checkBlock A q a b packed = true) :
    Clear A q a b := by
  intro i ha hb hp
  have hc := at_index h (i := i - a) (by omega)
  simp only [show a + (i-a) = i by omega, checkRow, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨h1,h2,h3⟩ | hc
  · have := hp.eq_one_or_self_of_dvd _ h3
    omega
  exact ⟨_,hc⟩

theorem Clear.join {a b c : ℕ} (hab : Clear A q a b) (hbc : Clear A q b c) :
    Clear A q a c := by
  intro i h1 h2 hp
  rcases lt_or_ge i b with h | h
  · exact hab i h1 h hp
  exact hbc i h h2 hp

theorem Clear.no_dvd {a b : ℕ} (hc : Clear A q a b)
    (hs : IsSolution 7 x y z ε q) (hy : |y| < x) (hx : x ≤ A)
    (hp : ℓ.Prime) (hd : (ℓ : ℤ) ∣ z) (h1 : 14*a ≤ ℓ) (h2 : ℓ < 14*b) : False := by
  have hm : ℓ % 14 = 1 := hs.prime_factor_modEq_one hp hd
  have he : 14 * (ℓ / 14) + 1 = ℓ := by omega
  obtain ⟨row,hr⟩ := hc (ℓ / 14) (by omega) (by omega) (by rwa [he])
  rw [he] at hr
  exact reject hs hy hx hp (by omega) (by have := hs.hn; omega) hd
    (pow_dvd_pow_of_dvd (by rwa [dvd_abs]) _) row hr

theorem solution_box (hs : IsSolution 7 x y z ε q) (hq : 5 ≤ q) (hn : |x| ≠ |y|) :
    max |x| |y| < 330000 ∧ |z|^q < 7*(330000 : ℤ)^6 := by
  have hb := (seven_rational_box hq hs hn).2
  have hf : 0 < F 7 x y := lt_trans (by decide : (0:ℤ) < 7) (hs.index_lt_F (by decide) hn)
  have hv : F 7 x y < (7:ℤ) * (max |x| |y|)^6 := (hs.size_bounds hn).2
  rw [← abs_of_pos hf, hs.heq, abs_mul, abs_pow, abs_pow] at hv
  refine ⟨hb, ?_⟩
  calc
    _ ≤ |(7:ℤ)|^ε * |z|^q := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    _ < 7 * (max |x| |y|)^6 := hv
    _ ≤ 7 * (330000:ℤ)^6 := by gcongr

theorem prime_under {N : ℕ} (hs : IsSolution 7 x y z ε q)
    (hn : |x| ≠ |y|) (hN : (7 : ℤ)*330000^6 ≤ (N:ℤ)^q)
    (hu : |z|^q < 7*(330000:ℤ)^6) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : ℤ) ∣ z ∧ ℓ < N := by
  have hl := seven_base hs hn
  rw [← Int.natCast_natAbs] at hl hu
  obtain ⟨ℓ,hp,hd⟩ := Nat.exists_prime_and_dvd (show z.natAbs ≠ 1 by omega)
  have hle := Nat.le_of_dvd (by omega : 0 < z.natAbs) hd
  refine ⟨ℓ,hp,by rwa [← Int.dvd_natAbs,Int.natCast_dvd_natCast],?_⟩
  by_contra! h
  exact (hu.trans_le hN).not_ge (pow_le_pow_left₀ (by omega) (by omega) _)

end CyclotomicForms.Section8.SevenMore
