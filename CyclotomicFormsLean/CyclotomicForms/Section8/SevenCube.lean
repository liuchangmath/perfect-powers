import CyclotomicForms.Section8.SevenCubeHeight
import CyclotomicForms.Section8.SevenCubeRows1
import CyclotomicForms.Section8.SevenCubeRows7
import CyclotomicForms.Section8.SevenSound

/-!
# The remaining numerical region for seventh-form cubes

Both twists are sieved over the signed rectangle. The logarithmic bound
is independent of this sieve. Combining them also bounds square divisors
of the remaining bases.
-/
namespace CyclotomicForms.Section8.SevenCube

open SevenMask Real

variable {x y z d : ℤ} {ε : ℕ}

private theorem reject (h : IsSolution 7 x y z ε 3)
    (hy : 0 < y) (hw : y < |x|) (hx : |x| < 97000) : False := by
  rw [← Int.natCast_natAbs] at hw hx
  have hxy : y.toNat < x.natAbs := by omega
  have hX : x = (x.natAbs : ℤ) ∨ x = -(x.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 x with hn | hn
    · exact Or.inl (abs_of_nonneg hn).symm
    · right; rw [abs_of_nonpos hn, neg_neg]
  have hb : x.natAbs < 97000 := by omega
  have he : (x^7 + (y.toNat:ℤ)^7)*((x+(y.toNat:ℤ))*((7^ε:ℕ):ℤ))^2 =
      ((x+y)*(7:ℤ)^ε*z)^3 := by
    rw [Int.toNat_of_nonneg hy.le, ← add_mul_F h.hodd, h.heq]
    push_cast
    ring
  rcases h.hε with e|e
  · rw [e, pow_zero] at he
    exact impossible (q := 3) validList3_1 he hX (by omega) hxy (by omega) (full3_1 _ (by omega) hb)
  · rw [e, pow_one] at he
    exact impossible (q := 3) validList3_7 he hX (by omega) hxy (by omega) (full3_7 _ (by omega) hb)

theorem lower (hs : IsSolution 7 x y z ε 3) (hn : |x| ≠ |y|) :
    97000 ≤ max |x| |y| := by
  by_contra! hsmall
  obtain ⟨X,Y,h,_,he,_,hy,hX,_⟩ := hs.normalization hn
  have hb : X < 97000 := by rwa [he]
  have ha : |X| = X := abs_of_pos (by omega)
  rcases lt_or_gt_of_ne h.y_ne_zero with hneg|hpos
  · exact reject h.neg_neg (by omega) (by rw [abs_neg,ha]; exact (neg_le_abs Y).trans_lt hy)
      (by rwa [abs_neg,ha])
  exact reject h hpos (by rw [ha]; exact (le_abs_self _).trans_lt hy) (by rwa [ha])

theorem base_lower (hs : IsSolution 7 x y z ε 3) (hn : |x| ≠ |y|) :
    3903918926 < |z| := by
  have hh := lower hs hn
  have h0 : (97000:ℤ)^6 ≤ (max |x| |y|)^6 := pow_le_pow_left₀ (by decide) hh _
  have h1 : (max |x| |y|)^6 ≤ 2 * F 7 x y := (hs.size_bounds hn).1
  have h2 : F 7 x y ≤ 7 * |z|^3 := by
    apply (le_abs_self _).trans
    rw [hs.heq, abs_mul, abs_pow, abs_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rcases hs.hε with h|h <;> norm_num [h]
  by_contra! h
  have h3 := pow_le_pow_left₀ (abs_nonneg z) h 3
  linarith only [h0,h1,h2,h3]

theorem small_square_divisor (hs : IsSolution 7 x y z ε 3) (hn : |x| ≠ |y|) (hd : d^2 ∣ z) :
    |d| < 23000 ∧ (ε = 1 → |d| < 5300) := by
  have hl : (11.48 : ℝ) ≤ log 97000 ∧ log 97000 ≤ 12 :=
    Section9.log_interval 4 5 2 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have hu := (weighted_height hs hn hd).1
  have hX := hl.1.trans (log_le_log (by norm_num)
    (by exact_mod_cast lower hs hn : (97000:ℝ) ≤ (↑(max |x| |y|:ℤ):ℝ)))
  constructor
  · by_contra! h
    have hb : (10.04:ℝ) ≤ log 23000 ∧ log 23000 ≤ 11 :=
      Section9.log_interval 9 2 1 0 0 0 (by norm_num) (by norm_num) (by norm_num)
    have hD := hb.1.trans (log_le_log (by norm_num)
      (by exact_mod_cast h : (23000:ℝ) ≤ (↑(|d|:ℤ):ℝ)))
    linarith only [hX,hD,hu,Nat.cast_nonneg (α := ℝ) ε]
  intro he
  by_contra! h
  have hb : (8.57:ℝ) ≤ log 5300 ∧ log 5300 ≤ 9 :=
    Section9.log_interval 3 3 2 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have hD := hb.1.trans (log_le_log (by norm_num)
    (by exact_mod_cast h : (5300:ℝ) ≤ (↑(|d|:ℤ):ℝ)))
  rw [he, Nat.cast_one] at hu
  linarith only [hX,hD,hu]

/-- Necessary conditions on the remaining cubic branch. -/
structure Remaining (x y z : ℤ) (ε : ℕ) : Prop where
  lowerX : 97000 ≤ max |x| |y|
  lowerZ : 3903918926 < |z|
  upperX : log (max |x| |y|:ℤ) + 6.3*ε < 54.02
  upperZ : log (|z|:ℤ) + 13.3*ε < 107.81
  small_square : ∀ d : ℤ, d^2 ∣ z → |d| < 23000 ∧ (ε = 1 → |d| < 5300)

theorem remaining (hs : IsSolution 7 x y z ε 3) (hn : |x| ≠ |y|) :
    Remaining x y z ε :=
  ⟨lower hs hn, base_lower hs hn, (height hs hn).1, (height hs hn).2,
    fun _ => small_square_divisor hs hn⟩

end CyclotomicForms.Section8.SevenCube
