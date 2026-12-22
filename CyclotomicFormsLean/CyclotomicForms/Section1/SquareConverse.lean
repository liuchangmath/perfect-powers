import CyclotomicForms.Section1.SquareTransfer
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Prime.Lemmas

/-! The inverse of the transfer to affine rational points.
For a prime twist, p times an integral value is a rational square and
hence an integral square. Its root is divisible by p. -/

namespace CyclotomicForms

variable {p ε : ℕ}

private theorem clear_square_twist {N : ℤ} {u : ℚ} (hp : p.Prime)
    (he : ε = 0 ∨ ε = 1) (h : (N:ℚ) = (p:ℚ)^ε * u^2) :
    ∃ z : ℤ, N = (p:ℤ)^ε * z^2 := by
  rcases he with rfl|rfl
  · simp only [pow_zero,one_mul] at h ⊢
    rw [← isSquare_iff_exists_sq, ← Rat.isSquare_intCast_iff, isSquare_iff_exists_sq]
    exact ⟨u,h⟩
  · simp only [pow_one] at h ⊢
    have hs : IsSquare ((p:ℤ)*N) := by
      rw [← Rat.isSquare_intCast_iff, isSquare_iff_exists_sq]
      refine ⟨(p:ℚ)*u,?_⟩
      rw [Int.cast_mul,Int.cast_natCast,h]
      ring
    obtain ⟨k,hk⟩ := (isSquare_iff_exists_sq _).mp hs
    have hpr := Nat.prime_iff_prime_int.mp hp
    obtain ⟨z,rfl⟩ := hpr.dvd_of_dvd_pow (show (p:ℤ) ∣ k^2 from ⟨N,hk.symm⟩)
    refine ⟨z,mul_left_cancel₀ hpr.ne_zero ?_⟩
    rw [hk]
    ring

/-- Every affine solution away from t=0,1 yields a primitive integral solution
with x=−num(t) and y=den(t). -/
theorem exists_solution_of_rational_square {t W : ℚ} (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (h : Phi p t = (p:ℚ)^ε * W^2) :
    ∃ z : ℤ, IsSolution p (-t.num) t.den z ε 2 := by
  let x := -t.num
  let y : ℤ := t.den
  have hy : y ≠ 0 := by unfold y; exact_mod_cast t.den_pos.ne'
  have hy' : (y:ℚ) ≠ 0 := by exact_mod_cast hy
  have ht : t = -(x:ℚ)/(y:ℚ) := by simpa [x,y] using t.num_div_den.symm
  have hx : x ≠ 0 := by
    intro h0
    exact ht0 (by rw [ht,h0]; simp)
  have hxy : x+y ≠ 0 := by
    intro h0
    have heq : -x = y := by omega
    exact ht1 (by rw [ht,← Int.cast_neg,heq,div_self hy'])
  have hcop : Int.gcd x y = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs]
    simpa only [x,y,Int.natAbs_neg,Int.natAbs_natCast] using t.reduced
  have hk : (p-1)/2*2 = p-1 := by obtain ⟨k,hk⟩ := ho; omega
  have hF : (F p x y : ℚ) = (p:ℚ)^ε * (W*(y:ℚ)^((p-1)/2))^2 := by
    rw [← Phi_mul_pow_eq_F ho hy,←ht,h,mul_pow W,←pow_mul,hk,mul_assoc]
  obtain ⟨z,hz⟩ := clear_square_twist hp he hF
  exact ⟨z,hp,ho,hcop,mul_ne_zero (mul_ne_zero hx hy) hxy,he,by decide,hz⟩

private theorem rational_prime_not_square (hp : p.Prime) : ¬IsSquare (p:ℚ) := by
  rw [← Int.cast_natCast, Rat.isSquare_intCast_iff]
  exact (Nat.prime_iff_prime_int.mp hp).not_isSquare

theorem square_iff_rational (hp : p.Prime) (ho : Odd p) (hl : 7 ≤ p) :
    (∀ {x y z : ℤ} {ε : ℕ}, IsSolution p x y z ε 2 → IsTrivialSolution x y z ε 2) ↔
      RationalSquareInput p := by
  constructor
  · intro hsol ε he t W h
    by_cases ht0 : t = 0
    · rcases he with rfl|rfl
      · exact .inl ⟨rfl,.inr ht0⟩
      · have h0 : Phi p 0 = 1 := by
          rw [Phi,geom_sum_eq (by norm_num : (0:ℚ) ≠ 1),zero_pow (by omega : p ≠ 0)]
          norm_num
        rw [ht0,h0,pow_one] at h
        apply (rational_prime_not_square hp).elim
        rw [isSquare_iff_exists_sq]
        exact ⟨(p:ℚ)*W, by linear_combination (p:ℚ) * h⟩
    by_cases ht1 : t = 1
    · rcases he with rfl|rfl
      · have h1 : Phi p 1 = p := by simp [Phi]
        rw [ht1,h1,pow_zero,one_mul] at h
        exact (rational_prime_not_square hp ((isSquare_iff_exists_sq _).mpr ⟨W,h⟩)).elim
      · exact .inr ⟨rfl,ht1⟩
    obtain ⟨z,hz⟩ := exists_solution_of_rational_square hp ho he ht0 ht1 h
    obtain ⟨hε,hxy,_⟩ := hsol hz
    have hsame : -t.num = (t.den : ℤ) := by omega
    have hden : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_pos.ne'
    have hnum : (t.num : ℚ) = -(t.den : ℚ) := by
      exact_mod_cast show t.num = -(t.den:ℤ) by omega
    refine .inl ⟨hε,.inl ?_⟩
    calc
      t = (t.num : ℚ) / t.den := t.num_div_den.symm
      _ = -1 := by rw [hnum,neg_div,div_self hden]
  · intro hr _ _ _ _ hs
    exact hs.trivial_of_rational_square hr

/-- The reciprocal twist convention gives exactly the same input. -/
theorem rational_iff_twisted (hp : p.Prime) : RationalSquareInput p ↔ TwistedSquareInput p := by
  refine ⟨?_,TwistedSquareInput.toRationalSquareInput⟩
  intro hr ε he t Z hz
  have hne : (p:ℚ)^ε ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  apply hr ε he t (Z/(p:ℚ)^ε)
  rw [div_pow,hz]
  field_simp

end CyclotomicForms
