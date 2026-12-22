import CyclotomicForms.Section3.Thirteen
import CyclotomicForms.Section3.Extra11
import CyclotomicForms.Section3.Extra13

/-!
# Prime indices at least 11

With the exception of the cube at p = 11, all exponents greater than two
are settled here, independently of the rational point sets for squares.
-/
namespace CyclotomicForms.Section3
variable {p n ε : ℕ} {x y z : ℤ}

private theorem fourth (hs : IsSolution p x y z ε 4) (hp : 11 ≤ p) :
    IsTrivialSolution x y z ε 4 := by
  by_cases h17 : 17 ≤ p
  · exact trivial_ge17 hs h17 (by decide)
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨X,Y,h,_,he,_,hy,hX,_⟩ := hs.normalization hn
  have hb := (odd_bounds hs hp (by decide) hn).2
  rw [← he] at hb
  rcases small_index hs.hp hp (by omega) with rfl|rfl
  · exact gap_11_4 h hX hb hy
  · exact gap_13_4 h hX hb hy

theorem trivial_ge13 (hs : IsSolution p x y z ε n) (hp : 13 ≤ p) (hn : 3 ≤ n) :
    IsTrivialSolution x y z ε n := by
  rcases exponent_cases hs.hn with he | hd | ⟨q,hq,ho,hd⟩
  · omega
  · exact hs.trivial_of_abs_eq (fourth (hs.reduceExponent (by decide) hd) (by omega)).abs_eq
  · exact hs.trivial_of_abs_eq (trivial_odd_ge13 (hs.reduceExponent hq.one_lt hd) hp hq ho).abs_eq

private theorem eleven_aux (hs : IsSolution 11 x y z ε n) (he : n = 6 ∨ n = 9) :
    IsTrivialSolution x y z ε n := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨X,Y,h,_,heq,_,hy,hX,_⟩ := hs.normalization hn
  have hb := (odd_bounds hs (by decide) (by omega) hn).2
  rw [← heq] at hb
  rcases he with rfl|rfl
  · exact gap_11_6 h hX hb hy
  · exact gap_11_9 h hX hb hy

theorem trivial_ge11 (hs : IsSolution p x y z ε n) (hp : 11 ≤ p) (hn : 4 ≤ n) :
    IsTrivialSolution x y z ε n := by
  by_cases h13 : 13 ≤ p
  · exact trivial_ge13 hs h13 (by omega)
  have he := (small_index hs.hp hp (by omega)).resolve_right (by omega)
  subst p
  rcases exponent_cases hs.hn with he | hd | ⟨q,hq,ho,hd⟩
  · omega
  · exact hs.trivial_of_abs_eq (fourth (hs.reduceExponent (by decide) hd) hp).abs_eq
  by_cases h5 : 5 ≤ q
  · exact trivial_with_large_prime_factor hs hp hq h5 hd
  have h3 : q = 3 := by have := hq.two_le; have := Nat.odd_iff.mp ho; omega
  subst q
  obtain ⟨m, hm⟩ := hd
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hmul : 3*r ∣ n := hm.symm ▸ (mul_dvd_mul_left 3 hd)
  by_cases h5 : 5 ≤ r
  · exact trivial_with_large_prime_factor hs hp hr h5 (dvd_trans (dvd_mul_left r 3) hmul)
  have hr' : r = 2 ∨ r = 3 := by
    have := hr.two_le
    interval_cases r <;> first | exact absurd hr (by decide) | decide
  exact hs.trivial_of_abs_eq (eleven_aux (hs.reduceExponent (by omega) hmul) (by omega)).abs_eq

end CyclotomicForms.Section3
