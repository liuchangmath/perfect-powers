import CyclotomicForms.Section10.PureLocal
import CyclotomicForms.Section10.PureSwap

/-! Every modulus is odd. The projective condition is unchanged
when dividing the two coordinates of the quadratic norm by two. -/
namespace CyclotomicForms.Section10.PureCRT
variable {x y z a b : ℤ} {j p : ℕ} {v : Fin 4 → ℤ}

theorem halve (ha : 2 ∣ a) (hb : 2 ∣ b) (h : Pass a b p) : Pass (a/2) (b/2) p := by
  obtain ⟨hc,r,hr,he⟩ := h
  have ha' := Int.mul_ediv_cancel' ha
  have hb' := Int.mul_ediv_cancel' hb
  have hc' : IsCoprime (2*(a/2)) (p:ℤ) := by rwa [Int.mul_ediv_cancel' ha]
  refine ⟨hc'.of_mul_left_right,r,hr,Int.modEq_iff_dvd.mpr ?_⟩
  apply hc'.of_mul_left_left.symm.dvd_of_dvd_mul_left
  rw [mul_sub,← mul_assoc,ha',hb']
  exact Int.modEq_iff_dvd.mp he

theorem pass_all (hs : IsSolution 5 x y z 0 5) (hf : FifthFactor x y j 0 0 v)
    (hj : j = 0 ∨ j = 1) (hc : Coefficients a b) (hn : PureNorm x y a b)
    (ha : 2 ∣ a) (hb : 2 ∣ b) (hd : 25 ∣ y ∨ 25 ∣ x) :
    ∀ p ∈ moduli, Pass (a/2) (b/2) p := by
  intro p hp
  apply halve ha hb
  have hi : ∀ l ∈ moduli, l = 5 ∨ l ∈ Local.primes := by decide
  rcases hi p hp with rfl|hl
  · have h5 : 5 ∣ b := hd.elim (hn.five_dvd hc.unit5) (hn.swapped.five_dvd hc.unit5)
    have cp := (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)).coprime_iff_not_dvd.mpr hc.unit5
    exact ⟨cp.symm,0,by decide,by simpa using (Int.modEq_zero_iff_dvd.mpr h5).symm⟩
  rcases hj with rfl|rfl
  · exact Local.pass_first hs hf (PureThree.dvd_y hf) hn p hl
  obtain ⟨w,hw⟩ := hf.pure_swap
  exact Local.pass_first hs.swap hw (PureThree.dvd_y hw) hn.swapped p hl

end CyclotomicForms.Section10.PureCRT
