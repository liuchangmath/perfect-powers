import CyclotomicForms.Section10.Reduction
import CyclotomicForms.Section1.Reductions

/-!
# Arithmetic of the coefficients in the real quadratic norm

The three norm classes give distinct identities modulo a common odd
prime. In the unit case a prime dividing x-y and the base would also
divide 2x^5. At 2 the norm determines whether to divide both coefficients
by 2 and ensures that this division can only be made once.
-/
namespace CyclotomicForms.Section10

variable {x y z a b u v : ℤ} {ε l : ℕ}

private theorem parity (a b : ℤ) : a % 2 = b % 2 ↔ (2 : ℤ) ∣ a^2 - 5*b^2 := by
  change a ≡ b [ZMOD (↑(2:ℕ):ℤ)] ↔ (↑(2:ℕ):ℤ) ∣ a^2 - 5*b^2
  rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact (show ∀ r s : ZMod 2, r = s ↔ r^2 - 5*s^2 = 0 by decide) _ _

private theorem norm_not_five (hs : IsSolution 5 x y z ε 5)
    (he : a^2 - 5*b^2 = 4*|z|) : ¬ (5:ℤ) ∣ a := by
  intro h
  have hd : (5:ℤ) ∣ 4*|z| := he ▸ dvd_sub (h.pow (by decide : 2 ≠ 0)) (dvd_mul_right _ _)
  have hp : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
  have hz := (hp.dvd_or_dvd hd).resolve_left (by decide)
  rw [dvd_abs] at hz
  exact hs.prime_not_dvd_z hz

private theorem no_common_odd (hs : IsSolution 5 x y z ε 5)
    (he : a^2 - 5*b^2 = 4*|z|)
    (h : UnitNorm x y a b ∨ LambdaNorm x y a b ∨ PureNorm x y a b)
    (hl : l.Prime) (hl2 : l ≠ 2) (ha : (l:ℤ) ∣ a) (hb : (l:ℤ) ∣ b) : False := by
  have hp := Nat.prime_iff_prime_int.mp hl
  have h2 : ¬ (l:ℤ) ∣ 2 := by
    change ¬ (l:ℤ) ∣ (↑(2:ℕ):ℤ)
    rwa [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hl Nat.prime_two]
  have h4 : ¬ (l:ℤ) ∣ 4 := by
    rw [show (4:ℤ) = 2^2 by decide]
    exact fun hd => h2 (hp.dvd_of_dvd_pow hd)
  have h16 : ¬ (l:ℤ) ∣ 16 := by
    rw [show (16:ℤ) = 2^4 by decide]
    exact fun hd => h2 (hp.dvd_of_dvd_pow hd)
  have hz : (l:ℤ) ∣ z := by
    have hd : (l:ℤ) ∣ 4 * |z| := by
      rw [← he]
      exact dvd_sub (ha.pow (by decide : 2 ≠ 0))
        (dvd_mul_of_dvd_right (hb.pow (by decide : 2 ≠ 0)) _)
    rw [← dvd_abs]
    exact (hp.dvd_or_dvd hd).resolve_left h4
  rcases h with h | h | h
  · have hw : (l:ℤ) ∣ 16 * (x-y)^2 := by
      rw [h.identity]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _
    have hd : (l:ℤ) ∣ x-y := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hw).resolve_left h16)
    have heq : y ≡ x [ZMOD (l:ℤ)] := Int.modEq_iff_dvd.mpr hd
    have hu : (l:ℤ) ∣ x^5 + y^5 := by
      rw [← add_mul_F hs.hodd]
      exact dvd_mul_of_dvd_right (hs.dvd_F_of_dvd_z hz) _
    have hv : (l:ℤ) ∣ 2*x^5 := by
      rw [two_mul]
      exact ((heq.pow 5).add_left (x^5)).dvd_iff.mp hu
    exact hs.not_dvd_x hl hz (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hv).resolve_left h2))
  · have hw : (l:ℤ) ∣ 16 * (x+y)^2 := by
      rw [h.identity]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _
    exact hs.not_dvd_sum hl hz (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hw).resolve_left h16))
  · have hw : (l:ℤ) ∣ 16 * (x*y) := by
      rw [← mul_assoc, ← h.identities.2, M₁]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _
    have hd := (hp.dvd_or_dvd hw).resolve_left h16
    exact hs.swap.not_dvd_x hl hz ((hp.dvd_or_dvd hd).resolve_left (hs.not_dvd_x hl hz))

private theorem reduced_gcd (hs : IsSolution 5 x y z ε 5)
    (he : a^2 - 5*b^2 = 4*|z|)
    (h : UnitNorm x y a b ∨ LambdaNorm x y a b ∨ PureNorm x y a b)
    (hu : u ∣ a) (hv : v ∣ b) (h2 : ¬ ((2:ℤ) ∣ u ∧ (2:ℤ) ∣ v)) :
    Int.gcd u v = 1 := by
  by_contra hn
  obtain ⟨l,hl,hd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨hd₁, hd₂⟩ := Nat.dvd_gcd_iff.mp hd
  have hu' := Int.natCast_dvd.mpr hd₁
  have hv' := Int.natCast_dvd.mpr hd₂
  have hl2 : l ≠ 2 := by
    intro he
    subst l
    exact h2 ⟨hu',hv'⟩
  exact no_common_odd hs he h hl hl2 (hu'.trans hu) (hv'.trans hv)

theorem coefficients_of_norm {x y z a b : ℤ} {ε : ℕ}
    (hs : IsSolution 5 x y z ε 5) (ha : 0 < a) (he : a^2 - 5*b^2 = 4*|z|)
    (h : UnitNorm x y a b ∨ LambdaNorm x y a b ∨ PureNorm x y a b) :
    Coefficients a b := by
  have hz0 := abs_pos.mpr hs.z_ne_zero
  have hz2 : ¬ (2:ℤ) ∣ |z| := by
    have hz : z.natAbs % 10 = 1 := hs.natAbs_modEq_one
    rw [← Int.natCast_natAbs]
    omega
  have hab : a % 2 = b % 2 := (parity a b).mpr (by rw [he]; exact dvd_mul_of_dvd_left (by decide) _)
  refine ⟨ha, by linarith only [he,hz0], norm_not_five hs he, ?_⟩
  by_cases h2 : (2:ℤ) ∣ a ∧ (2:ℤ) ∣ b
  · obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h2
    have he' : u^2 - 5*v^2 = |z| := by
      rw [hu,hv] at he
      linarith only [he]
    have hp : u % 2 ≠ v % 2 := by
      intro hp
      exact hz2 (he' ▸ (parity u v).mp hp)
    have hg := reduced_gcd hs he h (show u ∣ a by rw [hu]; exact dvd_mul_left _ _)
      (show v ∣ b by rw [hv]; exact dvd_mul_left _ _) (by omega)
    exact ⟨u,v,by omega,hg,by simpa [scale,hp] using hu,by simpa [scale,hp] using hv⟩
  exact ⟨a,b,ha,reduced_gcd hs he h dvd_rfl dvd_rfl h2,by simp [scale,hab],by simp [scale,hab]⟩

end CyclotomicForms.Section10
