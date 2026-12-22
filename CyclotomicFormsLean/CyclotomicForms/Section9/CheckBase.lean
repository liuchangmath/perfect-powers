import CyclotomicForms.Section9.Reconstruction

/-! A verified test for an entire prime-power base, including every slope
and both epsilon values. The fifth root is a witness, checked by the kernel. -/
namespace CyclotomicForms.Section9

def tooLarge (n t : ℤ) : Bool :=
  decide (radius n < (reconstruct n (t % n) (radius n)).1)

def fourTooLarge (n u : ℤ) : Bool :=
  (tooLarge n (-u) && tooLarge n (-(u^2))) &&
  (tooLarge n (-(u^3)) && tooLarge n (-(u^4)))

theorem base_certificate {x y z u : ℤ} {q ε ℓ k : ℕ}
    (hs : IsSolution 5 x y z ε q) (hn : |y| < x)
    (hl : ℓ.Prime) (hl5 : ℓ ≠ 5) (hk : 0 < k)
    (hz : |z| = (ℓ : ℤ)^k) (hu : u^5 ≡ 1 [ZMOD ((ℓ : ℤ)^k)^q])
    (hu1 : ¬ (ℓ : ℤ) ∣ u - 1) (hc : fourTooLarge (((ℓ : ℤ)^k)^q) u = true) : False := by
  obtain ⟨t,ht,he⟩ := exists_reconstruction hs hn
  rw [← hz] at hu hc
  have hb := (solution_box hs ((hn.trans_le (le_abs_self x)).ne')).1
  have hx : x ≤ radius (|z| ^ q) := (le_abs_self _).trans ((le_max_left _ _).trans hb)
  have h : ¬ radius (|z| ^ q) < (reconstruct (|z| ^ q) t (radius (|z| ^ q))).1 := by
    rw [he]
    exact not_lt.mpr hx
  simp only [fourTooLarge, Bool.and_eq_true, tooLarge, decide_eq_true_eq] at hc
  have hq := hs.hn
  rcases ht.four_powers (by omega) hl hl5 hk hz hu hu1 with rfl|rfl|rfl|rfl
  · exact h hc.1.1
  · exact h hc.1.2
  · exact h hc.2.1
  · exact h hc.2.2

end CyclotomicForms.Section9
