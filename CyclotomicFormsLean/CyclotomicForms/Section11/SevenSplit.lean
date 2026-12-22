import CyclotomicForms.Section11.SevenSplitTable

/-! Local restrictions on the projective coordinates of a seventh factor.
A comparison of characters only uses pairs of nonzero numerators. -/
namespace CyclotomicForms.Section11.SevenSplit
open Residue

variable {ℓ ε : ℕ} {x y k : ℤ} {a : Fin 4 → ℤ}

private def ev (v : V) (w : ZMod ℓ) : ZMod ℓ := v.a + v.b*w + v.c*w^2 + v.d*w^3

private theorem ev_prod {t : ℕ} (hp : ℓ ∈ primes) (ht : t ∈ roots ℓ) (v w : V) :
    ev (v.prod w) (t : ZMod ℓ) = ev v (t : ZMod ℓ) * ev w (t : ZMod ℓ) := by
  have hr := root_props hp ht
  simp only [ev, V.prod]
  push_cast
  linear_combination
    - ((v.b:ZMod ℓ)*w.d+v.c*w.c+v.d*w.b) * hr.2 -
    ((v.c:ZMod ℓ)*w.d+v.d*w.c+v.d*w.d*(t:ZMod ℓ)) * hr.1

private theorem ev_seven {t : ℕ} (hp : ℓ ∈ primes) (ht : t ∈ roots ℓ) (v : V) :
    ev v.seven (t : ZMod ℓ) = ev v (t : ZMod ℓ) ^ 7 := by
  simp only [V.seven, ev_prod hp ht]
  ring

private theorem ev_factor [NeZero ℓ] (t : ℕ) :
    (denom ℓ ε k t : ZMod ℓ) = ev (V.factor ε k) (t : ZMod ℓ) := by
  let v := V.factor ε k
  let c : ℤ := v.a + v.b*t + v.c*(t:ℤ)^2 + v.d*(t:ℤ)^3
  change (↑(c % ℓ).toNat : ZMod ℓ) = ev v (t : ZMod ℓ)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne ℓ)),
    ZMod.intCast_mod]
  simp [c, ev]

private theorem local_eq [NeZero ℓ] {t : ℕ} (hp : ℓ ∈ primes) (ht : t ∈ roots ℓ)
    (hf : SeventhFactor x y k ε a) :
    (x : ZMod ℓ) + (t : ZMod ℓ)*y =
      (denom ℓ ε k t : ZMod ℓ) * (ev (ofCoeffs a) (t : ZMod ℓ))^7 := by
  have h := congrArg (fun v => ev v (t : ZMod ℓ)) (CRTBox.coordinates hf)
  dsimp only [CRTBox.value] at h
  rw [ev_prod hp ht, ev_seven hp ht, ← ev_factor] at h
  rw [h]
  simp [ev, mul_comm]

private theorem val_pow (ℓ t : ℕ) :
    chi ℓ t = ((t : ZMod ℓ) ^ ((ℓ-1)/7)).val := by
  unfold chi
  rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_mod]

private theorem pass_of_scale {X Y : ℕ} {v : ZMod ℓ} (hp : ℓ ∈ primes)
    (hf : SeventhFactor x y k ε a) (hv : v ≠ 0)
    (hx : (x : ZMod ℓ) = v * X) (hy : (y : ZMod ℓ) = v * Y) :
    passes ℓ ε k X Y = true := by
  let : Fact ℓ.Prime := ⟨(prime_props hp).1⟩
  let n := (ℓ-1)/7
  have he (t : ℕ) (ht : t ∈ roots ℓ) (hn : (X+t*Y) % ℓ ≠ 0) :
      (v * (↑(X+t*Y) : ZMod ℓ))^n = (denom ℓ ε k t : ZMod ℓ)^n := by
    let b := ev (ofCoeffs a) (t : ZMod ℓ)
    have h : v * (↑(X+t*Y) : ZMod ℓ) = (denom ℓ ε k t : ZMod ℓ) * b^7 := by
      have h' := local_eq hp ht hf
      rw [hx, hy] at h'
      push_cast
      exact (by ring : v * ((X : ZMod ℓ) + t*Y) = v*X + (t : ZMod ℓ)*(v*Y)).trans h'
    have hne : (↑(X+t*Y) : ZMod ℓ) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, ← Nat.modEq_zero_iff_dvd]
      exact hn
    have hb : b ≠ 0 := by
      intro hb
      exact mul_ne_zero hv hne (by rw [h, hb]; simp)
    rw [h, mul_pow, ← pow_mul, show 7*n = ℓ-1 from Nat.mul_div_cancel' (prime_props hp).2,
      ZMod.pow_card_sub_one_eq_one hb, mul_one]
  apply List.all_eq_true.mpr
  intro t ht
  apply List.all_eq_true.mpr
  intro u hu
  dsimp only
  by_cases ht0 : (X+t*Y)%ℓ = 0
  · simp [ht0]
  by_cases hu0 : (X+u*Y)%ℓ = 0
  · simp [hu0]
  simp only [Bool.or_eq_true, beq_iff_eq]
  right
  rw [val_pow, val_pow]
  apply congrArg ZMod.val
  apply mul_left_cancel₀ (pow_ne_zero n hv)
  rw [← mul_pow, ← mul_pow, Nat.cast_mul (X+t*Y), Nat.cast_mul (X+u*Y),
    ← mul_assoc, ← mul_assoc, mul_pow, mul_pow (v * (↑(X+u*Y) : ZMod ℓ)), he t ht ht0, he u hu hu0]
  exact mul_comm _ _


private theorem projective (hf : SeventhFactor x y k ε a)
    (hr : axis ε k ∨ plus ε k ∨ minus ε k) (hp : ℓ ∈ primes) :
    ((ℓ : ℤ) ∣ y ∧ ((ℓ : ℤ) ∣ x ∨ axis ε k)) ∨
    ∃ s ∈ slopes ℓ ε k, x ≡ (s : ℤ)*y [ZMOD (ℓ : ℤ)] := by
  let : Fact ℓ.Prime := ⟨(prime_props hp).1⟩
  by_cases hy : (y : ZMod ℓ) = 0
  · left
    refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd y ℓ).mp hy, ?_⟩
    by_cases hx : (x : ZMod ℓ) = 0
    · exact .inl ((ZMod.intCast_zmod_eq_zero_iff_dvd x ℓ).mp hx)
    · exact .inr (at_infinity hp hr (pass_of_scale hp hf hx (by simp) (by simpa)))
  · right
    let s := ((x : ZMod ℓ) / y).val
    have hs : (x : ZMod ℓ) = (y : ZMod ℓ) * s := by
      rw [show (s : ZMod ℓ) = (x : ZMod ℓ)/y from ZMod.natCast_zmod_val _,
        mul_div_cancel₀ _ hy]
    refine ⟨s, at_finite hp hr (ZMod.val_lt _) (pass_of_scale hp hf hy hs (by simp)), ?_⟩
    apply (ZMod.intCast_eq_intCast_iff _ _ ℓ).mp
    push_cast
    rw [hs, mul_comm]

theorem slope (hf : SeventhFactor x y k ε a)
    (hr : axis ε k ∨ plus ε k ∨ minus ε k) (hp : ℓ ∈ primes) :
    (ℓ : ℤ) ∣ y ∨ ∃ s ∈ slopes ℓ ε k, x ≡ (s : ℤ)*y [ZMOD (ℓ : ℤ)] :=
  (projective hf hr hp).imp_left And.left

theorem dvd_mul (hf : SeventhFactor x y k ε a) (hr : axis ε k)
    (hp : ℓ ∈ [71,211,281,631]) : (ℓ : ℤ) ∣ x*y := by
  have hp' : ℓ ∈ primes := by simp [primes] at hp ⊢; omega
  rcases slope hf (.inl hr) hp' with hy|⟨s,hs,he⟩
  · exact dvd_mul_of_dvd_right hy _
  have hz : s = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> simpa [slopes, hr] using hs
  rw [hz, Nat.cast_zero, zero_mul, Int.modEq_zero_iff_dvd] at he
  exact dvd_mul_of_dvd_left he _

private theorem in_primes (hp : ℓ ∈ [71,211,281,421,491,701,911]) :
    ℓ ∈ primes ∧ ℓ ≠ 631 := by
  simp [primes] at hp ⊢
  omega

theorem dvd_sub (hf : SeventhFactor x y k ε a) (hr : plus ε k)
    (hp : ℓ ∈ [71,211,281,421,491,701,911]) : (ℓ : ℤ) ∣ x-y := by
  obtain ⟨hp',hℓ⟩ := in_primes hp
  have ha : ¬axis ε k := by unfold plus at hr; unfold axis; omega
  rcases projective hf (.inr (.inl hr)) hp' with ⟨hy,hx⟩|⟨s,hs,he⟩
  · exact _root_.dvd_sub (hx.resolve_right ha) hy
  have hz : s = 1 := by simpa [slopes, hr, ha, hℓ] using hs
  rw [hz, Nat.cast_one, one_mul] at he
  exact Int.modEq_iff_dvd.mp he.symm

theorem dvd_add (hf : SeventhFactor x y k ε a) (hr : minus ε k)
    (hp : ℓ ∈ [71,211,281,421,491,701,911]) : (ℓ : ℤ) ∣ x+y := by
  obtain ⟨hp',hℓ⟩ := in_primes hp
  have ha : ¬axis ε k := by unfold minus at hr; unfold axis; omega
  have hb : ¬plus ε k := by unfold minus at hr; unfold plus; omega
  rcases projective hf (.inr (.inr hr)) hp' with ⟨hy,hx⟩|⟨s,hs,he⟩
  · exact _root_.dvd_add (hx.resolve_right ha) hy
  have hz : s = ℓ-1 := by simpa [slopes, ha, hb, hℓ] using hs
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp
  rw [← ZMod.intCast_eq_intCast_iff, hz] at he
  push_cast at he ⊢
  rw [he, Nat.cast_sub (prime_props hp').1.pos, ZMod.natCast_self]
  ring

end CyclotomicForms.Section11.SevenSplit

