import CyclotomicForms.Section9.FifthOrbit
import CyclotomicForms.Section9.LocalFlags

/-! The three factors of the fifth-index cover at a fixed finite place.
The normalizing denominator is the same for all three factors.
The extra two unit factors for the second and third roots account for
the difference between this normalization and the one for each root. -/

namespace CyclotomicForms.Section9
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Section3
open scoped Classical
noncomputable section

variable {ℓ : Nat.Primes} {X y z : ℤ} {q ε : ℕ}
  {w u v t : PadicAlgCl ℓ.val} {j : Fin 4}

/-- The order is carried by just one conjugate at each prime. -/
def slot (w : PadicAlgCl ℓ.val) (j : Fin 4) (q : ℕ) (z : ℤ)
    (t : PadicAlgCl ℓ.val) : ℝ :=
  if t = orb w j then q * localOrder ℓ z else 0

def cost (ℓ : Nat.Primes) : ℝ := if ℓ.val = 5 then 3/4 else 0

def atOrder (x : PadicAlgCl ℓ.val) (m : ℝ) : Prop :=
  JExact x m (if m = 0 then -(cost ℓ) else m-1)

def FifthJets (w : PadicAlgCl ℓ.val) (j : Fin 4) (X y z : ℤ) (q ε : ℕ) : Prop :=
  ∀ t : PadicAlgCl ℓ.val, IsPrimitiveRoot t 5 →
    JExact t 0 (-(cost ℓ)) ∧ JExact (1+t) 0 (-(cost ℓ)) ∧
    atOrder (((X:PadicAlgCl ℓ.val)+(y:PadicAlgCl ℓ.val)*t)/(1-t)^ε) (slot w j q z t)

private theorem scale {a b : PadicAlgCl ℓ.val} {m : ℝ}
    (ha : JExact a 0 (-(cost ℓ))) (hb : atOrder b m) : atOrder (a*b) m := by
  unfold atOrder at *
  have hd : cost ℓ ≤ 1 := by unfold cost; split <;> norm_num
  have h := ha.mul hb
  rw [zero_add, zero_add] at h
  apply h.mono
  split <;> rename_i hm
  · simp [hm]
  · exact le_min le_rfl (by linarith only [hd])

private theorem unit_mul {a b : PadicAlgCl ℓ.val} {d : ℝ}
    (ha : JExact a 0 d) (hb : JExact b 0 d) : JExact (a*b) 0 d := by
  simpa only [zero_add, min_self] using ha.mul hb

private theorem unit_pow {a : PadicAlgCl ℓ.val} {d : ℝ}
    (ha : JExact a 0 (-d)) (n : ℕ) : JExact (a^n) 0 (-d) := by
  have h : JExact a 0 (0-d) := by simpa using ha
  simpa only [mul_zero, zero_sub] using h.pow_loss n

theorem slot_big (w t : PadicAlgCl ℓ.val) (j : Fin 4) (q : ℕ) (z : ℤ) :
    slot w j q z t = 0 ∨ (q : ℝ) ≤ slot w j q z t := by
  unfold slot localOrder
  split
  · by_cases h : z.natAbs.factorization ℓ.val = 0
    · simp [h]
    right
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  · exact .inl rfl

theorem small_slot_zero (hs : IsSolution 5 X y z ε q)
    (h : ℓ.val = 2 ∨ ℓ.val = 3 ∨ ℓ.val = 5) :
    localOrder ℓ z = 0 := by
  apply order_zero
  intro hd
  have hu := hs.prime_factor_modEq_one ℓ.property hd
  rcases h with h|h|h <;> rw [h] at hu <;> exact absurd hu (by decide)

theorem separated (hw : IsPrimitiveRoot t 5) (w : PadicAlgCl ℓ.val) (j : Fin 4)
    (q : ℕ) (z : ℤ) :
    (slot w j q z t = 0 ∧ slot w j q z (t^2) = 0) ∨
    (slot w j q z t = 0 ∧ slot w j q z (t^3) = 0) ∨
    (slot w j q z (t^2) = 0 ∧ slot w j q z (t^3) = 0) := by
  have h12 : t ≠ t^2 := fun h => (by decide : (1 : ℕ) ≠ 2)
    (hw.pow_inj (by decide) (by decide) (by rw [pow_one]; exact h))
  have h13 : t ≠ t^3 := fun h => (by decide : (1 : ℕ) ≠ 3)
    (hw.pow_inj (by decide) (by decide) (by rw [pow_one]; exact h))
  have h23 : t^2 ≠ t^3 := fun h => (by decide : (2 : ℕ) ≠ 3)
    (hw.pow_inj (by decide) (by decide) h)
  by_cases h1 : t = orb w j
  · exact .inr (.inr (by simp [slot, ← h1, Ne.symm h12, Ne.symm h13]))
  by_cases h2 : t^2 = orb w j
  · exact .inr (.inl (by simp [slot, ← h2, h12, Ne.symm h23]))
  exact .inl (by simp [slot, h1, h2])

private theorem rescale {r a : PadicAlgCl ℓ.val} {m : ℝ}
    (ht : IsPrimitiveRoot t 5) (hr : IsPrimitiveRoot r 5)
    (he : 1 - r = (1 - t)*a) (ha : JExact a 0 (-(cost ℓ)))
    (hb : atOrder (((X:PadicAlgCl ℓ.val)+(y:PadicAlgCl ℓ.val)*r)/(1-r)^ε) m) :
    atOrder (((X:PadicAlgCl ℓ.val)+(y:PadicAlgCl ℓ.val)*r)/(1-t)^ε) m := by
  have h := scale (unit_pow ha ε) hb
  have h1 := sub_ne_zero.mpr (ht.ne_one (by decide)).symm
  have h2 := sub_ne_zero.mpr (hr.ne_one (by decide)).symm
  rw [he] at h h2
  have h3 := right_ne_zero_of_mul h2
  rw [mul_pow, show a^ε * (((X:PadicAlgCl ℓ.val)+(y:PadicAlgCl ℓ.val)*r) /
    ((1-t)^ε*a^ε)) = ((X:PadicAlgCl ℓ.val)+(y:PadicAlgCl ℓ.val)*r)/(1-t)^ε by
      field_simp] at h
  exact h

def placeScore (w : PadicAlgCl ℓ.val) (j : Fin 4) (q : ℕ) (z : ℤ) (i : Fin 4) : ℝ :=
  activeScore q shortRho (slot w j q z (orb w i ^ 2)) +
  activeScore q longRho (slot w j q z (orb w i ^ 3)) -
  (if ℓ.val = 3 then 1/2 else 0) - (if ℓ.val = 5 then 3/4 else 0)

theorem fifth_triple
    (hw : IsPrimitiveRoot w 5) (hj : FifthJets w j X y z q ε) (i : Fin 4)
    (hu : u = -(orb w i * (1+orb w i) *
      ((X:PadicAlgCl ℓ.val)+(y:PadicAlgCl ℓ.val)*orb w i^2)/(1-orb w i)^ε))
    (hv : v = -orb w i * ((X:PadicAlgCl ℓ.val)+(y:PadicAlgCl ℓ.val)*orb w i^3) /
      (1-orb w i)^ε) :
    let a := slot w j q z (orb w i)
    let b := slot w j q z (orb w i ^ 2)
    let c := slot w j q z (orb w i ^ 3)
    atOrder (v-u) a ∧ atOrder u b ∧ atOrder v c := by
  let t := orb w i
  have ht : IsPrimitiveRoot t 5 := orb_prim hw i
  obtain ⟨ht0, ht1, hA⟩ := hj t ht
  have hB := rescale ht (orb_two ht) (by ring) ht1 (hj _ (orb_two ht)).2.2
  have he : 1 - t^3 = (1-t) * (-(t^3) * (1+t)) := by
    linear_combination -ht.pow_eq_one
  have hC := rescale ht (orb_three ht) he
    (unit_mul (unit_pow ht0 3).neg ht1) (hj _ (orb_three ht)).2.2
  refine ⟨?_,?_,?_⟩
  · rw [hv, hu, show -orb w i * ((X:PadicAlgCl ℓ.val)+(y:PadicAlgCl ℓ.val)*orb w i^3) /
        (1-orb w i)^ε - -(orb w i * (1+orb w i) *
        ((X:PadicAlgCl ℓ.val)+(y:PadicAlgCl ℓ.val)*orb w i^2)/(1-orb w i)^ε) =
        (orb w i)^2 * (((X:PadicAlgCl ℓ.val)+(y:PadicAlgCl ℓ.val)*orb w i)/(1-orb w i)^ε)
        by ring]
    exact scale (unit_pow ht0 2) hA
  · rw [hu, mul_div_assoc, ← neg_mul]
    exact scale (unit_mul ht0 ht1).neg hB
  · rw [hv, mul_div_assoc]
    exact scale ht0.neg hC

theorem fifth_at_place (hs : IsSolution 5 X y z ε q) (hq : 5 ≤ q)
    (hw : IsPrimitiveRoot w 5) (hj : FifthJets w j X y z q ε) (i : Fin 4)
    (hu : u^2 = -(orb w i * (1+orb w i) *
      ((X:PadicAlgCl ℓ.val)+(y:PadicAlgCl ℓ.val)*orb w i^2)/(1-orb w i)^ε))
    (hv : v^2 = -orb w i * ((X:PadicAlgCl ℓ.val)+(y:PadicAlgCl ℓ.val)*orb w i^3) /
      (1-orb w i)^ε) :
    Shape.hex.Local ℓ (row q).T ((v+u)/(v-u)) (placeScore w j q z i) ∧
    Shape.hex.padMin (v+u) (v-u) = 0 := by
  let t := orb w i
  have ht : IsPrimitiveRoot t 5 := orb_prim hw i
  obtain ⟨hA,hB,hC⟩ := fifth_triple hw hj i hu hv
  refine local_flags hq (slot_big w t j q z) (slot_big w (t^2) j q z)
    (slot_big w (t^3) j q z) (separated ht w j q z) ?_ hA hB hC
  · intro h
    simp [slot, small_slot_zero hs h]

end
end CyclotomicForms.Section9
