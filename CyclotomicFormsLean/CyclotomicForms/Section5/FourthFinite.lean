import CyclotomicForms.Section5.FourthGains
import CyclotomicForms.Section9.FifthSum

/-! The fourth-power cover has four conjugates and four relative
rotations for each one. Only the first factor contributes a positive
gain. It assumes the full order once at each rational prime. -/

namespace CyclotomicForms.Section5

open Section2 Section3 Section9 OAI.NumberTheory.Beal.Cyclic Finset
noncomputable section

variable {X y z : ℤ}

def RotationEstimate : Prop :=
  ∀ {ℓ : Nat.Primes} {u v I : PadicAlgCl ℓ.val} {a b c : ℝ},
    I^2 = -1 → (a = 0 ∨ 4 ≤ a) → (b = 0 ∨ 4 ≤ b) → (c = 0 ∨ 4 ≤ c) →
    ((a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0)) →
    (ℓ.val = 2 ∨ ℓ.val = 3 ∨ ℓ.val = 5 → a = 0 ∧ b = 0 ∧ c = 0) →
    atOrder (v^4-u^4) a → atOrder (u^4) b → atOrder (v^4) c →
    ∃ d : Fin 4 → ℝ, (∀ i : Fin 4,
      Shape.hex.Local ℓ 4 ((I * (v + I^i.val * u))/(v - I^i.val * u)) (d i) ∧
      Shape.hex.padMin (I * (v + I^i.val * u)) (v - I^i.val * u) = 0) ∧
    4 * gain rhoHex 4 4 2 * a - 4 * fourthLoss ℓ.val ≤ ∑ i, d i

private theorem bound_per_prime {p : Nat.Primes} {w : PadicAlgCl p.val}
    (hw : IsPrimitiveRoot w 5) (j : Fin 4) (d : Fin 4 → Fin 4 → ℝ)
    (hd : ∀ i, 4 * gain rhoHex 4 4 2 * slot w j 4 z (orb w i) -
        4 * fourthLoss p.val ≤ ∑ k, d i k) :
    ↑(Fintype.card (Fin 4 × Fin 4)) * fourthGain z p.val ≤
      ∑ k : Fin 4 × Fin 4, d k.1 k.2 := by
  rw [Fintype.sum_prod_type]
  apply le_trans _ (sum_le_sum (s := univ) (fun i _ => hd i))
  have h : ∃! i, orb w i = orb w j := ⟨j,rfl,fun _ he => orb_inj hw he⟩
  have hv := slot_sum (f := id) h 4 z rfl
  simp only [id_eq] at hv
  rw [sum_sub_distrib, ← Finset.mul_sum, hv, sum_const]
  simp only [card_univ, Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat, fourthGain, localOrder]
  exact le_of_eq (by ring)

theorem fourth_finite (hr : RotationEstimate) (hs : IsSolution 5 X y z 0 4)
    (hj : ∀ {p : Nat.Primes} {w : PadicAlgCl p.val}, IsPrimitiveRoot w 5 →
      ∃ j, FifthJets w j X y z 4 0)
    (w I : Qbar) (u v : Fin 4 → Qbar) (hw : IsPrimitiveRoot w 5) (hI : I^2 = -1)
    (hu : ∀ i, let t := orb w i; (u i)^4 = -(t * (1+t) * ((X:Qbar)+y*t^2)))
    (hv : ∀ i, let t := orb w i; (v i)^4 = -t * ((X:Qbar)+y*t^3)) :
    AtFinite .hex 4 (primes (fourthGain z)) (fun _ => 0)
      (fun k : Fin 4 × Fin 4 => I * (v k.1 + I^k.2.val * u k.1))
      (fun k : Fin 4 × Fin 4 => v k.1 - I^k.2.val * u k.1) := by
  intro p σ
  have hw' := hw.map_of_injective σ.injective
  obtain ⟨j,hjets⟩ := hj hw'
  have hI' : σ I ^ 2 = -1 := by rw [← map_pow, hI, map_neg, map_one]
  let a := fun (i k : Fin 4) => I * (v i + I^k.val * u i)
  let b := fun (i k : Fin 4) => v i - I^k.val * u i
  have hrot (i : Fin 4) : ∃ d : Fin 4 → ℝ, (∀ k : Fin 4,
        Shape.hex.Local p 4 (σ (a i k) / σ (b i k)) (d k) ∧
        Shape.hex.padMin (σ (a i k)) (σ (b i k)) = 0) ∧
      4 * gain rhoHex 4 4 2 * slot (σ w) j 4 z (orb (σ w) i) -
        4 * fourthLoss p.val ≤ ∑ k, d k := by
    let t := orb (σ w) i
    have ht := orb_prim hw' i
    have ht' := fifth_triple (u := σ (u i)^4) (v := σ (v i)^4) hw' hjets i
    have hh := ht' (by rw [← map_pow, hu]; simp [orb])
      (by rw [← map_pow, hv]; simp [orb])
    obtain ⟨hA,hB,hC⟩ := hh
    simp only [a, b, map_mul, map_add, map_pow, map_sub]
    have big (s : PadicAlgCl p.val) :
        slot (σ w) j 4 z s = 0 ∨ 4 ≤ slot (σ w) j 4 z s := by
      simpa only [Nat.cast_ofNat] using slot_big (σ w) s j 4 z
    refine hr hI' (big t) (big (t^2)) (big (t^3)) (separated ht _ j 4 z) ?_ hA hB hC
    intro h
    simp [slot, small_slot_zero hs h]
  choose d hl hd using hrot
  refine ⟨fun k => d k.1 k.2, fun k => ⟨(hl k.1 k.2).1,(hl k.1 k.2).2.le⟩, ?_⟩
  refine le_trans (bound_per_prime hw' j d hd) (sum_le_sum (fun k _ => ?_))
  exact le_add_of_nonneg_right (hl k.1 k.2).2.ge

end
end CyclotomicForms.Section5
