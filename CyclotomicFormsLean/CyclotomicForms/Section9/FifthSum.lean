import CyclotomicForms.Section9.FifthPlace
import CyclotomicForms.Section9.FifthGains
import CyclotomicForms.Section9.FifthEnvelope

/-! At each place the full order occurs once in each family of
conjugates. The two unique indices need not coincide. -/
namespace CyclotomicForms.Section9

open OAI.NumberTheory.Beal.Cyclic Section2 Section3 Finset
open scoped Classical
noncomputable section

variable {ℓ : Nat.Primes} {X y z : ℤ} {ε q : ℕ}

theorem slot_sum {w : PadicAlgCl ℓ.val} {j : Fin 4}
    {r : Fin 4 → PadicAlgCl ℓ.val} (h : ∃! i, r i = orb w j)
    (q : ℕ) (z : ℤ) {f : ℝ → ℝ} (hf : f 0 = 0) :
    ∑ i : Fin 4, f (slot w j q z (r i)) = f (q * localOrder ℓ z) := by
  obtain ⟨k,hk,hu⟩ := h
  rw [Finset.sum_eq_single k]
  · simp [slot, hk]
  · intro i _ hne
    have hn : r i ≠ orb w j := fun e => hne (hu i e)
    simp [slot, hn, hf]
  · simp

theorem sum_placeScore {w : PadicAlgCl ℓ.val} (hw : IsPrimitiveRoot w 5)
    (j : Fin 4) (q : ℕ) (z : ℤ) :
    ∑ i : Fin 4, placeScore w j q z i = 4 * fifthGain q z ℓ.val := by
  unfold placeScore
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib,
    slot_sum (r := fun i => orb w i ^ 2) (f := activeScore q shortRho) (orb_perm hw j) q z
      (by simp [activeScore]),
    slot_sum (r := fun i => orb w i ^ 3) (f := activeScore q longRho) (orb_perm_three hw j) q z
      (by simp [activeScore])]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, fifthGain,
    localOrder]
  ring

/-- Construction of the envelope from estimates on individual normalized factors. -/
theorem cover_of_jets (hs : IsSolution 5 X y z ε q) (hy : |y| < X) (hq : 5 ≤ q)
    (hj : ∀ {p : Nat.Primes} {w : PadicAlgCl p.val}, IsPrimitiveRoot w 5 →
      ∃ j, FifthJets w j X y z q ε) : QuinticCover q X z := by
  obtain ⟨S,M,N,hd⟩ := fifth_gain_data q z
  refine ⟨S,M,N,fifthGain q z,hd,fifth_envelope hs hy ?_⟩
  intro w u v hw hu hv p σ
  have hw' := hw.map_of_injective σ.injective
  obtain ⟨j,hjets⟩ := hj hw'
  have loc (i : Fin 4) :
      Shape.hex.Local p (row q).T (σ (v i + u i) / σ (v i - u i))
        (placeScore (σ w) j q z i) ∧ Shape.hex.padMin (σ (v i + u i)) (σ (v i - u i)) = 0 := by
    rw [map_add, map_sub]
    apply fifth_at_place hs hq hw' hjets i
    · rw [← map_pow, hu]
      simp only [orb, map_neg, map_div₀, map_mul, map_add, map_intCast, map_pow, map_one, map_sub]
    · rw [← map_pow, hv]
      simp only [orb, map_neg, map_div₀, map_mul, map_add, map_intCast, map_pow, map_one, map_sub]
  refine ⟨placeScore (σ w) j q z, fun i => ⟨(loc i).1,(loc i).2.le⟩, ?_⟩
  simp only [fun i => (loc i).2, add_zero, Fintype.card_fin, Nat.cast_ofNat, primes,
    sum_placeScore hw', le_refl]

end
end CyclotomicForms.Section9
