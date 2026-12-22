import CyclotomicForms.Section10.PureRatios
import CyclotomicForms.Section10.PureGain

/-! Multiplication by a local unit balances the two archimedean sizes.
It does not change the ratio or the minimum of the two valuations. -/
namespace CyclotomicForms.Section10
open OAI.NumberTheory.Beal.Cyclic Section9 Section2 Real
open scoped Classical
noncomputable section

variable {X y z : ℤ} {w : Qbar} {u v : Fin 4 → Qbar}

private theorem scale_finite {α : Fin 4 → Qbar}
    (hα : ∀ i (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val), ‖σ (α i)‖ = 1)
    (hf : AtFinite .square (5/2) (primes (pureGain z)) (fun _ => 0) (signedV v) (plainU u)) :
    AtFinite .square (5/2) (primes (pureGain z)) (fun _ => 0)
      (fun j : Fin 4 × Bool => α j.1 * signedV v j)
      (fun j : Fin 4 × Bool => α j.1 * plainU u j) := by
  intro p σ
  obtain ⟨d,hd,hs⟩ := hf p σ
  have hm (i : Fin 4 × Bool) :
      Shape.square.padMin (σ (α i.1 * signedV v i)) (σ (α i.1 * plainU u i)) =
      Shape.square.padMin (σ (signedV v i)) (σ (plainU u i)) := by
    simp only [Shape.padMin, padVal, map_mul, norm_mul, hα, one_mul]
  refine ⟨d,fun i => ?_,?_⟩
  · have hn : σ (α i.1) ≠ 0 := norm_ne_zero_iff.mp (by rw [hα]; norm_num)
    rw [hm, map_mul, map_mul, mul_div_mul_left _ _ hn]
    exact hd i
  · simpa only [hm] using hs

theorem envelope_of_balance (hs : IsSolution 5 X y z 0 5) (hw : IsPrimitiveRoot w 5)
    (hu : ∀ i, (u i)^2 = PureRatios.U X y (orb w i))
    (hv : ∀ i, (v i)^2 = PureRatios.V X y (orb w i))
    (hf : AtFinite .square (5/2) (primes (pureGain z)) (fun _ => 0) (signedV v) (plainU u))
    (ha : ∃ α : Fin 4 → Qbar, (∀ i, α i ≠ 0) ∧
      (∀ i (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val), ‖σ (α i)‖ = 1) ∧
      ∀ i (σ : Qbar →+* ℂ), log (‖σ (α i * v i)‖ + ‖σ (α i * u i)‖) ≤
        5 * log (|z| : ℤ) / 8 + log 2 + 0.0074) :
    Envelope .square (5/2) (max 9 (5*log (|z| : ℤ)/8 + log 2 + 0.0074))
      (primes (pureGain z)) 16 := by
  obtain ⟨α,hα,hp,harch⟩ := ha
  obtain ⟨w₀,hw₀⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) (by decide : 0 < 2)
  let r := PureRatios.quotients u v
  refine ⟨w₀,PureRatios.table r,Fin 4 × Bool,inferInstance,inferInstance,
    fun i => α i.1 * signedV v i,fun i => α i.1 * plainU u i,fun _ => 0,
    ?_,PureRatios.card r,PureRatios.stable hw hu hv w₀,PureRatios.table_good hw hu hv hs,
    ?_,?_,?_,?_,scale_finite hp hf⟩
  · simp [Shape.Root,Shape.e,hw₀]
  · intro i
    rw [mul_div_mul_left _ _ (hα _)]
    exact PureRatios.mem r i
  · simp [Function.HasFiniteSupport]
  · simp [primeSum]
  · rintro ⟨i,b⟩ σ
    have h := (harch i σ).trans (le_max_right (9:ℝ) _)
    cases b <;> simpa [signedV,plainU,Shape.n, mul_neg] using h

end
end CyclotomicForms.Section10
