import CyclotomicForms.Squares.UnitsSigns
import CyclotomicForms.Squares.GlobalWitness

/-! Circular units and both square tests for the real field of conductor 7. -/
noncomputable section
namespace CyclotomicForms.Squares.Units
open NumberField UnifiedMatrices SquareField SquareDescent

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem row7_0 {R : Type*} [CommRing R] (t : R) (ht : t^3 + t^2 - 2*t - 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 0) ∧ Good ψ (gen t 0) (pack t 3 1) := by
  have hx (y : R) : gen y 0 = -1 := by norm_num [gen,dir]
  have hpack : pack t 3 1 = 1 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 1 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
  refine ⟨IsUnit.of_mul_eq_one (-1) ?_,⟨0,?_⟩⟩
  · rw [hx]
    linear_combination (0)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (0)*ht

theorem row7_1 {R : Type*} [CommRing R] (t : R) (ht : t^3 + t^2 - 2*t - 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 1) ∧ Good ψ (gen t 1) (pack t 3 4) := by
  have hx (y : R) : gen y 1 = y + 1 := by norm_num [gen,dir]
  have hpack : pack t 3 4 = t^2 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 4 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
  refine ⟨IsUnit.of_mul_eq_one (-t^2 + 2) ?_,⟨-t^2 - t,?_⟩⟩
  · rw [hx]
    linear_combination (-1)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t - 2)*ht

theorem row7_2 {R : Type*} [CommRing R] (t : R) (ht : t^3 + t^2 - 2*t - 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 2) ∧ Good ψ (gen t 2) (pack t 3 7) := by
  have hx (y : R) : gen y 2 = y^2 + y - 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 3 7 = t^2 + t + 1 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 7 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (t^2 - 1) ?_,⟨-t^2 - 2*t - 1,?_⟩⟩
  · rw [hx]
    linear_combination (t)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^3 - 4*t^2 - 4*t - 2)*ht

local instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "R" => 𝓞 (K 7)
local notation "T" => t 7 (by decide)
local notation "Ψ" => φ 7 (by decide)

theorem rows_7 :
    Rows T (evalReal 7 3 (by decide) (by decide)) Ψ S7 C7 := by
  have ht := relation7 T rfl
  have hψ := phi_t 7 (by decide)
  unfold S7 C7
  obtain ⟨h0,g0⟩ := row7_0 T ht Ψ hψ
  refine Rows.cons h0 (sign_gen _ _ (by decide +kernel)) g0 ?_
  obtain ⟨h1,g1⟩ := row7_1 T ht Ψ hψ
  refine Rows.cons h1 (sign_gen _ _ (by decide +kernel)) g1 ?_
  obtain ⟨h2,g2⟩ := row7_2 T ht Ψ hψ
  refine Rows.cons h2 (sign_gen _ _ (by decide +kernel)) g2 ?_
  exact Rows.nil

theorem positive_7 {u : Rˣ} (hu : ∀ σ : R →+* ℝ, 0 < σ (u:R)) : IsSquare u :=
  rows_7.positive (degree 7 (by decide)) (adjoin 7 (by decide)) (phi_t 7 (by decide))
    S7_full (fun _ ↦ hu _)

theorem mod_four_7 {u : Rˣ} (hu : (4:R) ∣ (u:R)^2-Ψ (u:R)) : IsSquare u :=
  rows_7.mod_four (degree 7 (by decide)) (adjoin 7 (by decide)) (phi_t 7 (by decide))
    S7_full C7_full (by simpa only [Good,mul_zero,zero_mul,sub_zero] using hu)

theorem mod_four_square_7 {u : Rˣ} (hu : ∃ r : R, (4:R) ∣ (u:R)-r^2) : IsSquare u :=
  rows_7.mod_four (degree 7 (by decide)) (adjoin 7 (by decide)) (phi_t 7 (by decide))
    S7_full C7_full (Good.of_mod_four (adjoin 7 (by decide)) (phi_t 7 (by decide)) hu)

end CyclotomicForms.Squares.Units
