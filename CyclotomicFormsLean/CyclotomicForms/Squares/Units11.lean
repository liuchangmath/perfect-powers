import CyclotomicForms.Squares.UnitsSigns
import CyclotomicForms.Squares.GlobalWitness

/-! Circular units and both square tests for the real field of conductor 11. -/
noncomputable section
namespace CyclotomicForms.Squares.Units
open NumberField UnifiedMatrices SquareField SquareDescent

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem row11_0 {R : Type*} [CommRing R] (t : R) (ht : t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 0) ∧ Good ψ (gen t 0) (pack t 5 1) := by
  have hx (y : R) : gen y 0 = -1 := by norm_num [gen,dir]
  have hpack : pack t 5 1 = 1 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 1 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
  refine ⟨IsUnit.of_mul_eq_one (-1) ?_,⟨0,?_⟩⟩
  · rw [hx]
    linear_combination (0)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (0)*ht

theorem row11_1 {R : Type*} [CommRing R] (t : R) (ht : t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 1) ∧ Good ψ (gen t 1) (pack t 5 18) := by
  have hx (y : R) : gen y 1 = y + 1 := by norm_num [gen,dir]
  have hpack : pack t 5 18 = t^4 + t := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 18 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (t^4 - 4*t^2 + t + 2) ?_,⟨-2*t^4 - 4*t^3 - t^2 + 2*t + 1,?_⟩⟩
  · rw [hx]
    linear_combination (1)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t - 2)*ht

theorem row11_2 {R : Type*} [CommRing R] (t : R) (ht : t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 2) ∧ Good ψ (gen t 2) (pack t 5 20) := by
  have hx (y : R) : gen y 2 = y^2 + y - 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 5 20 = t^4 + t^2 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 20 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (-t^3 + 3*t) ?_,⟨-4*t^4 - 9*t^3 - t^2 + 7*t + 2,?_⟩⟩
  · rw [hx]
    linear_combination (-1)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^3 - 2*t^2 - 6*t - 8)*ht

theorem row11_3 {R : Type*} [CommRing R] (t : R) (ht : t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 3) ∧ Good ψ (gen t 3) (pack t 5 12) := by
  have hx (y : R) : gen y 3 = y^3 + y^2 - 2*y - 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 5 12 = t^3 + t^2 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 12 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (-t^4 + 4*t^2 - 3) ?_,⟨-2*t^4 - 5*t^3 - t^2 + 3*t + 1,?_⟩⟩
  · rw [hx]
    linear_combination (-t^2 + 2)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^4 - 4*t^3 - 2*t^2 - 2*t - 2)*ht

theorem row11_4 {R : Type*} [CommRing R] (t : R) (ht : t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 4) ∧ Good ψ (gen t 4) (pack t 5 26) := by
  have hx (y : R) : gen y 4 = y^4 + y^3 - 3*y^2 - 2*y + 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 5 26 = t^4 + t^3 + t := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 26 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (t^4 - 3*t^2 + 1) ?_,⟨-t^4 - 3*t^3 - 2*t^2 + t + 1,?_⟩⟩
  · rw [hx]
    linear_combination (t^3 - 2*t)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^7 - 4*t^6 + 2*t^5 + 4*t^4 + 6*t^2 + 2*t - 4)*ht

local instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
local notation "R" => 𝓞 (K 11)
local notation "T" => t 11 (by decide)
local notation "Ψ" => φ 11 (by decide)

theorem rows_11 :
    Rows T (evalReal 11 5 (by decide) (by decide)) Ψ S11 C11 := by
  have ht := relation11 T rfl
  have hψ := phi_t 11 (by decide)
  unfold S11 C11
  obtain ⟨h0,g0⟩ := row11_0 T ht Ψ hψ
  refine Rows.cons h0 (sign_gen _ _ (by decide +kernel)) g0 ?_
  obtain ⟨h1,g1⟩ := row11_1 T ht Ψ hψ
  refine Rows.cons h1 (sign_gen _ _ (by decide +kernel)) g1 ?_
  obtain ⟨h2,g2⟩ := row11_2 T ht Ψ hψ
  refine Rows.cons h2 (sign_gen _ _ (by decide +kernel)) g2 ?_
  obtain ⟨h3,g3⟩ := row11_3 T ht Ψ hψ
  refine Rows.cons h3 (sign_gen _ _ (by decide +kernel)) g3 ?_
  obtain ⟨h4,g4⟩ := row11_4 T ht Ψ hψ
  refine Rows.cons h4 (sign_gen _ _ (by decide +kernel)) g4 ?_
  exact Rows.nil

theorem positive_11 {u : Rˣ} (hu : ∀ σ : R →+* ℝ, 0 < σ (u:R)) : IsSquare u :=
  rows_11.positive (degree 11 (by decide)) (adjoin 11 (by decide)) (phi_t 11 (by decide))
    S11_full (fun _ ↦ hu _)

theorem mod_four_11 {u : Rˣ} (hu : (4:R) ∣ (u:R)^2-Ψ (u:R)) : IsSquare u :=
  rows_11.mod_four (degree 11 (by decide)) (adjoin 11 (by decide)) (phi_t 11 (by decide))
    S11_full C11_full (by simpa only [Good,mul_zero,zero_mul,sub_zero] using hu)

theorem mod_four_square_11 {u : Rˣ} (hu : ∃ r : R, (4:R) ∣ (u:R)-r^2) : IsSquare u :=
  rows_11.mod_four (degree 11 (by decide)) (adjoin 11 (by decide)) (phi_t 11 (by decide))
    S11_full C11_full (Good.of_mod_four (adjoin 11 (by decide)) (phi_t 11 (by decide)) hu)

end CyclotomicForms.Squares.Units
