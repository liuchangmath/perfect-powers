import CyclotomicForms.Squares.UnitsSigns
import CyclotomicForms.Squares.GlobalWitness

/-! Circular units and both square tests for the real field of conductor 13. -/
noncomputable section
namespace CyclotomicForms.Squares.Units
open NumberField UnifiedMatrices SquareField SquareDescent

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem row13_0 {R : Type*} [CommRing R] (t : R) (ht : t^6 + t^5 - 5*t^4 - 4*t^3 + 6*t^2 + 3*t - 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 0) ∧ Good ψ (gen t 0) (pack t 6 1) := by
  have hx (y : R) : gen y 0 = -1 := by norm_num [gen,dir]
  have hpack : pack t 6 1 = 1 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 1 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
  refine ⟨IsUnit.of_mul_eq_one (-1) ?_,⟨0,?_⟩⟩
  · rw [hx]
    linear_combination (0)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (0)*ht

theorem row13_1 {R : Type*} [CommRing R] (t : R) (ht : t^6 + t^5 - 5*t^4 - 4*t^3 + 6*t^2 + 3*t - 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 1) ∧ Good ψ (gen t 1) (pack t 6 46) := by
  have hx (y : R) : gen y 1 = y + 1 := by norm_num [gen,dir]
  have hpack : pack t 6 46 = t^5 + t^3 + t^2 + t := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 46 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (-t^5 + 5*t^3 - t^2 - 5*t + 2) ?_,⟨-3*t^5 - 6*t^4 - t^3 + 3*t^2 + t,?_⟩⟩
  · rw [hx]
    linear_combination (-1)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t - 2)*ht

theorem row13_2 {R : Type*} [CommRing R] (t : R) (ht : t^6 + t^5 - 5*t^4 - 4*t^3 + 6*t^2 + 3*t - 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 2) ∧ Good ψ (gen t 2) (pack t 6 49) := by
  have hx (y : R) : gen y 2 = y^2 + y - 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 6 49 = t^5 + t^4 + 1 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 49 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (-t^5 + 4*t^3 - 2*t - 1) ?_,⟨-7*t^5 - 19*t^4 + 27*t^2 + 9*t - 4,?_⟩⟩
  · rw [hx]
    linear_combination (-t)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^3 - 4*t^2 - 8*t - 14)*ht

theorem row13_3 {R : Type*} [CommRing R] (t : R) (ht : t^6 + t^5 - 5*t^4 - 4*t^3 + 6*t^2 + 3*t - 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 3) ∧ Good ψ (gen t 3) (pack t 6 34) := by
  have hx (y : R) : gen y 3 = y^3 + y^2 - 2*y - 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 6 34 = t^5 + t := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 34 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (t^3 - 3*t) ?_,⟨-5*t^5 - 15*t^4 - 2*t^3 + 23*t^2 + 9*t - 3,?_⟩⟩
  · rw [hx]
    linear_combination (1)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^5 - 2*t^4 - 2*t^3 - 4*t^2 - 8*t - 14)*ht

theorem row13_4 {R : Type*} [CommRing R] (t : R) (ht : t^6 + t^5 - 5*t^4 - 4*t^3 + 6*t^2 + 3*t - 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 4) ∧ Good ψ (gen t 4) (pack t 6 29) := by
  have hx (y : R) : gen y 4 = y^4 + y^3 - 3*y^2 - 2*y + 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 6 29 = t^4 + t^3 + t^2 + 1 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 29 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (t^4 - 4*t^2 + 3) ?_,⟨-3*t^5 - 8*t^4 - t^3 + 7*t^2 + 2*t - 1,?_⟩⟩
  · rw [hx]
    linear_combination (t^2 - 2)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^6 - 4*t^5 - 2*t^4 - 2*t - 2)*ht

theorem row13_5 {R : Type*} [CommRing R] (t : R) (ht : t^6 + t^5 - 5*t^4 - 4*t^3 + 6*t^2 + 3*t - 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 5) ∧ Good ψ (gen t 5) (pack t 6 56) := by
  have hx (y : R) : gen y 5 = y^5 + y^4 - 4*y^3 - 3*y^2 + 3*y + 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 6 56 = t^5 + t^4 + t^3 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 56 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (t^5 - 4*t^3 + 3*t) ?_,⟨-t^5 - 4*t^4 - 3*t^3 + 3*t^2 + 2*t,?_⟩⟩
  · rw [hx]
    linear_combination (t^4 - 3*t^2 + 1)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^9 - 4*t^8 + 2*t^7 + 8*t^6 + 8*t^5 + 2*t^4 - 4*t - 2)*ht

local instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "R" => 𝓞 (K 13)
local notation "T" => t 13 (by decide)
local notation "Ψ" => φ 13 (by decide)

theorem rows_13 :
    Rows T (evalReal 13 6 (by decide) (by decide)) Ψ S13 C13 := by
  have ht := relation13 T rfl
  have hψ := phi_t 13 (by decide)
  unfold S13 C13
  obtain ⟨h0,g0⟩ := row13_0 T ht Ψ hψ
  refine Rows.cons h0 (sign_gen _ _ (by decide +kernel)) g0 ?_
  obtain ⟨h1,g1⟩ := row13_1 T ht Ψ hψ
  refine Rows.cons h1 (sign_gen _ _ (by decide +kernel)) g1 ?_
  obtain ⟨h2,g2⟩ := row13_2 T ht Ψ hψ
  refine Rows.cons h2 (sign_gen _ _ (by decide +kernel)) g2 ?_
  obtain ⟨h3,g3⟩ := row13_3 T ht Ψ hψ
  refine Rows.cons h3 (sign_gen _ _ (by decide +kernel)) g3 ?_
  obtain ⟨h4,g4⟩ := row13_4 T ht Ψ hψ
  refine Rows.cons h4 (sign_gen _ _ (by decide +kernel)) g4 ?_
  obtain ⟨h5,g5⟩ := row13_5 T ht Ψ hψ
  refine Rows.cons h5 (sign_gen _ _ (by decide +kernel)) g5 ?_
  exact Rows.nil

theorem positive_13 {u : Rˣ} (hu : ∀ σ : R →+* ℝ, 0 < σ (u:R)) : IsSquare u :=
  rows_13.positive (degree 13 (by decide)) (adjoin 13 (by decide)) (phi_t 13 (by decide))
    S13_full (fun _ ↦ hu _)

theorem mod_four_13 {u : Rˣ} (hu : (4:R) ∣ (u:R)^2-Ψ (u:R)) : IsSquare u :=
  rows_13.mod_four (degree 13 (by decide)) (adjoin 13 (by decide)) (phi_t 13 (by decide))
    S13_full C13_full (by simpa only [Good,mul_zero,zero_mul,sub_zero] using hu)

theorem mod_four_square_13 {u : Rˣ} (hu : ∃ r : R, (4:R) ∣ (u:R)-r^2) : IsSquare u :=
  rows_13.mod_four (degree 13 (by decide)) (adjoin 13 (by decide)) (phi_t 13 (by decide))
    S13_full C13_full (Good.of_mod_four (adjoin 13 (by decide)) (phi_t 13 (by decide)) hu)

end CyclotomicForms.Squares.Units
