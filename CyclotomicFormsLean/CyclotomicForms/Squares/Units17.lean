import CyclotomicForms.Squares.UnitsSigns
import CyclotomicForms.Squares.GlobalWitness

/-! Circular units and both square tests for the real field of conductor 17. -/
noncomputable section
namespace CyclotomicForms.Squares.Units
open NumberField UnifiedMatrices SquareField SquareDescent

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem row17_0 {R : Type*} [CommRing R] (t : R) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 0) ∧ Good ψ (gen t 0) (pack t 8 1) := by
  have hx (y : R) : gen y 0 = -1 := by norm_num [gen,dir]
  have hpack : pack t 8 1 = 1 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 1 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
  refine ⟨IsUnit.of_mul_eq_one (-1) ?_,⟨0,?_⟩⟩
  · rw [hx]
    linear_combination (0)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (0)*ht

theorem row17_1 {R : Type*} [CommRing R] (t : R) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 1) ∧ Good ψ (gen t 1) (pack t 8 176) := by
  have hx (y : R) : gen y 1 = y + 1 := by norm_num [gen,dir]
  have hpack : pack t 8 176 = t^7 + t^5 + t^4 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 176 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (t^7 - 7*t^5 + t^4 + 14*t^3 - 4*t^2 - 6*t + 2) ?_,⟨-4*t^7 - 8*t^6 + 3*t^5 + 12*t^4 - 7*t^2 - t + 1,?_⟩⟩
  · rw [hx]
    linear_combination (1)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t - 2)*ht

theorem row17_2 {R : Type*} [CommRing R] (t : R) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 2) ∧ Good ψ (gen t 2) (pack t 8 203) := by
  have hx (y : R) : gen y 2 = y^2 + y - 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 8 203 = t^7 + t^6 + t^3 + t + 1 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 203 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (t^7 - 6*t^5 + 9*t^3 + t^2 - 2*t - 1) ?_,⟨-14*t^7 - 38*t^6 + 17*t^5 + 100*t^4 + 21*t^3 - 64*t^2 - 19*t + 5,?_⟩⟩
  · rw [hx]
    linear_combination (t)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^3 - 4*t^2 - 12*t - 22)*ht

theorem row17_3 {R : Type*} [CommRing R] (t : R) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 3) ∧ Good ψ (gen t 3) (pack t 8 126) := by
  have hx (y : R) : gen y 3 = y^3 + y^2 - 2*y - 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 8 126 = t^6 + t^5 + t^4 + t^3 + t^2 + t := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 126 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (t^7 - 7*t^5 + 15*t^3 - 10*t + 1) ?_,⟨-17*t^7 - 51*t^6 + 25*t^5 + 159*t^4 + 36*t^3 - 114*t^2 - 33*t + 10,?_⟩⟩
  · rw [hx]
    linear_combination (t^2 - 2)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^4 - 4*t^3 - 10*t^2 - 18*t - 38)*ht

theorem row17_4 {R : Type*} [CommRing R] (t : R) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 4) ∧ Good ψ (gen t 4) (pack t 8 128) := by
  have hx (y : R) : gen y 4 = y^4 + y^3 - 3*y^2 - 2*y + 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 8 128 = t^7 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 128 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
  refine ⟨IsUnit.of_mul_eq_one (t^4 - 4*t^2 + 2) ?_,⟨-17*t^7 - 51*t^6 + 24*t^5 + 163*t^4 + 43*t^3 - 115*t^2 - 36*t + 10,?_⟩⟩
  · rw [hx]
    linear_combination (1)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^7 - 2*t^6 - 2*t^5 - 4*t^4 - 6*t^3 - 12*t^2 - 20*t - 40)*ht

theorem row17_5 {R : Type*} [CommRing R] (t : R) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 5) ∧ Good ψ (gen t 5) (pack t 8 54) := by
  have hx (y : R) : gen y 5 = y^5 + y^4 - 4*y^3 - 3*y^2 + 3*y + 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 8 54 = t^5 + t^4 + t^2 + t := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 54 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (-t^6 + 6*t^4 - 9*t^2 + 1) ?_,⟨-5*t^7 - 16*t^6 + 4*t^5 + 45*t^4 + 13*t^3 - 31*t^2 - 9*t + 3,?_⟩⟩
  · rw [hx]
    linear_combination (-t^3 + 3*t)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^7 - 4*t^6 - 4*t^3 - 2*t^2 - 10)*ht

theorem row17_6 {R : Type*} [CommRing R] (t : R) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 6) ∧ Good ψ (gen t 6) (pack t 8 157) := by
  have hx (y : R) : gen y 6 = y^6 + y^5 - 5*y^4 - 4*y^3 + 6*y^2 + 3*y - 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 8 157 = t^7 + t^4 + t^3 + t^2 + 1 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 157 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (t^6 - 6*t^4 + 10*t^2 - 4) ?_,⟨-4*t^7 - 18*t^6 - 7*t^5 + 44*t^4 + 23*t^3 - 32*t^2 - 12*t + 3,?_⟩⟩
  · rw [hx]
    linear_combination (t^4 - 4*t^2 + 3)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^11 - 2*t^10 + 6*t^9 + 2*t^8 - 6*t^7 + 2*t^6 + 8*t^5 + 6*t^4 + 2*t^3 + 2*t^2 - 2*t - 14)*ht

theorem row17_7 {R : Type*} [CommRing R] (t : R) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 7) ∧ Good ψ (gen t 7) (pack t 8 233) := by
  have hx (y : R) : gen y 7 = y^7 + y^6 - 6*y^5 - 5*y^4 + 10*y^3 + 6*y^2 - 4*y - 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 8 233 = t^7 + t^6 + t^5 + t^3 + 1 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 233 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (t^7 - 6*t^5 + 10*t^3 - 4*t) ?_,⟨-t^7 - 5*t^6 - 4*t^5 + 7*t^4 + 4*t^3 - 5*t^2 - 2*t,?_⟩⟩
  · rw [hx]
    linear_combination (t^6 - 5*t^4 + 6*t^2 - 1)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^13 - 4*t^12 + 6*t^11 + 16*t^10 + 4*t^9 - 12*t^8 - 6*t^7 + 2*t^6 - 10*t^5 + 4*t^4 + 2*t^3 - 12*t^2)*ht

local instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩
local notation "R" => 𝓞 (K 17)
local notation "T" => t 17 (by decide)
local notation "Ψ" => φ 17 (by decide)

theorem rows_17 :
    Rows T (evalReal 17 8 (by decide) (by decide)) Ψ S17 C17 := by
  have ht := relation17 T rfl
  have hψ := phi_t 17 (by decide)
  unfold S17 C17
  obtain ⟨h0,g0⟩ := row17_0 T ht Ψ hψ
  refine Rows.cons h0 (sign_gen _ _ (by decide +kernel)) g0 ?_
  obtain ⟨h1,g1⟩ := row17_1 T ht Ψ hψ
  refine Rows.cons h1 (sign_gen _ _ (by decide +kernel)) g1 ?_
  obtain ⟨h2,g2⟩ := row17_2 T ht Ψ hψ
  refine Rows.cons h2 (sign_gen _ _ (by decide +kernel)) g2 ?_
  obtain ⟨h3,g3⟩ := row17_3 T ht Ψ hψ
  refine Rows.cons h3 (sign_gen _ _ (by decide +kernel)) g3 ?_
  obtain ⟨h4,g4⟩ := row17_4 T ht Ψ hψ
  refine Rows.cons h4 (sign_gen _ _ (by decide +kernel)) g4 ?_
  obtain ⟨h5,g5⟩ := row17_5 T ht Ψ hψ
  refine Rows.cons h5 (sign_gen _ _ (by decide +kernel)) g5 ?_
  obtain ⟨h6,g6⟩ := row17_6 T ht Ψ hψ
  refine Rows.cons h6 (sign_gen _ _ (by decide +kernel)) g6 ?_
  obtain ⟨h7,g7⟩ := row17_7 T ht Ψ hψ
  refine Rows.cons h7 (sign_gen _ _ (by decide +kernel)) g7 ?_
  exact Rows.nil

theorem positive_17 {u : Rˣ} (hu : ∀ σ : R →+* ℝ, 0 < σ (u:R)) : IsSquare u :=
  rows_17.positive (degree 17 (by decide)) (adjoin 17 (by decide)) (phi_t 17 (by decide))
    S17_full (fun _ ↦ hu _)

theorem mod_four_17 {u : Rˣ} (hu : (4:R) ∣ (u:R)^2-Ψ (u:R)) : IsSquare u :=
  rows_17.mod_four (degree 17 (by decide)) (adjoin 17 (by decide)) (phi_t 17 (by decide))
    S17_full C17_full (by simpa only [Good,mul_zero,zero_mul,sub_zero] using hu)

theorem mod_four_square_17 {u : Rˣ} (hu : ∃ r : R, (4:R) ∣ (u:R)-r^2) : IsSquare u :=
  rows_17.mod_four (degree 17 (by decide)) (adjoin 17 (by decide)) (phi_t 17 (by decide))
    S17_full C17_full (Good.of_mod_four (adjoin 17 (by decide)) (phi_t 17 (by decide)) hu)

end CyclotomicForms.Squares.Units
