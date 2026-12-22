import CyclotomicForms.Squares.UnitsSigns
import CyclotomicForms.Squares.GlobalWitness

/-! Circular units and both square tests for the real field of conductor 19. -/
noncomputable section
namespace CyclotomicForms.Squares.Units
open NumberField UnifiedMatrices SquareField SquareDescent

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem row19_0 {R : Type*} [CommRing R] (t : R) (ht : t^9 + t^8 - 8*t^7 - 7*t^6 + 21*t^5 + 15*t^4 - 20*t^3 - 10*t^2 + 5*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 0) ∧ Good ψ (gen t 0) (pack t 9 1) := by
  have hx (y : R) : gen y 0 = -1 := by norm_num [gen,dir]
  have hpack : pack t 9 1 = 1 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 1 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
  refine ⟨IsUnit.of_mul_eq_one (-1) ?_,⟨0,?_⟩⟩
  · rw [hx]
    linear_combination (0)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (0)*ht

theorem row19_1 {R : Type*} [CommRing R] (t : R) (ht : t^9 + t^8 - 8*t^7 - 7*t^6 + 21*t^5 + 15*t^4 - 20*t^3 - 10*t^2 + 5*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 1) ∧ Good ψ (gen t 1) (pack t 9 302) := by
  have hx (y : R) : gen y 1 = y + 1 := by norm_num [gen,dir]
  have hpack : pack t 9 302 = t^8 + t^5 + t^3 + t^2 + t := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 302 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (-t^8 + 8*t^6 - t^5 - 20*t^4 + 5*t^3 + 15*t^2 - 5*t) ?_,⟨-4*t^8 - 8*t^7 + 6*t^6 + 17*t^5 - 4*t^4 - 17*t^3 - 4*t^2 + 3*t + 1,?_⟩⟩
  · rw [hx]
    linear_combination (-1)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t - 2)*ht

theorem row19_2 {R : Type*} [CommRing R] (t : R) (ht : t^9 + t^8 - 8*t^7 - 7*t^6 + 21*t^5 + 15*t^4 - 20*t^3 - 10*t^2 + 5*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 2) ∧ Good ψ (gen t 2) (pack t 9 332) := by
  have hx (y : R) : gen y 2 = y^2 + y - 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 9 332 = t^8 + t^6 + t^3 + t^2 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 332 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (t^7 - 7*t^5 + 14*t^3 + t^2 - 7*t - 2) ?_,⟨-17*t^8 - 38*t^7 + 41*t^6 + 121*t^5 - 11*t^4 - 111*t^3 - 22*t^2 + 23*t + 4,?_⟩⟩
  · rw [hx]
    linear_combination (1)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^3 - 2*t^2 - 14*t - 16)*ht

theorem row19_3 {R : Type*} [CommRing R] (t : R) (ht : t^9 + t^8 - 8*t^7 - 7*t^6 + 21*t^5 + 15*t^4 - 20*t^3 - 10*t^2 + 5*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 3) ∧ Good ψ (gen t 3) (pack t 9 411) := by
  have hx (y : R) : gen y 3 = y^3 + y^2 - 2*y - 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 9 411 = t^8 + t^7 + t^4 + t^3 + t + 1 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 411 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (-t^8 + 7*t^6 - 15*t^4 + 11*t^2 - t - 2) ?_,⟨-41*t^8 - 115*t^7 + 98*t^6 + 445*t^5 + 46*t^4 - 460*t^3 - 137*t^2 + 104*t + 19,?_⟩⟩
  · rw [hx]
    linear_combination (-t^2 + 1)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^5 - 4*t^4 - 10*t^3 - 18*t^2 - 42*t - 76)*ht

theorem row19_4 {R : Type*} [CommRing R] (t : R) (ht : t^9 + t^8 - 8*t^7 - 7*t^6 + 21*t^5 + 15*t^4 - 20*t^3 - 10*t^2 + 5*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 4) ∧ Good ψ (gen t 4) (pack t 9 336) := by
  have hx (y : R) : gen y 4 = y^4 + y^3 - 3*y^2 - 2*y + 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 9 336 = t^8 + t^6 + t^4 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 336 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (-t^5 + 5*t^3 - 5*t) ?_,⟨-48*t^8 - 132*t^7 + 130*t^6 + 540*t^5 + 32*t^4 - 577*t^3 - 161*t^2 + 133*t + 24,?_⟩⟩
  · rw [hx]
    linear_combination (-1)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^7 - 2*t^6 - 6*t^5 - 8*t^4 - 18*t^3 - 28*t^2 - 56*t - 96)*ht

theorem row19_5 {R : Type*} [CommRing R] (t : R) (ht : t^9 + t^8 - 8*t^7 - 7*t^6 + 21*t^5 + 15*t^4 - 20*t^3 - 10*t^2 + 5*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 5) ∧ Good ψ (gen t 5) (pack t 9 481) := by
  have hx (y : R) : gen y 5 = y^5 + y^4 - 4*y^3 - 3*y^2 + 3*y + 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 9 481 = t^8 + t^7 + t^6 + t^5 + 1 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 481 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (t^8 - 8*t^6 + t^5 + 20*t^4 - 4*t^3 - 16*t^2 + 2*t + 3) ?_,⟨-58*t^8 - 173*t^7 + 137*t^6 + 700*t^5 + 97*t^4 - 749*t^3 - 233*t^2 + 175*t + 32,?_⟩⟩
  · rw [hx]
    linear_combination (t^4 - 4*t^2 + t + 2)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^9 - 4*t^8 - 4*t^7 - 6*t^6 - 6*t^5 - 10*t^4 - 18*t^3 - 36*t^2 - 66*t - 128)*ht

theorem row19_6 {R : Type*} [CommRing R] (t : R) (ht : t^9 + t^8 - 8*t^7 - 7*t^6 + 21*t^5 + 15*t^4 - 20*t^3 - 10*t^2 + 5*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 6) ∧ Good ψ (gen t 6) (pack t 9 115) := by
  have hx (y : R) : gen y 6 = y^6 + y^5 - 5*y^4 - 4*y^3 + 6*y^2 + 3*y - 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 9 115 = t^6 + t^5 + t^4 + t + 1 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 115 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (t^6 - 6*t^4 + 9*t^2 - 1) ?_,⟨-6*t^8 - 22*t^7 + 4*t^6 + 76*t^5 + 27*t^4 - 76*t^3 - 29*t^2 + 18*t + 3,?_⟩⟩
  · rw [hx]
    linear_combination (t^3 - 3*t)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^9 - 4*t^8 + 4*t^6 + 6*t^5 - 4*t^3 + 2*t^2 + 2*t - 14)*ht

theorem row19_7 {R : Type*} [CommRing R] (t : R) (ht : t^9 + t^8 - 8*t^7 - 7*t^6 + 21*t^5 + 15*t^4 - 20*t^3 - 10*t^2 + 5*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 7) ∧ Good ψ (gen t 7) (pack t 9 221) := by
  have hx (y : R) : gen y 7 = y^7 + y^6 - 6*y^5 - 5*y^4 + 10*y^3 + 6*y^2 - 4*y - 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 9 221 = t^7 + t^6 + t^4 + t^3 + t^2 + 1 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 221 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (-t^8 + 8*t^6 - 21*t^4 + 20*t^2 - 5) ?_,⟨-4*t^8 - 12*t^7 + 2*t^6 + 27*t^5 + 4*t^4 - 25*t^3 - 8*t^2 + 5*t + 1,?_⟩⟩
  · rw [hx]
    linear_combination (-t^6 + 6*t^4 - 10*t^2 + 4)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^12 - 4*t^11 + 6*t^10 + 12*t^9 - 4*t^8 - 4*t^7 + 10*t^6 + 6*t^5 - 2*t^4 - 2*t^2 - 8*t - 4)*ht

theorem row19_8 {R : Type*} [CommRing R] (t : R) (ht : t^9 + t^8 - 8*t^7 - 7*t^6 + 21*t^5 + 15*t^4 - 20*t^3 - 10*t^2 + 5*t + 1 = 0)
    (ψ : R →+* R) (hψ : ψ t=t^2-2) :
    IsUnit (gen t 8) ∧ Good ψ (gen t 8) (pack t 9 440) := by
  have hx (y : R) : gen y 8 = y^8 + y^7 - 7*y^6 - 6*y^5 + 15*y^4 + 10*y^3 - 10*y^2 - 4*y + 1 := by norm_num [gen,dir]; ring
  have hpack : pack t 9 440 = t^8 + t^7 + t^5 + t^4 + t^3 := by
    unfold pack
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.testBit 440 i then t^i else 0)]
    norm_num [Finset.sum_range_succ,Nat.testBit]
    ring
  refine ⟨IsUnit.of_mul_eq_one (t^8 - 7*t^6 + 15*t^4 - 10*t^2 + 1) ?_,⟨-t^8 - 5*t^7 - 4*t^6 + 9*t^5 + 6*t^4 - 11*t^3 - 5*t^2 + 3*t + 1,?_⟩⟩
  · rw [hx]
    linear_combination (t^7 - 6*t^5 + 10*t^3 - 4*t)*ht
  · rw [map_gen,hψ,hx,hx,hpack]
    linear_combination (-2*t^15 - 4*t^14 + 10*t^13 + 20*t^12 - 14*t^11 - 24*t^10 + 16*t^9 + 12*t^8 - 20*t^7 - 22*t^6 - 2*t^5 + 2*t^3 + 12*t^2 - 4)*ht

local instance prime19 : Fact (Nat.Prime 19) := ⟨by decide⟩
local notation "R" => 𝓞 (K 19)
local notation "T" => t 19 (by decide)
local notation "Ψ" => φ 19 (by decide)

theorem rows_19 :
    Rows T (evalReal 19 9 (by decide) (by decide)) Ψ S19 C19 := by
  have ht := relation19 T rfl
  have hψ := phi_t 19 (by decide)
  unfold S19 C19
  obtain ⟨h0,g0⟩ := row19_0 T ht Ψ hψ
  refine Rows.cons h0 (sign_gen _ _ (by decide +kernel)) g0 ?_
  obtain ⟨h1,g1⟩ := row19_1 T ht Ψ hψ
  refine Rows.cons h1 (sign_gen _ _ (by decide +kernel)) g1 ?_
  obtain ⟨h2,g2⟩ := row19_2 T ht Ψ hψ
  refine Rows.cons h2 (sign_gen _ _ (by decide +kernel)) g2 ?_
  obtain ⟨h3,g3⟩ := row19_3 T ht Ψ hψ
  refine Rows.cons h3 (sign_gen _ _ (by decide +kernel)) g3 ?_
  obtain ⟨h4,g4⟩ := row19_4 T ht Ψ hψ
  refine Rows.cons h4 (sign_gen _ _ (by decide +kernel)) g4 ?_
  obtain ⟨h5,g5⟩ := row19_5 T ht Ψ hψ
  refine Rows.cons h5 (sign_gen _ _ (by decide +kernel)) g5 ?_
  obtain ⟨h6,g6⟩ := row19_6 T ht Ψ hψ
  refine Rows.cons h6 (sign_gen _ _ (by decide +kernel)) g6 ?_
  obtain ⟨h7,g7⟩ := row19_7 T ht Ψ hψ
  refine Rows.cons h7 (sign_gen _ _ (by decide +kernel)) g7 ?_
  obtain ⟨h8,g8⟩ := row19_8 T ht Ψ hψ
  refine Rows.cons h8 (sign_gen _ _ (by decide +kernel)) g8 ?_
  exact Rows.nil

theorem positive_19 {u : Rˣ} (hu : ∀ σ : R →+* ℝ, 0 < σ (u:R)) : IsSquare u :=
  rows_19.positive (degree 19 (by decide)) (adjoin 19 (by decide)) (phi_t 19 (by decide))
    S19_full (fun _ ↦ hu _)

theorem mod_four_19 {u : Rˣ} (hu : (4:R) ∣ (u:R)^2-Ψ (u:R)) : IsSquare u :=
  rows_19.mod_four (degree 19 (by decide)) (adjoin 19 (by decide)) (phi_t 19 (by decide))
    S19_full C19_full (by simpa only [Good,mul_zero,zero_mul,sub_zero] using hu)

theorem mod_four_square_19 {u : Rˣ} (hu : ∃ r : R, (4:R) ∣ (u:R)-r^2) : IsSquare u :=
  rows_19.mod_four (degree 19 (by decide)) (adjoin 19 (by decide)) (phi_t 19 (by decide))
    S19_full C19_full (Good.of_mod_four (adjoin 19 (by decide)) (phi_t 19 (by decide)) hu)

end CyclotomicForms.Squares.Units
