import CyclotomicForms.Squares.UnitsMixedBase

/-! Unit representatives for both mixed sign patterns at seventeen. -/
noncomputable section
namespace CyclotomicForms.Squares.Units
open NumberField SquareField SquareDescent

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

local notation "R" => 𝓞 (K 17)
local notation "T" => t 17 (by decide)
local instance p17marks : Fact (Nat.Prime 17) := ⟨by decide⟩

private theorem g0 : Marked (gen T 0) 255 :=
  ⟨(row17_0 T SquareField.relation17 (φ 17 (by decide)) (phi_t 17 (by decide))).1,
    sign_gen (by decide : 2 < 17) (by decide : 8 < 17) (by decide +kernel)⟩

private theorem g1 : Marked (gen T 1) 7 :=
  ⟨(row17_1 T SquareField.relation17 (φ 17 (by decide)) (phi_t 17 (by decide))).1,
    sign_gen (by decide : 2 < 17) (by decide : 8 < 17) (by decide +kernel)⟩

private theorem g2 : Marked (gen T 2) 28 :=
  ⟨(row17_2 T SquareField.relation17 (φ 17 (by decide)) (phi_t 17 (by decide))).1,
    sign_gen (by decide : 2 < 17) (by decide : 8 < 17) (by decide +kernel)⟩

private theorem g3 : Marked (gen T 3) 49 :=
  ⟨(row17_3 T SquareField.relation17 (φ 17 (by decide)) (phi_t 17 (by decide))).1,
    sign_gen (by decide : 2 < 17) (by decide : 8 < 17) (by decide +kernel)⟩

private theorem g4 : Marked (gen T 4) 102 :=
  ⟨(row17_4 T SquareField.relation17 (φ 17 (by decide)) (phi_t 17 (by decide))).1,
    sign_gen (by decide : 2 < 17) (by decide : 8 < 17) (by decide +kernel)⟩

private theorem g5 : Marked (gen T 5) 109 :=
  ⟨(row17_5 T SquareField.relation17 (φ 17 (by decide)) (phi_t 17 (by decide))).1,
    sign_gen (by decide : 2 < 17) (by decide : 8 < 17) (by decide +kernel)⟩

private theorem g6 : Marked (gen T 6) 90 :=
  ⟨(row17_6 T SquareField.relation17 (φ 17 (by decide)) (phi_t 17 (by decide))).1,
    sign_gen (by decide : 2 < 17) (by decide : 8 < 17) (by decide +kernel)⟩

private theorem g7 : Marked (gen T 7) 85 :=
  ⟨(row17_7 T SquareField.relation17 (φ 17 (by decide)) (phi_t 17 (by decide))).1,
    sign_gen (by decide : 2 < 17) (by decide : 8 < 17) (by decide +kernel)⟩

def ref151 {A : Type*} [CommRing A] (t : A) := -t^7 - 4*t^6 - 2*t^5 + 9*t^4 + 10*t^3 - 2*t^2 - 4*t

private theorem ref151_eq {A : Type*} [CommRing A] (t : A) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0) :
    ref151 t = gen t 0 * gen t 1 * gen t 2 * gen t 4 * gen t 7 := by
  unfold ref151
  norm_num [gen,dir]
  linear_combination (t^6 + 3*t^5 - 6*t^3 - 3*t^2 + 2*t + 1) * ht

theorem mark151 : Marked (ref151 T) 215 := by
  rw [ref151_eq T SquareField.relation17]
  exact ((((g0.mul g1).mul g2).mul g4).mul g7)

def ref149 {A : Type*} [CommRing A] (t : A) := -t^6 - 3*t^5 + t^4 + 8*t^3 + 2*t^2 - 4*t

private theorem ref149_eq {A : Type*} [CommRing A] (t : A) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0) :
    ref149 t = gen t 0 * gen t 2 * gen t 4 * gen t 7 := by
  unfold ref149
  norm_num [gen,dir]
  linear_combination (t^5 + 2*t^4 - 2*t^3 - 4*t^2 + t + 1) * ht

theorem mark149 : Marked (ref149 T) 208 := by
  rw [ref149_eq T SquareField.relation17]
  exact (((g0.mul g2).mul g4).mul g7)

def ref53 {A : Type*} [CommRing A] (t : A) := -2*t^7 - 5*t^6 + 5*t^5 + 16*t^4 - 2*t^3 - 12*t^2 + 1

private theorem ref53_eq {A : Type*} [CommRing A] (t : A) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0) :
    ref53 t = gen t 0 * gen t 2 * gen t 4 * gen t 5 := by
  unfold ref53
  norm_num [gen,dir]
  linear_combination (t^3 + 2*t^2) * ht

theorem mark53 : Marked (ref53 T) 232 := by
  rw [ref53_eq T SquareField.relation17]
  exact (((g0.mul g2).mul g4).mul g5)

def ref247 {A : Type*} [CommRing A] (t : A) := -35*t^7 - 101*t^6 + 55*t^5 + 315*t^4 + 69*t^3 - 221*t^2 - 65*t + 19

private theorem ref247_eq {A : Type*} [CommRing A] (t : A) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0) :
    ref247 t = gen t 0 * gen t 1 * gen t 2 * gen t 4 * gen t 5 * gen t 6 * gen t 7 := by
  unfold ref247
  norm_num [gen,dir]
  linear_combination (t^17 + 5*t^16 - 2*t^15 - 46*t^14 - 41*t^13 + 154*t^12 + 233*t^11 - 217*t^10 - 500*t^9 + 89*t^8 + 508*t^7 + 58*t^6 - 250*t^5 - 49*t^4 + 62*t^3 + 16*t^2 + 5*t + 18) * ht

theorem mark247 : Marked (ref247 T) 224 := by
  rw [ref247_eq T SquareField.relation17]
  exact ((((((g0.mul g1).mul g2).mul g4).mul g5).mul g6).mul g7)

private theorem neg_factor {x c : ℝ} (hp : 0 < c) : x*c < 0 ↔ x < 0 := by
  rw [← not_le,mul_nonneg_iff_of_pos_right hp,not_le]

private theorem sign_t : Signs sample17 T 15 := by
  have heq : gen T 6=T*gen T 7 := by
    norm_num [gen,dir]
    linear_combination -SquareField.relation17
  have hmul : Marked (gen T 6*gen T 7) 15 := g6.mul g7
  intro i
  rw [← hmul.2 i,heq,mul_assoc,← sq,map_mul,map_pow]
  have hp := sq_pos_of_ne_zero (g7.1.map (sample17 i)).ne_zero
  rw [neg_factor hp]

theorem sign_diff :
    Signs sample17 ((4*(alpha17 T)^2-1)-(4*(beta17 T)^2-1)) 240 := by
  have h := coeff17 T SquareField.relation17
  have he : (4*(alpha17 T)^2-1)-(4*(beta17 T)^2-1)=
      (-T)*(4*(beta17 T)^2*(2-T)) := by
    linear_combination 4*((beta17 T)^2*h.left-(alpha17 T)^2*h.right) +
      4*(beta17 T)^2*T*(T-2)*h.left
  have ht : IsUnit T := by
    have heq : gen T 6=T*gen T 7 := by
      norm_num [gen,dir]
      linear_combination -SquareField.relation17
    exact isUnit_of_mul_isUnit_left (heq ▸ g6.1)
  have hneg : Signs sample17 (-T) 240 := by
    rw [← neg_one_mul]
    have h0 : Marked (-1:R) 255 := by simpa [gen] using g0
    exact h0.2.mul sign_t h0.1 ht
  intro i
  rw [he,map_mul,map_mul,map_mul,map_ofNat,map_pow,map_sub,map_ofNat]
  have hβ := (IsUnit.of_mul_eq_one _ h.right).map (sample17 i)
  rw [map_pow] at hβ
  have hp : 0 < (4:ℝ)*(sample17 i (beta17 T))^2*(2-sample17 i T) :=
    mul_pos (mul_pos (by norm_num) (lt_of_le_of_ne (sq_nonneg _) hβ.ne_zero.symm))
      (sub_pos.mpr (h.pos _))
  rw [neg_factor hp]
  exact hneg i

end CyclotomicForms.Squares.Units
