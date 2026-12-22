import Mathlib.NumberTheory.NumberField.CMField

/-!
# The signs of units in a totally real field of degree eleven

Dirichlet's theorem gives at most 2^11 representatives modulo squares.
If the signs attain all 2^11 values, their positive kernel consists of squares.
-/

noncomputable section
namespace CyclotomicForms.Section3.RealUnits23
open NumberField NumberField.Units NumberField.InfinitePlace

variable {F : Type*} [Field F] [NumberField F]

private abbrev Codes (K : Type*) [Field K] [NumberField K] :=
  torsion K × (Fin (rank K) → Fin 2)

private def representative (e : Codes F) : (𝓞 F)ˣ :=
  e.1.val * ∏ i, fundSystem F i ^ (e.2 i).val

private theorem representatives (u : (𝓞 F)ˣ) :
    ∃ (e : Codes F) (v : (𝓞 F)ˣ), u = representative e * v^2 := by
  obtain ⟨⟨ζ,f⟩,hf⟩ := (exist_unique_eq_mul_prod F u).exists
  let r : Fin (rank F) → Fin 2 := fun i => ⟨(f i % 2).toNat, by omega⟩
  refine ⟨(ζ,r), ∏ i, fundSystem F i ^ (f i / 2), ?_⟩
  rw [hf, representative, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change fundSystem F i ^ (f i) =
    fundSystem F i ^ (r i).val * (fundSystem F i ^ (f i / 2)) ^ 2
  rw [← zpow_natCast, ← zpow_natCast (fundSystem F i ^ (f i / 2)), ← zpow_mul, ← zpow_add]
  congr 1
  unfold r
  dsimp
  omega

private theorem card_codes [IsTotallyReal F] (hd : Module.finrank ℚ F = 11) :
    Nat.card (Codes F) = Nat.card (Fin 11 → Bool) := by
  have ht : Nat.card (torsion F) = 2 :=
    torsionOrder_eq_two_of_odd_finrank (K := F) (by rw [hd]; decide)
  have hr : rank F = 10 := by
    rw [rank, card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.nrComplexPlaces_eq_zero,
      add_zero, ← IsTotallyReal.finrank, hd]
  rw [Codes, Nat.card_prod, ht, Nat.card_fun, Nat.card_fun, hr]
  norm_num [Nat.card_eq_fintype_card]

variable (σ : Fin 11 → (𝓞 F)ˣ →* ℝ)

omit [NumberField F] in
private theorem ev_ne (i : Fin 11) (u : (𝓞 F)ˣ) : σ i u ≠ 0 :=
  ((Group.isUnit u).map (σ i)).ne_zero

private def signs (v : (𝓞 F)ˣ) : Fin 11 → Bool := fun i => decide (σ i v < 0)

private theorem mul_neg_iff_of_pos_right {a b : ℝ} (hb : 0 < b) :
    a * b < 0 ↔ a < 0 := by rw [← not_le, mul_nonneg_iff_of_pos_right hb, not_le]

private theorem mul_neg_iff_of_pos_left {a b : ℝ} (ha : 0 < a) :
    a * b < 0 ↔ b < 0 := by rw [mul_comm, mul_neg_iff_of_pos_right ha]

omit [NumberField F] in
private theorem signs_mul_sq (u v : (𝓞 F)ˣ) : signs σ (u * v^2) = signs σ u := by
  funext i
  simp only [signs, map_mul, map_pow, mul_neg_iff_of_pos_right (sq_pos_of_ne_zero (ev_ne σ i v))]

omit [NumberField F] in
private theorem sign_patterns
    (hs : ∀ i, ∃ u, ∀ j, σ j u < 0 ↔ j = i) (S : Finset (Fin 11)) :
    ∃ u, ∀ j, σ j u < 0 ↔ j ∈ S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨u,hu⟩ := hs i
    obtain ⟨v,hv⟩ := ih
    refine ⟨u*v, fun j => ?_⟩
    rw [map_mul, Finset.mem_insert]
    by_cases h : j = i
    · subst j
      have hv' : 0 < σ i v := lt_of_le_of_ne (not_lt.mp (mt (hv i).mp hi)) (ev_ne σ i v).symm
      rw [mul_neg_iff_of_pos_right hv', hu]
      simp
    · have hu' : 0 < σ j u := lt_of_le_of_ne (not_lt.mp (mt (hu j).mp h)) (ev_ne σ j u).symm
      rw [mul_neg_iff_of_pos_left hu', hv]
      simp [h]

theorem square_of_signs [IsTotallyReal F] (hd : Module.finrank ℚ F = 11)
    (hs : ∀ i, ∃ u, ∀ j, σ j u < 0 ↔ j = i) {u : (𝓞 F)ˣ}
    (hu : ∀ i, 0 < σ i u) : IsSquare u := by
  let f : Codes F → Fin 11 → Bool := fun e => signs σ (representative e)
  have hsur : Function.Surjective f := by
    intro b
    obtain ⟨v,hv⟩ := sign_patterns σ hs (Finset.univ.filter fun i => b i)
    obtain ⟨e,w,he⟩ := representatives v
    refine ⟨e, ?_⟩
    change signs σ (representative e) = b
    rw [← signs_mul_sq σ _ w, ← he]
    funext i
    simp [signs, hv]
  have hinj := ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hsur, card_codes hd⟩).1
  obtain ⟨e,v,he⟩ := representatives u
  obtain ⟨a,w,ha⟩ := representatives (1 : (𝓞 F)ˣ)
  have h : e = a := by
    apply hinj
    change signs σ (representative e) = signs σ (representative a)
    rw [← signs_mul_sq σ _ v, ← he, ← signs_mul_sq σ (representative a) w, ← ha]
    funext i
    simp [signs, (hu i).not_gt]
  subst e
  refine (isSquare_iff_exists_sq _).mpr ⟨v/w, ?_⟩
  rw [he, div_pow, eq_div_iff_mul_eq']
  calc
    _ = (representative a * w^2) * v^2 := by rw [mul_right_comm]
    _ = v^2 := by rw [← ha, one_mul]

end CyclotomicForms.Section3.RealUnits23

