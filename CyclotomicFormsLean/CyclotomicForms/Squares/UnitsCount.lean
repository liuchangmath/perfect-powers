import CyclotomicForms.Squares.UnifiedMatrices
import Mathlib.NumberTheory.NumberField.CMField

/-! Dirichlet's bound for units modulo squares and a criterion using signs. -/
noncomputable section
namespace CyclotomicForms.Squares.Units
open NumberField NumberField.Units NumberField.InfinitePlace UnifiedMatrices

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

private abbrev Codes (K : Type*) [Field K] [NumberField K] :=
  Fin 2 × (Fin (rank K) → Fin 2)

private theorem code_card [IsTotallyReal K] (hd : Module.finrank ℚ K = d) :
    Nat.card (Fin (2^d)) = Nat.card (Codes K) := by
  have hd' : 0 < d := hd ▸ Module.finrank_pos
  have hr : rank K = d-1 := by
    rw [rank,card_eq_nrRealPlaces_add_nrComplexPlaces,IsTotallyReal.nrComplexPlaces_eq_zero,
      add_zero,← IsTotallyReal.finrank,hd]
  rw [Codes,Nat.card_prod,Nat.card_fun,hr]
  simp only [Nat.card_fin]
  rw [← pow_succ',Nat.sub_add_cancel hd']

private theorem code_cover (K : Type*) [Field K] [NumberField K] :
    ∃ rep : Codes K → (𝓞 K)ˣ, ∀ u : (𝓞 K)ˣ, ∃ e v, u=rep e*v^2 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := torsion K)
  refine ⟨fun c ↦ g.val^c.1.val * ∏ i, fundSystem K i ^ (c.2 i).val, ?_⟩
  intro u
  obtain ⟨⟨ζ,f⟩,hf⟩ := (exist_unique_eq_mul_prod K u).exists
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (hg ζ)
  let bit (m : ℤ) : Fin 2 := ⟨(m%2).toNat,by omega⟩
  have split (v : (𝓞 K)ˣ) (m : ℤ) :
      v^m = v^(bit m).val * (v^(m/2))^2 := by
    rw [← zpow_natCast,← zpow_natCast (v^(m/2)),← zpow_mul,← zpow_add]
    congr 1
    dsimp [bit]
    omega
  refine ⟨(bit n,fun i ↦ bit (f i)),g.val^(n/2)*∏ i, fundSystem K i ^ (f i/2),?_⟩
  rw [hf,← hn,Subgroup.coe_zpow,split g.val n,mul_pow,mul_mul_mul_comm]
  congr 1
  rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ ↦ split _ _)

/-- Two to the degree distinct unit classes account for every class. -/
theorem unit_cover [IsTotallyReal K] (hd : Module.finrank ℚ K = d)
    (u : Fin (2^d) → (𝓞 K)ˣ)
    (hi : ∀ i j, (∃ v : (𝓞 K)ˣ, u i=u j*v^2) → i=j) (x : (𝓞 K)ˣ) :
    ∃ i v, x=u i*v^2 := by
  obtain ⟨rep,hr⟩ := code_cover K
  choose idx v hv using fun i ↦ hr (u i)
  have hinj : Function.Injective idx := by
    intro i j he
    refine hi _ _ ⟨v i/v j,?_⟩
    rw [hv i,hv j,he,div_pow,mul_assoc,mul_div_cancel]
  have hsur := ((Nat.bijective_iff_injective_and_card idx).mpr ⟨hinj,code_card hd⟩).2
  obtain ⟨c,w,hw⟩ := hr x
  obtain ⟨i,rfl⟩ := hsur c
  refine ⟨i,w/v i,?_⟩
  rw [hw,hv i,div_pow,mul_assoc,mul_div_cancel]

theorem row_bound {A : List ℕ} (ha : ∀ r ∈ A, r < 2^d) (m : ℕ) :
    rowSum A m < 2^d := by
  induction A generalizing m with
  | nil => simp [rowSum]
  | cons r rs ih =>
    rw [rowSum]
    apply Nat.xor_lt_two_pow
    · split
      · exact ha _ (by simp)
      · exact pow_pos (by decide) _
    · exact ih (fun x hx ↦ ha x (by simp [hx])) _

theorem bits_eq {m n : ℕ} (hm : m < 2^d) (hn : n < 2^d)
    (h : ∀ i : Fin d, m.testBit i = n.testBit i) : m=n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<d
  · exact h ⟨i,hi⟩
  have hle := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow (hm.trans_le hle),Nat.testBit_lt_two_pow (hn.trans_le hle)]

variable {R : Type*} [CommRing R]
def Signs (σ : Fin d → R →+* ℝ) (x : R) (m : ℕ) : Prop :=
  ∀ i : Fin d, σ i x < 0 ↔ m.testBit i = true

theorem Signs.mul {σ : Fin d → R →+* ℝ} {x y : R} {m n : ℕ}
    (h : Signs σ x m) (g : Signs σ y n) (hx : IsUnit x) (hy : IsUnit y) :
    Signs σ (x*y) (m ^^^ n) := by
  intro i
  have h₀ := h i
  have h₁ := g i
  rw [map_mul,Nat.testBit_xor]
  rcases lt_or_gt_of_ne (hx.map (σ i)).ne_zero with h₂|h₂ <;>
    rcases lt_or_gt_of_ne (hy.map (σ i)).ne_zero with h₃|h₃
  · simp [(mul_pos_of_neg_of_neg h₂ h₃).not_gt,h₀.mp h₂,h₁.mp h₃]
  · have h₄ := Bool.eq_false_iff.mpr (mt h₁.mpr h₃.not_gt)
    simp [mul_neg_of_neg_of_pos h₂ h₃,h₀.mp h₂,h₄]
  · have h₄ := Bool.eq_false_iff.mpr (mt h₀.mpr h₂.not_gt)
    simp [mul_neg_of_pos_of_neg h₂ h₃,h₁.mp h₃,h₄]
  · have h₄ := Bool.eq_false_iff.mpr (mt h₀.mpr h₂.not_gt)
    have h₅ := Bool.eq_false_iff.mpr (mt h₁.mpr h₃.not_gt)
    simp [(mul_pos h₂ h₃).not_gt,h₄,h₅]

theorem sign_inj {σ : Fin d → R →+* ℝ} {A : List ℕ} (ha : FullRank d A)
    (u : Fin (2^d) → Rˣ) (hs : ∀ i, Signs σ (u i : R) (rowSum A i.val)) :
    ∀ i j, (∃ v : Rˣ, u i=u j*v^2) → i=j := by
  rintro i j ⟨v,hv⟩
  apply ha.injective
  apply bits_eq (row_bound ha.bounded _) (row_bound ha.bounded _)
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [← hs i k,← hs j k,hv,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow]
  have hp := sq_pos_of_ne_zero (v.isUnit.map (σ k)).ne_zero
  rw [← not_le,mul_nonneg_iff_of_pos_right hp,not_le]

end CyclotomicForms.Squares.Units
