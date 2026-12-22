import CyclotomicForms.Squares.UnitsCharacter

/-! Relating the binary sign and character tables to global square classes. -/
noncomputable section
namespace CyclotomicForms.Squares.Units
open NumberField UnifiedMatrices

variable {d : ℕ} {R : Type*} [CommRing R] {σ : Fin d → R →+* ℝ}
    {φ : R →+* R} {t : R} {S C : List ℕ}

def Rows (t : R) (σ : Fin d → R →+* ℝ) (φ : R →+* R) (S C : List ℕ) : Prop :=
  ∀ m : ℕ, ∃ u : Rˣ, Signs σ (u:R) (rowSum S m) ∧ Good φ (u:R) (pack t d (rowSum C m))

theorem Rows.nil : Rows t σ φ [] [] := by
  intro m
  refine ⟨1,?_,?_⟩
  · simp [Signs,rowSum]
  · rw [rowSum,pack_zero,Units.val_one]
    exact Good.one φ

theorem Rows.cons {x : R} {s c : ℕ} (hu : IsUnit x) (hs : Signs σ x s)
    (hc : Good φ x (pack t d c)) (tail : Rows t σ φ S C) :
    Rows t σ φ (s::S) (c::C) := by
  intro m
  obtain ⟨u,h₁,h₂⟩ := tail (m/2)
  rw [rowSum,rowSum]
  by_cases hm : m%2=1
  · rw [ite_eq_left hm,ite_eq_left hm]
    refine ⟨hu.unit*u,?_⟩
    rw [Units.val_mul,IsUnit.unit_spec]
    exact ⟨hs.mul h₁ hu u.isUnit,(hc.mul h₂).replace (pack_xor t d _ _)⟩
  · simpa only [ite_eq_right hm,Nat.zero_xor] using
      (show ∃ v : Rˣ, Signs σ (v:R) (rowSum S (m/2)) ∧
        Good φ (v:R) (pack t d (rowSum C (m/2))) from ⟨u,h₁,h₂⟩)

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    {x : 𝓞 K} {ψ : 𝓞 K →+* 𝓞 K} {τ : Fin d → 𝓞 K →+* ℝ}

theorem Rows.classify (h : Rows x τ ψ S C) (hd : Module.finrank ℚ K=d)
    (hg : Algebra.adjoin ℤ ({x} : Set (𝓞 K)) = ⊤) (ht : ψ x=x^2-2)
    (hS : FullRank d S) (u : (𝓞 K)ˣ) :
    ∃ m : ℕ, m < 2^d ∧ Signs τ (u:𝓞 K) (rowSum S m) ∧
      Good ψ (u:𝓞 K) (pack x d (rowSum C m)) ∧ (m=0 → IsSquare u) := by
  choose r hr hc using fun i : Fin (2^d) ↦ h i.val
  have hinj := sign_inj hS r hr
  obtain ⟨i,v,hv⟩ := unit_cover hd r hinj u
  refine ⟨i,i.isLt,?_,?_,?_⟩
  · intro j
    rw [hv,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow]
    have hp := sq_pos_of_ne_zero (v.isUnit.map (τ j)).ne_zero
    rw [← not_le,mul_nonneg_iff_of_pos_right hp,not_le]
    exact hr i j
  · have hh := (hc i).mul (Good.square hg ht (v : 𝓞 K))
    rw [add_zero] at hh
    rw [hv,Units.val_mul,Units.val_pow_eq_pow_val]
    exact hh
  · intro hi
    obtain ⟨j,w,hw⟩ := unit_cover hd r hinj 1
    have hz : rowSum S 0=0 := by
      clear h hS hr hc hinj hv hw
      induction S with
      | nil => rfl
      | cons a l ih => simp [rowSum,ih]
    have hj : i=j := by
      apply hS.injective
      change rowSum S i.val = rowSum S j.val
      rw [hi,hz]
      apply bits_eq (pow_pos (by decide) d) (row_bound hS.bounded _)
      intro k
      have hpos : 0 < τ k (r j:𝓞 K) := by
        have hp : 0 < τ k ((r j*w^2 : (𝓞 K)ˣ) : 𝓞 K) := by rw [← hw]; simp
        rw [Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow] at hp
        exact (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero (w.isUnit.map (τ k)).ne_zero)).mp hp
      rw [Nat.zero_testBit]
      exact (Bool.eq_false_iff.mpr (mt (hr j k).mpr hpos.not_gt)).symm
    subst j
    refine (isSquare_iff_exists_sq _).mpr ⟨v/w,?_⟩
    rw [hv,div_pow,eq_div_iff_mul_eq',mul_right_comm,← hw,one_mul]

theorem Rows.positive (h : Rows x τ ψ S C) (hd : Module.finrank ℚ K=d)
    (hg : Algebra.adjoin ℤ ({x} : Set (𝓞 K)) = ⊤) (ht : ψ x=x^2-2)
    (hS : FullRank d S) {u : (𝓞 K)ˣ} (hu : ∀ i, 0 < τ i (u:𝓞 K)) : IsSquare u := by
  obtain ⟨m,hm,hs,_,hh⟩ := h.classify hd hg ht hS u
  apply hh
  by_contra hn
  apply hS.nonzero m hm hn
  apply bits_eq (row_bound hS.bounded _) (pow_pos (by decide) d)
  intro i
  rw [Nat.zero_testBit]
  exact Bool.eq_false_iff.mpr (mt (hs i).mpr (hu i).not_gt)

theorem Rows.mod_four (h : Rows x τ ψ S C) (hd : Module.finrank ℚ K=d)
    (hg : Algebra.adjoin ℤ ({x} : Set (𝓞 K)) = ⊤) (ht : ψ x=x^2-2)
    (hS : FullRank d S) (hC : FullRank d C) {u : (𝓞 K)ˣ}
    (hu : Good ψ (u:𝓞 K) 0) : IsSquare u := by
  obtain ⟨m,hm,_,hc,hh⟩ := h.classify hd hg ht hS u
  apply hh
  by_contra hn
  apply hC.nonzero m hm hn
  apply pack_trivial hd hg (row_bound hC.bounded _)
  simpa only [sub_zero] using hc.unique hu u.isUnit

end CyclotomicForms.Squares.Units
