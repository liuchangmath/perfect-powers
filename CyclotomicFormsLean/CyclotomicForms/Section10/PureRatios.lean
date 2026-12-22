import CyclotomicForms.Section10.PureDefs

/-! The signed square-root ratios and their inverses use at most sixteen
elements. The proof includes both signs, for every embedding separately. -/
namespace CyclotomicForms.Section10.PureRatios
open OAI.NumberTheory.Beal.Cyclic Section9 Section2 Real
open scoped Classical
noncomputable section

variable {X y z : ℤ} {w t : Qbar} {u v : Fin 4 → Qbar}

def U (X y : ℤ) (t : Qbar) := -(t * (1+t) * ((X:Qbar)+y*t^2))
def V (X y : ℤ) (t : Qbar) := -t * ((X:Qbar)+y*t^3)

private theorem nz (hs : IsSolution 5 X y z 0 5) (ht : t^5 = 1) :
    (X : Qbar) + y * t ≠ 0 := by
  have h : X^5 + y^5 ≠ 0 := by
    rw [← add_mul_F hs.hodd, hs.heq]
    exact mul_ne_zero hs.add_ne_zero (mul_ne_zero
      (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hs.z_ne_zero))
  have hu : (X : Qbar)^5 + (y : Qbar)^5 ≠ 0 := by exact_mod_cast h
  intro he
  apply hu
  rw [eq_neg_of_add_eq_zero_left he, (by decide : Odd 5).neg_pow, mul_pow, ht, mul_one,
    neg_add_cancel]

private theorem good {a b : Qbar} (hs : IsSolution 5 X y z 0 5) (ht : IsPrimitiveRoot t 5)
    (ha : a^2 = V X y t) (hb : b^2 = U X y t) :
    a / b ≠ 0 ∧ a / b ≠ 1 ∧ a / b ≠ -1 := by
  have ht0 := ht.ne_zero (by decide)
  have ht1 : 1 + t ≠ 0 := by
    intro h
    have he : t = -1 := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    have h5 := ht.pow_eq_one
    rw [he] at h5
    norm_num at h5
  have hb0 : b ≠ 0 := by
    have h : b^2 ≠ 0 := hb.trans_ne (neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero ht0 ht1) (nz hs (orb_two ht).pow_eq_one)))
    exact fun he => h (by simp [he])
  have ha0 : a ≠ 0 := by
    have h : a^2 ≠ 0 := ha.trans_ne
      (mul_ne_zero (neg_ne_zero.mpr ht0) (nz hs (orb_three ht).pow_eq_one))
    exact fun he => h (by simp [he])
  have hdiff : a^2 ≠ b^2 := by
    apply sub_ne_zero.mp
    rw [ha,hb,show V X y t - U X y t = t^2 * ((X:Qbar)+y*t) by unfold U V; ring]
    exact mul_ne_zero (pow_ne_zero _ ht0) (nz hs ht.pow_eq_one)
  refine ⟨div_ne_zero ha0 hb0,fun h => hdiff ?_, fun h => hdiff ?_⟩
  · rw [(div_eq_one_iff_eq hb0).mp h]
  · rw [(div_eq_iff hb0).mp h, neg_one_mul, neg_sq]

def quotients (u v : Fin 4 → Qbar) (i : Fin 4 × Bool) := signedV v i / plainU u i

def table (r : Fin 4 × Bool → Qbar) : Finset Qbar :=
  Finset.univ.image r ∪ Finset.univ.image (fun i => (r i)⁻¹)

theorem card (r : Fin 4 × Bool → Qbar) : (table r).card ≤ 16 := by
  apply (Finset.card_union_le _ _).trans
  exact (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by simp)

theorem mem (r : Fin 4 × Bool → Qbar) (i : Fin 4 × Bool) : r i ∈ table r :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ _))

private theorem cases_mem {r : Fin 4 × Bool → Qbar} {a : Qbar} (h : a ∈ table r) :
    (∃ i, r i = a) ∨ (∃ i, (r i)⁻¹ = a) := by simpa [table] using h

private theorem inv_mem {r : Fin 4 × Bool → Qbar} {a : Qbar} (ha : a ∈ table r) :
    a⁻¹ ∈ table r := by
  rcases cases_mem ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => (r j)⁻¹)
      (Finset.mem_univ i))
  · rw [inv_inv]
    exact mem r i

variable (hw : IsPrimitiveRoot w 5)
    (hu : ∀ i, (u i)^2 = U X y (orb w i)) (hv : ∀ i, (v i)^2 = V X y (orb w i))

include hw hu hv in
theorem table_good (hs : IsSolution 5 X y z 0 5) :
    ∀ a ∈ table (quotients u v), a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 := by
  have h (i : Fin 4 × Bool) : quotients u v i ≠ 0 ∧ quotients u v i ≠ 1 ∧
      quotients u v i ≠ -1 := by
    unfold quotients
    exact good hs (orb_prim hw i.1) (by unfold signedV; split <;> simp [hv]) (hu _)
  intro a ha
  rcases cases_mem ha with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact h i
  refine ⟨inv_ne_zero (h i).1, fun he => (h i).2.1 ?_, fun he => (h i).2.2 ?_⟩
  · simpa using congrArg Inv.inv he
  · simpa using congrArg Inv.inv he

include hw hu hv in
theorem stable (w₀ : Qbar) : inverseStable w₀ (table (quotients u v)) := by
  intro a ha σ
  have hmem (i : Fin 4 × Bool) : σ (quotients u v i) ∈ table (quotients u v) := by
    obtain ⟨j,hj⟩ := orb_all hw ((orb_prim hw i.1).map_of_injective σ.injective)
    have he : (σ (quotients u v i))^2 = (v j / u j)^2 := by
      have h : (signedV v i)^2 = V X y (orb w i.1) := by
        unfold signedV
        split <;> simp [hv]
      rw [← map_pow,quotients,div_pow,h,plainU,hu,div_pow,hv,hu,hj]
      simp only [V,U,map_div₀,map_mul,map_pow,map_intCast,map_add,map_one,map_neg]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with eq|eq
    · rw [eq]
      exact mem (quotients u v) (j,true)
    · rw [eq, ← neg_div]
      exact mem (quotients u v) (j,false)
  have h : σ a ∈ table (quotients u v) := by
    rcases cases_mem ha with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact hmem i
    · rw [map_inv₀]
      exact inv_mem (hmem i)
  exact ⟨fun _ => h, fun _ => inv_mem h⟩

end
end CyclotomicForms.Section10.PureRatios
