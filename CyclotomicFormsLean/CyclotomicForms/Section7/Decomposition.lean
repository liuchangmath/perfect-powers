import CyclotomicForms.Section7.Generators

/-!
# Unique integral coefficient and torsion component in Lemma 7.1
-/

namespace CyclotomicForms.Fourth

private lemma int_coeff_zero (k : ℤ) (hk : k • E0_P = 0) : k = 0 := by
  cases k with
  | ofNat n =>
    by_contra h
    have hn : n ≠ 0 := by intro hn; subst n; exact h rfl
    exact E0_P_nontorsion n hn (by simpa using hk)
  | negSucc n =>
    have hn : (n+1) • E0_P = 0 := by
      rw [Int.negSucc_eq, neg_smul, neg_eq_zero] at hk
      simpa only [← Nat.cast_succ, natCast_zsmul] using hk
    exact (E0_P_nontorsion (n+1) (by omega) hn).elim

/-- The Boolean records whether the distinguished 2-torsion point occurs. -/
noncomputable def decomposeMap (k : ℤ × Bool) : E0.Point :=
  k.1 • E0_P + if k.2 then E0_T else 0

lemma double_decompose (k : ℤ) (b : Bool) :
    decomposeMap (k,b) + decomposeMap (k,b) = (k+k) • E0_P := by
  have ht : (if b then E0_T else 0) + (if b then E0_T else 0) = 0 := by
    cases b <;> simp [T_double]
  simp only [decomposeMap, add_zsmul, add_add_add_comm (k • E0_P) _ (k • E0_P), ht, add_zero]

/-- Every point has a unique expression kP + bT for k in ℤ and b in {0,1}. -/
theorem E0_decomposition : Function.Bijective decomposeMap := by
  constructor
  · rintro ⟨k,b⟩ ⟨l,c⟩ he
    have hh := congrArg (fun Z ↦ Z + Z) he
    rw [double_decompose, double_decompose] at hh
    have hkl := int_coeff_zero (k+k-(l+l)) (by rw [sub_zsmul, hh, add_neg_cancel])
    have hkl' : k = l := by omega
    subst l
    have ht : E0_T ≠ 0 := by intro h; cases h
    cases b <;> cases c <;> simp [decomposeMap, ht] at he ⊢
  · intro Q
    obtain ⟨m,hm⟩ := generated_E0 Q
    rcases hm with h|h|h|h
    · exact ⟨(m,false), by simpa [decomposeMap] using h.symm⟩
    · exact ⟨(-(m:ℤ),false), by simpa [decomposeMap] using h.symm⟩
    · exact ⟨(m,true), by simpa [decomposeMap] using h.symm⟩
    · exact ⟨(-(m:ℤ),true), by simpa [decomposeMap] using h.symm⟩

end CyclotomicForms.Fourth
