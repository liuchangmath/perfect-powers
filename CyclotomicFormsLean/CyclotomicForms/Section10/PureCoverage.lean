import CyclotomicForms.Section10.PureScan

/-! The packing is a cache. All 2850 entries are proved equal to the
corresponding exact sums of CRT weights. -/
namespace CyclotomicForms.Section10.PureCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def validate (l : List (ℕ × ℕ)) (pack : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => (word pack i == indexSum l i) && validate l pack i

private theorem correct {l : List (ℕ × ℕ)} {pack n : ℕ}
    (h : validate l pack n = true) (i : ℕ) (hi : i < n) :
    word pack i = indexSum l i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [validate,Bool.and_eq_true,beq_iff_eq] at h
    by_cases he : i = n
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)

private theorem left_ok : validate leftWeights leftData 1500 = true := by decide +kernel
private theorem right_ok : validate rightWeights rightData 1350 = true := by decide +kernel

theorem slope_covered {a b : ℤ} (hp : ∀ p ∈ moduli, Pass a b p) :
    ∃ k < 2025000, a * (slope k : ℤ) ≡ b [ZMOD (modulus:ℤ)] := by
  have lp : ∀ z ∈ leftWeights, z.1 ∈ moduli := by decide
  have rp : ∀ z ∈ rightWeights, z.1 ∈ moduli := by decide
  obtain ⟨i,hi,he⟩ := weighted_index (M := modulus)
    (fun z hz => hp _ (lp z hz)) (by decide +kernel)
  obtain ⟨j,hj,hf⟩ := weighted_index (M := modulus)
    (fun z hz => hp _ (rp z hz)) (by decide +kernel)
  rw [show choices leftWeights = 1500 by decide +kernel] at hi
  rw [show choices rightWeights = 1350 by decide +kernel] at hj
  refine ⟨i + 1500*j, by omega, ?_⟩
  rw [slope,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt hi,Nat.zero_add,correct left_ok i hi,correct right_ok j hj,
    Int.natCast_add,mul_add]
  apply (he.add hf).trans
  have hw : weightSum leftWeights + weightSum rightWeights ≡ 1 [MOD modulus] := by decide +kernel
  rw [← mul_add,← Int.natCast_add]
  simpa only [Int.natCast_one,mul_one] using (Int.natCast_modEq_iff.mpr hw).mul_left b

theorem eliminate {a b : ℤ} (hc : Clear 0 2025000)
    (ha : 0 < a) (hb : b ≠ 0) (ha' : a < 50000000000000) (hb' : |b| < 4550000000000)
    (hp : ∀ p ∈ moduli, Pass a b p) : False := by
  have hs : ∀ p ∈ checks, p ∈ moduli := by decide
  obtain ⟨i,hi,ht⟩ := slope_covered hp
  exact hc i (Nat.zero_le _) hi a b (by rw [abs_of_pos ha]; exact ha'.le)
    hb'.le hb (fun p h => hp _ (hs p h)) ht

end CyclotomicForms.Section10.PureCRT
