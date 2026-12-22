import CyclotomicForms.Section8.CubeSplitCheck

/-! Two mixed-radix sums cover every compatible system of local slopes.
The modulus 63 is used only for the twisted equation. -/
namespace CyclotomicForms.Section8.CubeSplit
namespace Sieve

def Moduli (m : Mode) : List ℕ :=
  if m = .twist then 63 :: splitPrimes m else splitPrimes m

theorem eliminate {c : Sieve} {L R : List (ℕ × ℕ)} {l r n : ℕ} {a b : ℤ}
    (hl : validate c.mode L c.leftData l = true)
    (hr : validate c.mode R c.rightData r = true)
    (hcl : choices c.mode L = l) (hcr : choices c.mode R = r)
    (hs : c.size = l) (hn : n = l*r)
    (hpL : ∀ z ∈ L, z.1 ∈ Moduli c.mode) (hpR : ∀ z ∈ R, z.1 ∈ Moduli c.mode)
    (hdL : ∀ z ∈ L, c.M ∣ z.2 * z.1) (hdR : ∀ z ∈ R, c.M ∣ z.2 * z.1)
    (hw : weightSum L + weightSum R ≡ 1 [MOD c.M])
    (hc : Clear c 0 n)
    (ha : |a| ≤ ((3*c.B:ℕ):ℤ)) (hb : |b| ≤ (c.B:ℤ))
    (h0 : b ≠ 0) (h₁ : a ≠ b) (h₂ : a ≠ 2*b) (h₃ : a ≠ 3*b)
    (hp : ∀ p ∈ Moduli c.mode, Fits c.mode a b p)
    (hq : ∀ p ∈ c.aux, Pass c.mode a b p) : False := by
  obtain ⟨i,hi,he⟩ := weighted_index (fun z hz => hp _ (hpL z hz)) hdL
  obtain ⟨j,hj,hf⟩ := weighted_index (fun z hz => hp _ (hpR z hz)) hdR
  rw [hcl] at hi
  rw [hcr] at hj
  have hix : i + l*j < n := by
    rw [hn]
    refine (Nat.add_lt_add_right hi _).trans_le ?_
    rw [Nat.add_comm, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hj
  apply hc _ (Nat.zero_le _) hix a b ha hb h0 h₁ h₂ h₃ hq
  have hpos := (Nat.zero_le _).trans_lt hi
  rw [slope,hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ hpos,Nat.div_eq_of_lt hi,Nat.zero_add,
    correct hl i hi,correct hr j hj,Int.natCast_add,mul_add]
  apply (he.add hf).trans
  rw [← mul_add,← Int.natCast_add]
  simpa only [Int.natCast_one,mul_one] using (Int.natCast_modEq_iff.mpr hw).mul_left b

end Sieve

theorem fits_of_pass {m : Mode} {a b : ℤ}
    (hp : ∀ p ∈ splitPrimes m, Pass m a b p) (ht : m = .twist → 63 ∣ a-b) :
    ∀ p ∈ Sieve.Moduli m, Fits m a b p := by
  intro p h
  have h' : p ∈ splitPrimes m ∨ (p = 63 ∧ m = .twist) := by
    unfold Sieve.Moduli at h
    split at h
    · rcases List.mem_cons.mp h with h|h
      · exact .inr ⟨h,by assumption⟩
      · exact .inl h
    exact .inl h
  rcases h' with h₁|⟨rfl,h₁⟩
  · have hn : p ≠ 63 := by
      rintro rfl
      exact (show ∀ m, 63 ∉ splitPrimes m by intro m; cases m <;> decide) m h₁
    simpa only [Fits,rows,ite_eq_right hn] using (hp p h₁).2
  refine ⟨1,by simp [rows],?_⟩
  rw [Int.natCast_one,mul_one]
  exact Int.modEq_iff_dvd.mpr (by norm_num; have := ht h₁; omega)
end CyclotomicForms.Section8.CubeSplit
