import CyclotomicForms.Section10.PureResidues

/-! Mixed-radix indexing of the CRT sums for the local residue lists. -/
namespace CyclotomicForms.Section10.PureCRT

def indexSum : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (p,w)::l, i =>
    w * (((residues p)[i % (residues p).length]?).getD 0) + indexSum l (i / (residues p).length)

def choices : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,_)::l => (residues p).length * choices l

def weightSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_,w)::l => w + weightSum l


theorem weighted_index {a b : ℤ} {M : ℕ} {l : List (ℕ × ℕ)}
    (hp : ∀ z ∈ l, Pass a b z.1) (hd : ∀ z ∈ l, M ∣ z.2 * z.1) :
    ∃ i < choices l, a * (indexSum l i : ℤ) ≡ b * (weightSum l : ℤ) [ZMOD (M : ℤ)] := by
  induction l with
  | nil => exact ⟨0, by decide, by simp [indexSum, weightSum]⟩
  | cons z l ih =>
    obtain ⟨p,w⟩ := z
    obtain ⟨r,hr,he⟩ := (hp (p,w) List.mem_cons_self).2
    obtain ⟨j,hj,hjr⟩ := List.getElem_of_mem hr
    obtain ⟨i,hi,hi'⟩ := ih (fun z hz => hp z (List.mem_cons_of_mem _ hz))
      (fun z hz => hd z (List.mem_cons_of_mem _ hz))
    have hlen : 0 < (residues p).length := Nat.zero_lt_of_lt hj
    refine ⟨j + (residues p).length * i, ?_, ?_⟩
    · rw [choices, Nat.add_comm]
      exact lt_of_lt_of_le (Nat.add_lt_add_left hj _)
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi)
    · have hd' : (M : ℤ) ∣ (w : ℤ) * p := by
        rw [← Int.natCast_mul, Int.ofNat_dvd]
        exact hd (p,w) List.mem_cons_self
      have hw : a * ((w : ℤ) * r) ≡ b * w [ZMOD (M : ℤ)] := by
        rw [mul_left_comm a, mul_comm b]
        exact Int.ModEq.of_dvd hd' he.mul_left'
      rw [indexSum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj,
        List.getElem?_eq_getElem hj, hjr, Option.getD_some, Nat.add_mul_div_left _ _ hlen,
        Nat.div_eq_of_lt hj, Nat.zero_add, weightSum, Int.natCast_add, Int.natCast_add,
        Int.natCast_mul, mul_add, mul_add]
      exact hw.add hi'

theorem indexSum_exists {a b : ℤ} {M : ℕ} {l : List (ℕ × ℕ)}
    (hp : ∀ z ∈ l, Pass a b z.1) (hd : ∀ z ∈ l, M ∣ z.2 * z.1)
    (hw : weightSum l ≡ 1 [MOD M]) :
    ∃ i < choices l, a * (indexSum l i : ℤ) ≡ b [ZMOD (M : ℤ)] := by
  obtain ⟨i,hi,he⟩ := weighted_index hp hd
  refine ⟨i,hi,he.trans ?_⟩
  simpa using (Int.natCast_modEq_iff.mpr hw).mul_left b

end CyclotomicForms.Section10.PureCRT

