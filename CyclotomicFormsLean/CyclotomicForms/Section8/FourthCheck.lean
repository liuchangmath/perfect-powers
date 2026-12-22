import CyclotomicForms.Section8.FourthResidues
import Mathlib.Tactic.Positivity

/-! Mixed-radix coverage and the short-vector test for the two slope tables.
The table is chosen by the twist. The slopes are y/(x+2y). -/
namespace CyclotomicForms.Section8.Fourth

def indexSum (mode : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (p,w)::l, i =>
    w * (((residues mode p)[i % (residues mode p).length]?).getD 0) + indexSum mode l (i / (residues mode p).length)

def choices (mode : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,_)::l => (residues mode p).length * choices mode l

def weightSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_,w)::l => w + weightSum l

variable {mode : ℕ}

private theorem weighted_index {a b : ℤ} {M : ℕ} {l : List (ℕ × ℕ)}
    (hp : ∀ z ∈ l, Pass mode a b z.1) (hd : ∀ z ∈ l, M ∣ z.2 * z.1) :
    ∃ i < choices mode l, a * (indexSum mode l i : ℤ) ≡ b * (weightSum l : ℤ) [ZMOD (M : ℤ)] := by
  induction l with
  | nil => exact ⟨0, by simp [choices], by simp [indexSum, weightSum]⟩
  | cons z l ih =>
    obtain ⟨p,w⟩ := z
    obtain ⟨r,hr,he⟩ := (hp (p,w) List.mem_cons_self).2
    obtain ⟨j,hj,hjr⟩ := List.getElem_of_mem hr
    obtain ⟨i,hi,hi'⟩ := ih (fun z hz => hp z (List.mem_cons_of_mem _ hz))
      (fun z hz => hd z (List.mem_cons_of_mem _ hz))
    have hlen : 0 < (residues mode p).length := Nat.zero_lt_of_lt hj
    refine ⟨j + (residues mode p).length * i, ?_, ?_⟩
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
    (hp : ∀ z ∈ l, Pass mode a b z.1) (hd : ∀ z ∈ l, M ∣ z.2 * z.1)
    (hw : weightSum l ≡ 1 [MOD M]) :
    ∃ i < choices mode l, a * (indexSum mode l i : ℤ) ≡ b [ZMOD (M : ℤ)] := by
  obtain ⟨i,hi,he⟩ := weighted_index hp hd
  refine ⟨i,hi,he.trans ?_⟩
  simpa using (Int.natCast_modEq_iff.mpr hw).mul_left b

def reflect (w m t : ℕ) : ℕ := if w % 2 = 0 then t else m - t % m

def obstruct (mode : ℕ) (w d r p : ℕ) : Bool :=
  decide (0 < p) && !((residues mode p).any fun s => d*s % p == reflect w p r % p)

def shortCheck (mode : ℕ) (M A B : ℕ) (aux : List ℕ) (t w : ℕ) : Bool :=
  let d := w / 2
  let r := d * reflect w M t % M
  decide (0 < d ∧ d*B+r*A < M) && (r == 0 || (w%2 == 0 && decide (d = r ∨ d = 2*r ∨ d = 3*r)) || aux.any (obstruct mode w d r))

private theorem reflected {m : ℕ} (hm : 0 < m) (w t : ℕ) :
    (reflect w m t : ℤ) ≡ (if w % 2 = 0 then (t : ℤ) else -(t : ℤ)) [ZMOD (m:ℤ)] := by
  unfold reflect
  split
  · exact Int.ModEq.refl _
  rw [Int.natCast_sub (Nat.mod_lt _ hm).le, Int.natCast_emod]
  have h0 : (m:ℤ) ≡ 0 [ZMOD (m:ℤ)] := by simp [Int.ModEq]
  simpa only [zero_sub] using h0.sub (Int.mod_modEq (t:ℤ) m)

private theorem determinant {a b : ℤ} {M A B t d r : ℕ}
    (ha : |a| ≤ (A:ℤ)) (hb : |b| ≤ (B:ℤ))
    (ht : a * (t:ℤ) ≡ b [ZMOD (M:ℤ)]) (hr : r = d * t % M)
    (hs : d*B + r*A < M) : (d:ℤ)*b = a*r := by
  have hmod : (r:ℤ) ≡ (d:ℤ)*t [ZMOD (M:ℤ)] := by
    rw [hr,Int.natCast_emod,Int.natCast_mul]
    exact Int.mod_modEq _ _
  have hdv : (M:ℤ) ∣ (d:ℤ)*b - a*r := by
    apply Int.modEq_iff_dvd.mp
    apply (hmod.mul_left a).trans
    rw [mul_left_comm]
    exact ht.mul_left _
  have hsz : |(d:ℤ)*b - a*r| < (M:ℤ) := by
    apply (abs_sub ..).trans_lt
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, mul_comm |a|]
    apply (add_le_add (mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg d))
      (mul_le_mul_of_nonneg_left ha (Int.natCast_nonneg r))).trans_lt
    exact_mod_cast hs
  by_contra hne
  exact not_le_of_gt hsz (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne))
    ((dvd_abs _ _).mpr hdv))

private theorem obstruct_sound {a b : ℤ} {w d r p : ℕ} (hp : Pass mode a b p)
    (he : (d:ℤ)*b = a * (if w % 2 = 0 then (r:ℤ) else -(r:ℤ)))
    (hc : obstruct mode w d r p = true) : False := by
  obtain ⟨hcop,s,hmem,hs⟩ := hp
  simp only [obstruct, Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hc
  have hu : a * ((d:ℤ)*s) ≡ a * (reflect w p r : ℤ) [ZMOD (p:ℤ)] := by
    rw [mul_left_comm]
    apply (hs.mul_left _).trans
    rw [he]
    exact (reflected hc.1 w r).symm.mul_left _
  have hv : d*s ≡ reflect w p r [MOD p] := by
    rw [← Int.natCast_modEq_iff, Int.natCast_mul, Int.modEq_iff_dvd]
    apply hcop.symm.dvd_of_dvd_mul_left
    rw [mul_sub]
    exact Int.modEq_iff_dvd.mp hu
  have hyes : (residues mode p).any (fun s => d*s % p == reflect w p r % p) = true :=
    List.any_eq_true.mpr ⟨s,hmem,beq_iff_eq.mpr hv⟩
  exact Bool.false_ne_true (hc.2.symm.trans hyes)

theorem shortCheck_sound {a b : ℤ} {M A B t w : ℕ} {aux : List ℕ}
    (ha : |a| ≤ (A:ℤ)) (hb : |b| ≤ (B:ℤ)) (hb0 : b ≠ 0)
    (h₁ : a ≠ b) (h₂ : a ≠ 2*b) (h₃ : a ≠ 3*b)
    (hp : ∀ p ∈ aux, Pass mode a b p) (ht : a * (t:ℤ) ≡ b [ZMOD (M:ℤ)])
    (hc : shortCheck mode M A B aux t w = true) : False := by
  let d := w / 2
  let r := d * reflect w M t % M
  have hc' : (0 < d ∧ d*B+r*A < M) ∧ ((r = 0 ∨ (w%2 = 0 ∧ (d = r ∨ d = 2*r ∨ d = 3*r))) ∨ aux.any (obstruct mode w d r) = true) := by
    simpa only [shortCheck,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] using hc
  obtain ⟨⟨hd,hs⟩,hu⟩ := hc'
  have hM : 0 < M := Nat.zero_le _ |>.trans_lt hs
  have he : (d:ℤ)*b = a * (if w % 2 = 0 then (r:ℤ) else -(r:ℤ)) := by
    have hg := (reflected hM w t).mul_left a
    split_ifs at hg ⊢ with h
    · exact determinant ha hb (hg.trans ht) rfl hs
    rw [mul_neg] at hg
    have hb' : |-b| ≤ (B:ℤ) := by rwa [abs_neg]
    have hk := determinant ha hb' (hg.trans ht.neg) rfl hs
    rw [mul_neg] at hk
    rw [mul_neg, ← hk, neg_neg]
  rcases hu with (h | ⟨hw,heq⟩) | h
  · have hd' : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    exact mul_ne_zero hd' hb0 (by simpa [h] using he)
  · rw [ite_eq_left hw] at he
    have hr : (r:ℤ) ≠ 0 := by omega
    rcases heq with h|h|h
    · rw [h,mul_comm] at he
      exact h₁ (mul_right_cancel₀ hr he.symm)
    · rw [h,Int.natCast_mul] at he
      push_cast at he
      apply h₂
      apply mul_right_cancel₀ hr
      rw [← he]
      ring
    · rw [h,Int.natCast_mul] at he
      push_cast at he
      apply h₃
      apply mul_right_cancel₀ hr
      rw [← he]
      ring
  obtain ⟨p,hp',h⟩ := List.any_eq_true.mp h
  exact obstruct_sound (hp p hp') he h

structure Sieve where
  mode : ℕ
  M : ℕ
  A : ℕ
  B : ℕ
  weights : List (ℕ × ℕ)
  aux : List ℕ

namespace Sieve

def scan (c : Sieve) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, i, s =>
    shortCheck c.mode c.M c.A c.B c.aux (indexSum c.mode c.weights i) (s%4294967296) &&
      scan c n (i+1) (s >>> 32)

def Clear (c : Sieve) (lo hi : ℕ) : Prop :=
  ∀ (i : ℕ), lo ≤ i → i < hi → ∀ a b : ℤ,
  |a| ≤ (c.A:ℤ) → |b| ≤ (c.B:ℤ) → b ≠ 0 → a ≠ b → a ≠ 2*b → a ≠ 3*b →
    (∀ p ∈ c.aux, Pass c.mode a b p) →
    a * (indexSum c.mode c.weights i : ℤ) ≡ b [ZMOD (c.M:ℤ)] → False

theorem checked {c : Sieve} {len i s : ℕ} (h : scan c len i s = true) :
    Clear c i (i + len) := by
  induction len generalizing i s with
  | zero => intro j hl hu; omega
  | succ n ih =>
    intro j hl hu a b ha hb hb0 h₁ h₂ h₃ hp ht
    rw [scan, Bool.and_eq_true] at h
    by_cases he : i = j
    · subst j
      exact shortCheck_sound ha hb hb0 h₁ h₂ h₃ hp ht h.1
    exact ih h.2 j (by omega) (by omega) a b ha hb hb0 h₁ h₂ h₃ hp ht

theorem join {c : Sieve} {lo mid hi : ℕ} (l : Clear c lo mid)
    (r : Clear c mid hi) : Clear c lo hi := by
  intro i hl hu
  rcases lt_or_ge i mid with h | h
  · exact l i hl h
  · exact r i h hu

end Sieve

theorem eliminate {c : Sieve} {a b : ℤ} {n : ℕ}
    (h : c.Clear 0 n) (hn : choices c.mode c.weights = n)
    (hd : ∀ z ∈ c.weights, c.M ∣ z.2 * z.1)
    (hw : weightSum c.weights ≡ 1 [MOD c.M])
    (hb : b ≠ 0) (h₁ : a ≠ b) (h₂ : a ≠ 2*b) (h₃ : a ≠ 3*b)
    (ha' : |a| ≤ (c.A:ℤ)) (hb' : |b| ≤ (c.B:ℤ))
    (hp : ∀ p ∈ c.weights.map Prod.fst ++ c.aux, Pass c.mode a b p) : False := by
  have hp' : ∀ z ∈ c.weights, Pass c.mode a b z.1 := fun z hz =>
    hp _ (List.mem_append_left _ (List.mem_map.mpr ⟨z,hz,rfl⟩))
  obtain ⟨i,hi,ht⟩ := indexSum_exists hp' hd hw
  rw [hn] at hi
  exact h i (Nat.zero_le _) hi a b ha' hb' hb h₁ h₂ h₃ (fun p h => hp _ (List.mem_append_right _ h)) ht

end CyclotomicForms.Section8.Fourth
