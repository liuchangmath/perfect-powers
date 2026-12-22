import CyclotomicForms.Section11.SevenResidues
import Mathlib.Tactic.Positivity

/-!
For a slope t modulo M the witness w encodes a sign and a positive integer d.
The determinant bound forces d*b = ±a*r.  Any auxiliary modulus coprime
to a must then admit a slope s with d*s = ±r modulo that modulus.
No completeness assumption about the algorithm finding w is needed.
-/
namespace CyclotomicForms.Section11.SevenNorm

def reflect (w m t : ℕ) : ℕ := if w % 2 = 0 then t else m - t % m

def obstruct (w d r p : ℕ) : Bool :=
  decide (0 < p) && !((residues p).any fun s => d*s % p == reflect w p r % p)

def shortCheck (M A B : ℕ) (aux : List ℕ) (t w : ℕ) : Bool :=
  let d := w / 2
  let r := d * reflect w M t % M
  decide (0 < d ∧ d*B+r*A < M) && (r == 0 || aux.any (obstruct w d r))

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

private theorem obstruct_sound {a b : ℤ} {w d r p : ℕ} (hp : Pass a b p)
    (he : (d:ℤ)*b = a * (if w % 2 = 0 then (r:ℤ) else -(r:ℤ)))
    (hc : obstruct w d r p = true) : False := by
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
  have hyes : (residues p).any (fun s => d*s % p == reflect w p r % p) = true :=
    List.any_eq_true.mpr ⟨s,hmem,beq_iff_eq.mpr hv⟩
  exact Bool.false_ne_true (hc.2.symm.trans hyes)

theorem shortCheck_sound {a b : ℤ} {M A B t w : ℕ} {aux : List ℕ}
    (ha : |a| ≤ (A:ℤ)) (hb : |b| ≤ (B:ℤ)) (hb0 : b ≠ 0)
    (hp : ∀ p ∈ aux, Pass a b p) (ht : a * (t:ℤ) ≡ b [ZMOD (M:ℤ)])
    (hc : shortCheck M A B aux t w = true) : False := by
  let d := w / 2
  let r := d * reflect w M t % M
  have hc' : (0 < d ∧ d*B+r*A < M) ∧ (r = 0 ∨ aux.any (obstruct w d r) = true) := by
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
  rcases hu with h | h
  · have hd' : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    exact mul_ne_zero hd' hb0 (by simpa [h] using he)
  obtain ⟨p,hp',h⟩ := List.any_eq_true.mp h
  exact obstruct_sound (hp p hp') he h

end CyclotomicForms.Section11.SevenNorm
