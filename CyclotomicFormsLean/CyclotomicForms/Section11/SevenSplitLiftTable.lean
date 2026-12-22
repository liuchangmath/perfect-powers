import CyclotomicForms.Section11.SevenResidues
import CyclotomicForms.Section3.Packed

/-! The roots of M₁(1,r) modulo p². We first check r mod p, then
enumerate all p lifts of each root. -/
namespace CyclotomicForms.Section11.SevenNorm
open CyclotomicForms.Section3

private def liftOK (p : ℕ) : Bool :=
  Packed.allBelow p fun s =>
    !(M₁ 1 s % p == 0) || Packed.allBelow p fun j =>
      let r := s + p*j
      !(M₁ 1 r % ((p:ℤ)^2) == 0) || decide (r ∈ residues (p^2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem lifts : [71,211,281,421,491].all liftOK = true := by decide +kernel

variable {p : ℕ} {a b : ℤ}

private theorem mod_M₁ {m c : ℤ} (h : b ≡ c [ZMOD m]) :
    M₁ a b ≡ M₁ a c [ZMOD m] := by
  unfold M₁
  exact h.mul (((Int.ModEq.rfl.add ((h.pow 2).mul_left _)).add
    ((h.pow 4).mul_left _)).add ((h.pow 6).mul_left _))

private theorem residue_root (hp : p ∈ [71,211,281,421,491]) {r : ℕ} (hr : r < p^2)
    (hd : (p:ℤ)^2 ∣ M₁ 1 r) : r ∈ residues (p^2) := by
  have hp0 : 0 < p := by simp at hp; omega
  let s := r % p
  let j := r / p
  have hs : s < p := Nat.mod_lt _ hp0
  have hj : j < p := (Nat.div_lt_iff_lt_mul hp0).mpr (by rwa [← sq])
  have he : s + p*j = r := Nat.mod_add_div r p
  have hh : (s : ℤ) ≡ r [ZMOD (p:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨j, by
      have he' : (s:ℤ) + p*(j:ℤ) = r := by exact_mod_cast he
      omega⟩
  have hs0 : M₁ 1 s % (p:ℤ) = 0 := Int.dvd_iff_emod_eq_zero.mp <|
    (mod_M₁ hh).dvd_iff.mpr (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hd)
  have hh' := Packed.at_index (List.all_eq_true.mp lifts p hp) hs
  simp only [hs0, beq_self_eq_true, Bool.not_true, Bool.false_or] at hh'
  have hfin := Packed.at_index hh' hj
  simpa [he, Int.dvd_iff_emod_eq_zero.mp hd] using hfin

theorem pass_of_dvd_M₁ (hp : p ∈ [71,211,281,421,491]) (ha : IsCoprime a (p : ℤ))
    (hd : (p : ℤ)^2 ∣ M₁ a b) : Pass a b (p^2) := by
  have hp0 : 0 < p := by simp at hp; omega
  have hc : IsCoprime a ((p:ℤ)^2) := ha.pow_right
  obtain ⟨u,v,hu⟩ := (show IsCoprime a ((p:ℤ)^2) from hc)
  let r := (u*b % ((p:ℤ)^2)).toNat
  have hr : (r : ℤ) = u*b % ((p:ℤ)^2) := Int.toNat_of_nonneg
    (Int.emod_nonneg _ (by positivity))
  have hr' : r < p^2 := by
    have ht : (r : ℤ) < (p:ℤ)^2 := hr.trans_lt (Int.emod_lt_of_pos _ (by positivity))
    exact_mod_cast ht
  have he : a * (r : ℤ) ≡ b [ZMOD (p:ℤ)^2] := by
    rw [hr]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨v*b + a*(u*b / (p:ℤ)^2), ?_⟩
    linear_combination -b * hu - a * Int.emod_add_mul_ediv (u*b) ((p:ℤ)^2)
  have ha' : (p:ℤ)^2 ∣ a^7 * M₁ 1 r := by
    rw [show a^7 * M₁ 1 r = M₁ a (a*r) by unfold M₁; ring]
    exact (mod_M₁ he).dvd_iff.mpr hd
  have hd' : (p:ℤ)^2 ∣ M₁ 1 r := hc.symm.pow_right.dvd_of_dvd_mul_left ha'
  unfold Pass
  rw [Nat.cast_pow]
  exact ⟨hc, r, residue_root hp hr' hd', he⟩

end CyclotomicForms.Section11.SevenNorm

