import CyclotomicForms.Section11.ResidueLift
import CyclotomicForms.Section11.ResidueTable
import CyclotomicForms.Section11.Descent
import CyclotomicForms.Section9.ResidualBases

/-! The six surviving cases of the modulo 49 table as a necessary
condition on all primitive solutions. -/
namespace CyclotomicForms.Section11
open Residue

variable {x y z k : ℤ} {ε : ℕ} {a : Fin 4 → ℤ}

theorem seventh_filter (hs : IsSolution 5 x y z ε 7) (hl : -3 ≤ k) (hu : k ≤ 3)
    (hf : SeventhFactor x y k ε a) : allowed ε k x y := by
  let v := (V.factor ε k).prod (residues a).seven
  obtain ⟨t,ht⟩ := lift49 hf
  change V.mk x y 0 0 = v.plus (t.scale 49) at ht
  simp only [V.plus,V.scale,V.mk.injEq] at ht
  have hr : 49 ∣ v.c → 49 ∣ v.d →
      (7 ∣ v.a ∧ 7 ∣ v.b) ∨ allowed ε k v.a v.b :=
    test_all hs.hε hl hu (rem7 (a 0)) (rem7 (a 1)) (rem7 (a 2)) (rem7 (a 3))
  rcases hr (by omega) (by omega) with hc | hc
  · have hd : (7:ℤ) ∣ x := by omega
    have he : (7:ℤ) ∣ y := by omega
    have hg : (7:ℕ) ∣ Int.gcd x y := by
      rw [Int.gcd_eq_natAbs]
      apply Nat.dvd_gcd
      · exact_mod_cast (Int.dvd_natAbs.mpr hd)
      · exact_mod_cast (Int.dvd_natAbs.mpr he)
    rw [hs.hcop] at hg
    exact (by decide : ¬ (7:ℕ) ∣ 1) hg |>.elim
  · unfold allowed at hc ⊢
    have hx : 49 ∣ x ↔ 49 ∣ v.a := by omega
    have hy : 49 ∣ y ↔ 49 ∣ v.b := by omega
    have hsub : 49 ∣ x-y ↔ 49 ∣ v.a-v.b := by omega
    have hadd : 49 ∣ x+y ↔ 49 ∣ v.a+v.b := by omega
    rwa [hx,hy,hsub,hadd]

theorem seventh_candidates (hs : IsSolution 5 x y z ε 7) (hn : |x| ≠ |y|) :
    ∃ (k : ℤ) (a : Fin 4 → ℤ), -3 ≤ k ∧ k ≤ 3 ∧ SeventhFactor x y k ε a ∧
      allowed ε k x y ∧ ∀ j, |a j| < 18500 := by
  obtain ⟨k,a,hl,hu,hf⟩ := seventh_descent hs
  refine ⟨k,a,hl,hu,hf,seventh_filter hs hl hu hf,?_⟩
  obtain ⟨ζ,hζ,he⟩ := hf
  apply coefficient_box hζ hl hu _ he
  have hh : Real.log (max |x| |y| : ℤ) < 64.58 := by
    simpa [Section9.logCap] using Section9.quintic_height hs hn (by decide)
  push_cast at hh
  exact hh

end CyclotomicForms.Section11
