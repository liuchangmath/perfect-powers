import CyclotomicForms.Section12.TenPairs
import CyclotomicForms.Section6.FiveCube
import CyclotomicForms.Section6.FiveCubeFilter
import CyclotomicForms.Section8.SevenCube
import CyclotomicForms.Section10.PureReduction
import CyclotomicForms.Section11.Mod49

/-! Restrictions on the ten prime-exponent branches.
Each necessary condition is proved before it is used in the reduction. -/
namespace CyclotomicForms
open Section3 Section6 Section9 Section10 Section11

variable {x y z : ℤ} {p n ε : ℕ}

theorem cube_candidates (hs : IsSolution 5 x y z ε 3) :
    ∃ (k : ℕ) (v : Fin 4 → ℤ), k < 3 ∧ CubeFactor x y k ε v ∧
      FiveCubeFilter.rows ε k x y := by
  obtain ⟨k,a,hk,h⟩ := cube_descent hs
  exact ⟨k,a,hk,h,cube_filter_exact hs hk h⟩

theorem no_twisted_five_dvd (hs : IsSolution 5 x y z 1 n) (hd : 5 ∣ n) : False :=
  fifth_no_twist (hs.reduceExponent (by decide : 1 < 5) hd)

/-- Sufficient and necessary exclusions, in normalized coordinates. -/
structure RestrictedCases : Prop where
  squares : ∀ {p ε : ℕ} {X Y z : ℤ}, p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 →
    IsSolution p X Y z ε 2 → |Y| < X → False
  split23 : IndependentSlopes23
  cube5 : ∀ {X Y z : ℤ} {ε k : ℕ} {v : Fin 4 → ℤ},
    IsSolution 5 X Y z ε 3 → |Y| < X → 100000 < |z| → k < 3 →
    CubeFactor X Y k ε v → FiveCubeFilter.rows ε k X Y → False
  cube7 : ∀ {X Y z : ℤ} {ε : ℕ}, IsSolution 7 X Y z ε 3 → |Y| < X →
    Section8.SevenCube.Remaining X Y z ε → False
  fifth : ∀ {X Y z a b : ℤ}, IsSolution 5 X Y z 0 5 → |Y| < X →
    Real.log X < 145.52 → 100000 < |z| → |z| < 14 * 10^48 → Coefficients a b →
    a^2-5*b^2 = 4*|z| → PureNorm X Y a b → (25 ∣ Y ∨ 25 ∣ X) → b ≠ 0 → 5 ∣ b → False
  seventh : ∀ {X Y z k : ℤ} {ε : ℕ} {v : Fin 4 → ℤ},
    IsSolution 5 X Y z ε 7 → |Y| < X → Real.log X < 64.58 →
    100000 < |z| → |z| < twistCap 7 ε → -3 ≤ k → k ≤ 3 → SeventhFactor X Y k ε v →
    Residue.allowed ε k X Y → (∀ j, |v j| < 18500) → False

private theorem different {X Y : ℤ} (hy : |Y| < X) : |X| ≠ |Y| :=
  (hy.trans_le (le_abs_self _)).ne'

theorem RestrictedCases.toOpenCases (r : RestrictedCases) : OpenCases where
  squares := by
    intro p ε X Y z hp hs hy _
    by_cases he : p = 23
    · subst p
      exact different hy (square23_iff_independent.mpr r.split23 hs).abs_eq
    refine r.squares ?_ hs hy
    rcases hp with h|h|h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
    · exact (he h).elim
  cubes := by
    intro p ε X Y z hp hs hy _ hz
    rcases hp with rfl|rfl
    · obtain ⟨k,v,hk,hv,hr⟩ := cube_candidates hs
      exact r.cube5 hs hy (hz rfl) hk hv hr
    · exact r.cube7 hs hy (Section8.SevenCube.remaining hs (different hy))
  five := by
    intro q ε X Y z hq hs hy hh hl hu
    rcases hq with rfl|rfl|rfl
    · obtain ⟨rfl,h1,h2,a,b,hc,he,hp,hd,hb,h5⟩ := fifth_remaining hs (different hy)
      exact r.fifth hs hy (by simpa [logCap] using hh) h1 h2 hc he hp hd hb h5
    · obtain ⟨k,v,hk,hk',hv,hr,hb⟩ := seventh_candidates hs (different hy)
      exact r.seventh hs hy (by simpa [logCap] using hh) hl hu hk hk' hv hr hb
    · exact different hy (trivial_five_eleven hs).abs_eq

theorem classification_iff_restricted : ClassificationTheorem ↔ RestrictedCases := by
  refine ⟨fun h ↦ ?_, fun r ↦ classification_iff_open_cases.mpr r.toOpenCases⟩
  have ht : TenExclusions := classification_iff_ten.mp h
  constructor
  · intro p ε X Y z hp hs hy
    apply different hy
    refine (ht (p := p) (n := 2) ?_ hs).abs_eq
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
  · apply square23_iff_independent.mp
    intro X Y z ε hs
    exact ht (by decide) hs
  · intro X Y z ε k v hs hy
    exact (different hy (ht (by decide) hs).abs_eq).elim
  · intro X Y z ε hs hy
    exact (different hy (ht (by decide) hs).abs_eq).elim
  · intro X Y z a b hs hy
    exact (different hy (ht (by decide) hs).abs_eq).elim
  · intro X Y z k ε v hs hy
    exact (different hy (ht (by decide) hs).abs_eq).elim

end CyclotomicForms
