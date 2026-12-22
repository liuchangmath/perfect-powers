import CyclotomicForms.Section6.NinthBounds
import CyclotomicForms.Section6.NinthNorm
import CyclotomicForms.Section6.NinthRows
import CyclotomicForms.Section6.NinthAxis
import CyclotomicForms.Section6.NinthBlocks

/-! The ninth power can be settled without assuming a result for cubes.
The signs of the two non-axis rows give the same sieve after negating b. -/
namespace CyclotomicForms.Section6
open NinthNorm

theorem trivial_five_nine {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 9) :
    IsTrivialSolution x y z ε 9 := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨X,Y,h,_,hx,_,hy,_⟩ := hs.normalization hn
  have hH : Real.log X < 64.58 := by
    rw [hx]
    simpa [Section9.logCap] using Section9.quintic_height hs hn (by decide)
  obtain ⟨k,v,hl,hu,hf⟩ := ninth_descent h
  have hr := ninth_rows h hl hu hf
  have hrows : axis ε k ∨ plus ε k ∨ minus ε k := by
    unfold Ninth.allowed at hr
    unfold axis plus minus
    omega
  obtain ⟨a,b,C,ha,hc,ha₀,hp₀,hm₀⟩ := NinthNorm.reduce ((abs_nonneg _).trans_lt hy) hf hrows
  rcases hrows with hrow | hrow | hrow
  · have hC : C = 1 ∨ C = 625 := by unfold axis at hrow; omega
    obtain ⟨hb,h₁,h₂⟩ := axis_bounds h hy hH ha hC (ha₀ hrow)
    exact eliminate axisClear (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ha hb h₁ h₂ (pass_axis h hf hC hrow (ha₀ hrow))
  · have hC : C = 1 ∨ C = 625 := by unfold plus at hrow; omega
    obtain ⟨hb,h₁,h₂⟩ := plus_bounds h hy hH ha hC (hp₀ hrow)
    exact eliminate pmClear (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ha hb h₁ h₂ (pass_plus h hf hC hrow (hp₀ hrow))
  · have hC : C = 1 ∨ C = 3125 := by unfold minus at hrow; omega
    obtain ⟨hb,h₁,h₂⟩ := minus_bounds h hy hH ha hC (hm₀ hrow)
    exact eliminate pmClear (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ha (neg_ne_zero.mpr hb) h₁ (by rwa [abs_neg]) (pass_minus h hf hC hrow (hm₀ hrow))

end CyclotomicForms.Section6
