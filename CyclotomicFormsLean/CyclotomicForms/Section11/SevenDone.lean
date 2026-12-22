import CyclotomicForms.Section11.SevenNormBounds
import CyclotomicForms.Section11.SevenAxis
import CyclotomicForms.Section11.SevenSplitLift
import CyclotomicForms.Section11.SevenEliminate

/-! A real quadratic sieve for the seventh powers, independent of the
four-dimensional CRTBox.Verified hypothesis of the original route. -/
namespace CyclotomicForms.Section11
open SevenSplit SevenNorm

theorem trivial_five_seven {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 7) :
    IsTrivialSolution x y z ε 7 := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨X,Y,h,_,hx,_,hy,_⟩ := hs.normalization hn
  have hH : Real.log X < 64.58 := by
    rw [hx]
    simpa [Section9.logCap] using Section9.quintic_height hs hn (by decide)
  obtain ⟨k,v,_,_,hf,hr,_⟩ := seventh_candidates h (hy.trans_le (le_abs_self _)).ne'
  have hrows : axis ε k ∨ plus ε k ∨ minus ε k := by
    unfold Residue.allowed at hr
    unfold axis plus minus
    omega
  obtain ⟨a,b,C,ha,hc,ha₀,hp₀,hm₀⟩ := SevenNorm.reduce ((abs_nonneg _).trans_lt hy) hf hrows
  have hc' : C = 1 ∨ C = 125 ∨ C = 625 := by omega
  rcases hrows with hrow | hrow | hrow
  · have hc₀ : C = 1 ∨ C = 125 := by unfold axis at hrow; omega
    have hd : 49 ∣ X ∨ 49 ∣ Y := by
      unfold axis at hrow
      unfold Residue.allowed at hr
      omega
    obtain ⟨hb,hu,hv⟩ := axis_bounds h hy hH ha hc₀ (ha₀ hrow)
    exact no_axis ha hb hu hv (pass_axis h hf hc₀ hrow hd (ha₀ hrow))
  · obtain ⟨hb,hu,hv⟩ := plus_bounds h hy hH ha hc' (hp₀ hrow)
    exact no_pm ha hb hu hv (pass_pm h hf hc' (.inl ⟨hrow,hp₀ hrow⟩))
  · obtain ⟨hb,hu,hv⟩ := minus_bounds h hy hH ha hc' (hm₀ hrow)
    exact no_pm ha hb hu hv (pass_pm h hf hc' (.inr ⟨hrow,hm₀ hrow⟩))

end CyclotomicForms.Section11
