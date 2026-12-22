import CyclotomicForms.Section10.PureAll
import CyclotomicForms.Section10.PureCoverage
import CyclotomicForms.Section10.PurePass
import CyclotomicForms.Section10.PureHeight

/-! Both twists of the fifth power at index five. -/
namespace CyclotomicForms.Section10

theorem trivial_five_five {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 5) :
    IsTrivialSolution x y z ε 5 := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨X,Y,h,_,_,_,hy,_⟩ := hs.normalization hn
  obtain ⟨rfl,j,v,hf,hj,hc,hp,ha,hb,hd,_⟩ :=
    fifth_pure_factor h (hy.trans_le (le_abs_self _)).ne'
  obtain ⟨h₁,h₂,h₃⟩ := pure_half_box hy (pure_height h hy) hc hp ha hb
  have hn' : numB v / 2 ≠ 0 := by
    have := hp.nonzero h.x_ne_zero h.y_ne_zero
    omega
  exact PureCRT.eliminate PureCRT.all_clear h₁ hn' h₂ h₃
    (PureCRT.pass_all h hf hj hc hp ha hb hd)

end CyclotomicForms.Section10
