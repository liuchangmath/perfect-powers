import CyclotomicForms.Section7.NonTorsion
import CyclotomicForms.Section7.SquareClass

/-!
# Explicit two-isogeny descent on E₀

These identities invert the two isogenies at the level of affine coordinates.
They avoid the use of a rank formula or a general finite-generation theorem.
-/
namespace CyclotomicForms.Fourth

/-- Translation by the point of order two, for either coefficient c. -/
private lemma flip5 {x y c : ℚ} (hx : x ≠ 0) (h : y^2 = x*(x^2+c*x+5)) :
    (5*y/x^2)^2 = (5/x)*((5/x)^2+c*(5/x)+5) := by
  field_simp
  linear_combination h

/-- Lift a point with square abscissa to the dual curve. -/
private lemma toDual {x y : ℚ} (hx : x ≠ 0) (h : y^2 = x*(x^2-5*x+5)) (hs : IsSquare x) :
    ∃ u v : ℚ, u ≠ 0 ∧ v^2 = u*(u^2+10*u+5) ∧ u^2+10*u+5 = 4*x*u := by
  obtain ⟨s, hs⟩ := hs
  have hn : s ≠ 0 := by intro e; simp [hs,e] at hx
  have hr : (y/s)^2 = x^2-5*x+5 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hn), h, sq s, ← hs, mul_comm x]
  let u := 2*x - 5 + 2*(y/s)
  have hu : u^2+10*u+5 = 4*x*u := by
    dsimp [u]
    linear_combination 4 * hr
  have hn' : u ≠ 0 := by intro e; norm_num [e] at hu
  refine ⟨u, 2*s*u, hn', ?_, hu⟩
  rw [hu, hs]
  ring

/-- Lift back to E₀, obtaining an abscissa whose double has abscissa x. -/
private lemma fromDual {u v x : ℚ} (hu : u ≠ 0) (h : v^2 = u*(u^2+10*u+5))
    (he : u^2+10*u+5 = 4*x*u) (hs : IsSquare u) :
    ∃ t w : ℚ, t ≠ 0 ∧ w^2 = t*(t^2-5*t+5) ∧ t^2-5*t+5 ≠ 0 ∧
      (t^2-5)^2 / (4*t*(t^2-5*t+5)) = x := by
  obtain ⟨s, hs⟩ := hs
  have hn : s ≠ 0 := by intro e; simp [hs,e] at hu
  have hr : (v/s)^2 = u^2+10*u+5 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hn), h, sq s, ← hs, mul_comm u]
  let t := (u+5+v/s)/2
  have ht : t^2-5*t+5 = u*t := by
    dsimp [t]
    linear_combination hr / 4
  have ht' : t ≠ 0 := by intro e; norm_num [e] at ht
  have hd : t^2-5*t+5 ≠ 0 := ht.symm ▸ mul_ne_zero hu ht'
  refine ⟨t, s*t, ht', ?_, hd, ?_⟩
  · rw [ht, hs]; ring
  · rw [div_eq_iff (by exact mul_ne_zero (mul_ne_zero (by norm_num) ht') hd)]
    calc
      _ = ((u+5)*t)^2 - 20*t^2 := by
        have hg : (u+5)*t = t^2+5 := by linarith
        rw [hg]; ring
      _ = (u^2+10*u+5)*t^2 := by ring
      _ = _ := by rw [he, ht]; ring

private lemma flip_dual_lift {x u : ℚ} (hu : u ≠ 0) (he : u^2+10*u+5 = 4*x*u) :
    (5/u)^2 + 10*(5/u) + 5 = 4*x*(5/u) := by
  field_simp
  linear_combination he


open WeierstrassCurve.Affine

/-- Points in the identity component with square abscissa have rational halves. -/
theorem halve_large {x y : ℚ} (h : E0.Nonsingular x y) (hx : 5/2 < x) (hs : IsSquare x) :
    ∃ R : E0.Point, Point.some x y h = (2:ℕ) • R := by
  have hq := (E0_nonsingular_iff _ _).mp h
  obtain ⟨u,v,hu,hv,he⟩ := toDual (y := y) (show x ≠ 0 by linarith) (by rw [hq]; ring) hs
  have hp : 0 < u := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*x-10 by linarith) hn]
  have hc := Quintic.class5 (c := 10) (y := v) hu (by norm_num; exact hv)
  obtain ⟨t,w,ht,hw,hd,hh⟩ :
      ∃ t w : ℚ, t ≠ 0 ∧ w^2 = t*(t^2-5*t+5) ∧ t^2-5*t+5 ≠ 0 ∧
        (t^2-5)^2 / (4*t*(t^2-5*t+5)) = x := by
    rcases hc with h₁|h₂|h₃|h₄
    · exact fromDual hu hv he h₁
    · exact fromDual (div_ne_zero (by norm_num) hu) (flip5 hu hv) (flip_dual_lift hu he) h₂
    · linarith [h₃.nonneg]
    · linarith [h₄.nonneg, show (0:ℚ) < 5 / u by positivity]
  have hR := (E0_nonsingular_iff t w).mpr (by rw [hw]; ring)
  have hn : w ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide)] at hw
    exact mul_ne_zero ht hd hw.symm
  have hD := Quintic.double_formula hR hn
  rw [← (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) ht) hd)).mpr hD] at hh
  let R := Point.some t w hR
  have rest : Point.some x y h = (2:ℕ) • R ∨ Point.some x y h = -((2:ℕ) • R) := by
    change Quintic.xCoord ((2:ℕ) • R) = x at hh
    cases hdbl : (2:ℕ) • R with
    | zero => rw [hdbl] at hh; change 0 = x at hh; linarith
    | some t' w' h' =>
      rw [hdbl] at hh
      exact Point.X_eq_iff.mp hh.symm
  rcases rest with h₁ | h₂
  · exact ⟨R,h₁⟩
  · exact ⟨-R,by rw [h₂,two_nsmul,two_nsmul,neg_add]⟩

end CyclotomicForms.Fourth
