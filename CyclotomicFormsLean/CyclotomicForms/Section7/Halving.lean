import CyclotomicForms.Defs

/-!
# Explicit two-isogeny descent on E₁

These identities invert the two isogenies at the level of affine coordinates.
They avoid the use of a rank formula or a general finite-generation theorem.
-/
namespace CyclotomicForms.Quintic

/-- Translation by the point of order two, for either coefficient c. -/
lemma flip125 {x y c : ℚ} (hx : x ≠ 0) (h : y^2 = x*(x^2+c*x+125)) :
    (125*y/x^2)^2 = (125/x)*((125/x)^2+c*(125/x)+125) := by
  field_simp
  linear_combination h

/-- Lift a point with square abscissa to the dual curve. -/
lemma toDual {x y : ℚ} (hx : x ≠ 0) (h : y^2 = x*(x^2-25*x+125)) (hs : IsSquare x) :
    ∃ u v : ℚ, u ≠ 0 ∧ v^2 = u*(u^2+50*u+125) ∧ u^2+50*u+125 = 4*x*u := by
  obtain ⟨s, hs⟩ := hs
  have hn : s ≠ 0 := by intro e; simp [hs,e] at hx
  have hr : (y/s)^2 = x^2-25*x+125 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hn), h, sq s, ← hs, mul_comm x]
  let u := 2*x - 25 + 2*(y/s)
  have hu : u^2+50*u+125 = 4*x*u := by
    dsimp [u]
    linear_combination 4 * hr
  have hn' : u ≠ 0 := by intro e; norm_num [e] at hu
  refine ⟨u, 2*s*u, hn', ?_, hu⟩
  rw [hu, hs]
  ring

/-- Lift back to E₁, obtaining an abscissa whose double has abscissa x. -/
lemma fromDual {u v x : ℚ} (hu : u ≠ 0) (h : v^2 = u*(u^2+50*u+125))
    (he : u^2+50*u+125 = 4*x*u) (hs : IsSquare u) :
    ∃ t w : ℚ, t ≠ 0 ∧ w^2 = t*(t^2-25*t+125) ∧ t^2-25*t+125 ≠ 0 ∧
      (t^2-125)^2 / (4*t*(t^2-25*t+125)) = x := by
  obtain ⟨s, hs⟩ := hs
  have hn : s ≠ 0 := by intro e; simp [hs,e] at hu
  have hr : (v/s)^2 = u^2+50*u+125 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hn), h, sq s, ← hs, mul_comm u]
  let t := (u+25+v/s)/2
  have ht : t^2-25*t+125 = u*t := by
    dsimp [t]
    linear_combination hr / 4
  have ht' : t ≠ 0 := by intro e; norm_num [e] at ht
  have hd : t^2-25*t+125 ≠ 0 := ht.symm ▸ mul_ne_zero hu ht'
  refine ⟨t, s*t, ht', ?_, hd, ?_⟩
  · rw [ht, hs]; ring
  · rw [div_eq_iff (by exact mul_ne_zero (mul_ne_zero (by norm_num) ht') hd)]
    calc
      _ = ((u+25)*t)^2 - 500*t^2 := by
        have hg : (u+25)*t = t^2+125 := by linarith
        rw [hg]; ring
      _ = (u^2+50*u+125)*t^2 := by ring
      _ = _ := by rw [he, ht]; ring

lemma flip_dual_lift {x u : ℚ} (hu : u ≠ 0) (he : u^2+50*u+125 = 4*x*u) :
    (125/u)^2 + 50*(125/u) + 125 = 4*x*(125/u) := by
  field_simp
  linear_combination he

end CyclotomicForms.Quintic
