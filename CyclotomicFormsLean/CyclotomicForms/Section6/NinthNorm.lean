import CyclotomicForms.Section6.NinthTypes
import CyclotomicForms.Section11.SevenNorm

/-!
# §6. Relative norms in the ninth-power descent

We use the same integral quadratic coordinates and the same three
normalizations as for the seventh power. Multiplication by the square
of the quadratic integer gives the new degree-nine coordinate formulas.
-/

namespace CyclotomicForms.Section6.NinthNorm
open Section11
open Section11.SevenNorm (A U L gamma delta ordinary scale_S scale_T)
open scoped ComplexConjugate
noncomputable section

private def constTerm (v : Fin 4 → ℤ) : ℤ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2
private def edge (v : Fin 4 → ℤ) : ℤ := v 0 * v 1 + v 1 * v 2 + v 2 * v 3
private def diag (v : Fin 4 → ℤ) : ℤ := v 0 * v 2 + v 0 * v 3 + v 1 * v 3
private def lengthSq (v : Fin 4 → ℤ) (t : ℝ) : ℝ :=
  constTerm v + t * edge v + (-1-t)*diag v

private theorem beta_sq {w : ℂ} (hw : IsPrimitiveRoot w 5) (v : Fin 4 → ℤ) :
    ‖evalBeta v w‖^2 = lengthSq v (2*w.re) := by
  have h1 := fifth_conj_one hw
  have h2 := fifth_conj_two hw
  have h3 : conj (w^3) = w^2 := by rw [← h2, starRingEnd_self_apply]
  have ht : ((2*w.re:ℝ):ℂ) = w+w^4 := by
    rw [← h1]
    apply Complex.ext <;> simp; ring
  have ht' : ((-1-2*w.re:ℝ):ℂ) = w^2+w^3 := by
    rw [Complex.ofReal_sub,ht]
    push_cast
    linear_combination -Residue.fifth_relation hw
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← Complex.mul_conj',lengthSq,Complex.ofReal_add,
    Complex.ofReal_add,Complex.ofReal_mul _ (edge v:ℝ),Complex.ofReal_mul _ (diag v:ℝ),ht,ht']
  rw [← Residue.ofCoeffs_at]
  simp only [Residue.ofCoeffs,Residue.V.atRoot,map_add,map_mul,map_intCast,
    h1,h2,h3,constTerm,edge,diag]
  push_cast
  linear_combination
    ((v 1 : ℂ)^2+(v 2 : ℂ)^2+(v 3 : ℂ)^2 +
      ((v 2 : ℂ)*v 1+(v 3 : ℂ)*v 2)*w + (v 3 : ℂ)*v 1*w^2) * hw.pow_eq_one

variable {x y k : ℤ} {ε : ℕ} {v : Fin 4 → ℤ}
private def eqAt (x y k : ℤ) (ε : ℕ) (v : Fin 4 → ℤ) (t : ℝ) : Prop :=
  (x:ℝ)^2 + t*x*y + (y:ℝ)^2 = (2-t)^ε*(2+t)^k*lengthSq v t ^ 9

private theorem norm_at {w : ℂ} (hw : IsPrimitiveRoot w 5)
    (he : (x:ℂ)+w*y = (1-w)^ε*(1+w)^k*evalBeta v w ^ 9) :
    eqAt x y k ε v (2*w.re) := by
  have h1 := hw.norm'_eq_one (by decide)
  have hnorm : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq,h1,one_pow]
  have hm : ‖1-w‖^2 = 2-2*w.re := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,hnorm,one_mul,Complex.conj_re]
    ring
  have hp : ‖1+w‖^2 = 2+2*w.re := by
    rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,hnorm,one_mul,Complex.conj_re]
    ring
  have hl : ‖(x:ℂ)+w*y‖^2 = (x:ℝ)^2+(2*w.re)*x*y+(y:ℝ)^2 := by
    rw [mul_comm w, Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,norm_mul,h1,mul_one,Complex.norm_intCast,
      Complex.norm_intCast,sq_abs,sq_abs,Complex.mul_re,Complex.intCast_re,
      Complex.intCast_im,Complex.conj_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im]
    ring
  unfold eqAt
  rw [← hl, he]
  simp only [norm_mul,norm_pow,norm_zpow,mul_pow]
  rw [← pow_mul, Nat.mul_comm ε 2, pow_mul, hm, ← zpow_natCast (‖1 + w‖ ^ k),
    ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, hp,
    ← pow_mul, Nat.mul_comm 9 2, pow_mul, beta_sq hw]

theorem pair (hf : NinthFactor x y k ε v) {r : ℝ} (hr : r^2 = 5) :
    A x y r = L r ^ ε * U r ^ k * gamma v r ^ 9 := by
  obtain ⟨ζ,hζ,he⟩ := hf
  have e1 := he 0
  have e2 := he 1
  norm_num at e1 e2
  have h1 := norm_at hζ e1
  have h2 := norm_at (hζ.pow_of_coprime 2 (by decide)) e2
  have hc : eqAt x y k ε v (Section9.phi-1) ∧ eqAt x y k ε v (-Section9.phi) := by
    rcases (Section9.fifth_root_sizes hζ).2.2 with ⟨h,h',_⟩|⟨h,h',_⟩
    · rw [h] at h1
      rw [h'] at h2
      exact ⟨h1,h2⟩
    · rw [h] at h1
      rw [h'] at h2
      exact ⟨h2,h1⟩
  have hd : eqAt x y k ε v ((r-1)/2) := by
    have hs : r^2 = Real.sqrt 5 ^ 2 := by rw [hr,Real.sq_sqrt (by norm_num)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · rw [show (r-1)/2 = Section9.phi-1 by rw [h]; unfold Section9.phi; ring]
      exact hc.1
    · rw [show (r-1)/2 = -Section9.phi by rw [h]; unfold Section9.phi; ring]
      exact hc.2
  unfold eqAt at hd
  rw [show 2-(r-1)/2 = L r by unfold L; ring, show 2+(r-1)/2 = U r by unfold U; ring] at hd
  change A x y r = L r ^ ε * U r ^ k * lengthSq v ((r-1)/2) ^ 9
  exact hd


end

variable {a b C x y k : ℤ} {r : ℝ} {ε : ℕ} {v : Fin 4 → ℤ}

private theorem U_inv (hr : r^2 = 5) : U r * U (-r) = 1 := by
  unfold U
  linear_combination -hr / 4

private theorem L_mul (hr : r^2 = 5) : L r * L (-r) = 5 := by
  unfold L
  linear_combination -hr / 4

private theorem S_sq (hr : r^2 = 5) : L (-r) ^ 2 = 5 * U r := by
  unfold L U
  linear_combination hr / 4

private theorem S_nine (hr : r^2 = 5) : L (-r)^9 * L r = 3125 * (U r)^4 := by
  calc
    _ = (L (-r)^2)^4 * (L r * L (-r)) := by ring
    _ = _ := by rw [S_sq hr, L_mul hr]; ring

private theorem T_nine (hr : r^2 = 5) : L r ^ 9 = 625 * L r * U r ^ (-4 : ℤ) := by
  have ht := S_sq (r := -r) (by rw [neg_sq,hr])
  rw [neg_neg, show U (-r) = (U r)⁻¹ from (inv_eq_of_mul_eq_one_right (U_inv hr)).symm] at ht
  calc
    _ = (L r ^ 2)^4 * L r := by ring
    _ = _ := by rw [ht]; norm_num; ring

theorem expand (a b : ℤ) (hr : r^2 = 5) :
    512 * delta a b r ^ 9 = (M₀ a b : ℝ) + M₁ a b * r := by
  have h₂ : 4 * delta a b r ^ 2 = (a:ℝ)^2 + 5*(b:ℝ)^2 + 2*a*b*r := by
    unfold delta
    linear_combination (b:ℝ)^2 * hr
  have h₀ : M₀ a b = SevenNorm.M₀ a b * (a^2+5*b^2) + 10*a*b*SevenNorm.M₁ a b := by
    unfold M₀ SevenNorm.M₀ SevenNorm.M₁
    ring
  have h₁ : M₁ a b = SevenNorm.M₁ a b * (a^2+5*b^2) + 2*a*b*SevenNorm.M₀ a b := by
    unfold M₁ SevenNorm.M₀ SevenNorm.M₁
    ring
  rw [show 512 * delta a b r ^ 9 = 128 * delta a b r ^ 7 * (4 * delta a b r ^ 2) by ring,
    SevenNorm.expand a b hr,h₂,h₀,h₁]
  push_cast
  linear_combination 2*(a:ℝ)*b*(SevenNorm.M₁ a b:ℝ)*hr

private theorem coefficients {D P Q : ℤ}
    (h : ∀ r : ℝ, r^2 = 5 →
      (D:ℝ) * (512 * delta a b r ^ 9) = (P:ℝ) + (Q:ℝ) * r) :
    D * M₀ a b = P ∧ D * M₁ a b = Q := by
  have hp : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hn : (-Real.sqrt 5) ^ 2 = 5 := by rw [neg_sq,hp]
  have h₁ := h _ hp
  have h₂ := h _ hn
  rw [expand a b hp] at h₁
  rw [expand a b hn] at h₂
  have e₀ : (D:ℝ) * M₀ a b = (P:ℝ) := by linear_combination (h₁+h₂)/2
  have e₁ : (D:ℝ) * M₁ a b = (Q:ℝ) := by
    apply mul_left_cancel₀ (show Real.sqrt 5 ≠ 0 by positivity)
    linear_combination (h₁-h₂)/2
  exact_mod_cast And.intro e₀ e₁

private theorem pos (hm : 0 < M₀ a b) : 0 < a := by
  have h : M₀ a b = a * (a^8 + 180*a^6*b^2 + 3150*a^4*b^4 + 10500*a^2*b^6 + 5625*b^8) := by
    unfold M₀
    ring
  rw [h] at hm
  by_contra! hn
  exact hm.not_ge (mul_nonpos_of_nonpos_of_nonneg hn (by positivity))

private theorem axis_result (hx : 0 < x) (hc : 0 < C)
    (h : ∀ r : ℝ, r^2 = 5 → delta a b r ^ 9 = (C:ℝ) * A x y r) :
    0 < a ∧ M₀ a b = 256*C*(2*x^2-x*y+2*y^2) ∧ M₁ a b = 256*C*x*y := by
  have he := coefficients (a := a) (b := b) (D := 1)
    (P := 256*C*(2*x^2-x*y+2*y^2)) (Q := 256*C*x*y) (by
      intro r hr
      rw [h r hr]
      unfold A
      push_cast
      ring)
  simp only [one_mul] at he
  refine ⟨pos (b := b) ?_,he⟩
  rw [he.1]
  exact mul_pos (by positivity) (by nlinarith [sq_nonneg (x-y),sq_nonneg y])

private theorem plus_result (hx : 0 < x) (hc : 0 < C)
    (h : ∀ r : ℝ, r^2 = 5 → delta a b r ^ 9 = (C:ℝ) * A x y r * U (-r)) :
    0 < a ∧ M₀ a b = 256*C*(3*x^2-4*x*y+3*y^2) ∧ M₁ a b = -256*C*(x-y)^2 := by
  have he := coefficients (a := a) (b := b) (D := 1)
    (P := 256*C*(3*x^2-4*x*y+3*y^2)) (Q := -256*C*(x-y)^2) (by
      intro r hr
      rw [h r hr]
      unfold A U
      push_cast
      linear_combination -128*(C:ℝ)*x*y*hr)
  simp only [one_mul] at he
  refine ⟨pos (b := b) ?_,he⟩
  rw [he.1]
  exact mul_pos (by positivity) (by nlinarith [sq_nonneg (x-y),sq_nonneg y])

private theorem minus_result (hx : 0 < x) (hc : 0 < C)
    (h : ∀ r : ℝ, r^2 = 5 → 5 * delta a b r ^ 9 = (C:ℝ) * A x y r * L (-r)) :
    0 < a ∧ M₀ a b = 256*C*(x^2+y^2) ∧ 5*M₁ a b = 256*C*(x+y)^2 := by
  have he := coefficients (a := a) (b := b) (D := 5)
    (P := 5*(256*C*(x^2+y^2))) (Q := 256*C*(x+y)^2) (by
      intro r hr
      push_cast
      rw [mul_left_comm, h r hr]
      unfold A L
      linear_combination 128*(C:ℝ)*x*y*hr)
  have he' := mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0) he.1
  refine ⟨pos (b := b) ?_,he',he.2⟩
  rw [he']
  positivity

theorem reduce (hx : 0 < x) (hf : NinthFactor x y k ε v)
    (hr : axis ε k ∨ plus ε k ∨ minus ε k) :
    ∃ a b C : ℤ, 0 < a ∧
      ((ε = 0 ∧ k = 4 ∧ C = 3125) ∨ (ε = 1 ∧ (k = -4 ∨ k = -3) ∧ C = 625) ∨ C = 1) ∧
      (axis ε k → M₀ a b = 256*C*(2*x^2-x*y+2*y^2) ∧ M₁ a b = 256*C*x*y) ∧
      (plus ε k → M₀ a b = 256*C*(3*x^2-4*x*y+3*y^2) ∧ M₁ a b = -256*C*(x-y)^2) ∧
      (minus ε k → M₀ a b = 256*C*(x^2+y^2) ∧ 5*M₁ a b = 256*C*(x+y)^2) := by
  rcases hr with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) |
    (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · obtain ⟨a,b,hab⟩ := ordinary v
    have h := axis_result (a := a) (b := b) (y := y) hx (by decide : (0:ℤ)<1) (by
      intro r h
      rw [hab r h,pair hf h]
      norm_num)
    exact ⟨a,b,1,h.1,by decide, fun _ => h.2,
      fun hp => absurd hp (by decide), fun hm => absurd hm (by decide)⟩
  · obtain ⟨a,b,hab⟩ := scale_T v
    have h := axis_result (a := a) (b := b) (y := y) hx (by decide : (0:ℤ)<625) (by
      intro r h
      rw [hab r h,mul_pow,T_nine h,pair hf h]
      push_cast
      ring)
    exact ⟨a,b,625,h.1,by decide, fun _ => h.2,
      fun hp => absurd hp (by decide), fun hm => absurd hm (by decide)⟩
  · obtain ⟨a,b,hab⟩ := ordinary v
    have h := plus_result (a := a) (b := b) (y := y) hx (by decide : (0:ℤ)<1) (by
      intro r h
      rw [hab r h,pair hf h]
      norm_num
      linear_combination -(gamma v r ^ 9) * U_inv h)
    exact ⟨a,b,1,h.1,by decide, fun ha => absurd ha (by decide),
      fun _ => h.2, fun hm => absurd hm (by decide)⟩
  · obtain ⟨a,b,hab⟩ := scale_T v
    have h := plus_result (a := a) (b := b) (y := y) hx (by decide : (0:ℤ)<625) (by
      intro r h
      rw [hab r h,mul_pow,T_nine h,pair hf h,
        show U (-r) = (U r)⁻¹ from (inv_eq_of_mul_eq_one_right (U_inv h)).symm]
      norm_num
      ring)
    exact ⟨a,b,625,h.1,by decide, fun ha => absurd ha (by decide),
      fun _ => h.2, fun hm => absurd hm (by decide)⟩
  · obtain ⟨a,b,hab⟩ := scale_S v
    have h := minus_result (a := a) (b := b) (y := y) hx (by decide : (0:ℤ)<3125) (by
      intro r h
      rw [hab r h,mul_pow,pair hf h]
      norm_num
      linear_combination
        -(L (-r)^9 * gamma v r^9) * L_mul h + (L (-r) * gamma v r^9) * S_nine h)
    exact ⟨a,b,3125,h.1,by decide, fun ha => absurd ha (by decide),
      fun hp => absurd hp (by decide), fun _ => h.2⟩
  · obtain ⟨a,b,hab⟩ := ordinary v
    have h := minus_result (a := a) (b := b) (y := y) hx (by decide : (0:ℤ)<1) (by
      intro r h
      rw [hab r h,pair hf h]
      norm_num
      linear_combination -(gamma v r^9) * L_mul h)
    exact ⟨a,b,1,h.1,by decide, fun ha => absurd ha (by decide),
      fun hp => absurd hp (by decide), fun _ => h.2⟩

end CyclotomicForms.Section6.NinthNorm
