import CyclotomicForms.Section11.SevenNormDefs
import CyclotomicForms.Section11.SevenSplitDefs
import CyclotomicForms.Section9.ComplexCover

/-!
# §11. The two real embeddings of the relative norm

Every power-basis vector gives integral coordinates for its relative
norm and for its products by the two conjugates of (5 − √5)/2.
-/

namespace CyclotomicForms.Section11.SevenNorm
open scoped ComplexConjugate
noncomputable section

private def constTerm (v : Fin 4 → ℤ) : ℤ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2
private def edge (v : Fin 4 → ℤ) : ℤ := v 0 * v 1 + v 1 * v 2 + v 2 * v 3
private def diag (v : Fin 4 → ℤ) : ℤ := v 0 * v 2 + v 0 * v 3 + v 1 * v 3
private noncomputable def lengthSq (v : Fin 4 → ℤ) (t : ℝ) : ℝ :=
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
private noncomputable def eqAt (x y k : ℤ) (ε : ℕ) (v : Fin 4 → ℤ) (t : ℝ) : Prop :=
  (x:ℝ)^2 + t*x*y + (y:ℝ)^2 = (2-t)^ε*(2+t)^k*lengthSq v t ^ 7

private theorem norm_at {w : ℂ} (hw : IsPrimitiveRoot w 5)
    (he : (x:ℂ)+w*y = (1-w)^ε*(1+w)^k*evalBeta v w ^ 7) :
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
    ← pow_mul, Nat.mul_comm 7 2, pow_mul, beta_sq hw]

def A (x y : ℤ) (r : ℝ) := (x:ℝ)^2 + ((r-1)/2)*x*y + (y:ℝ)^2
def U (r : ℝ) := (3+r)/2
def L (r : ℝ) := (5-r)/2
def gamma (v : Fin 4 → ℤ) (r : ℝ) := lengthSq v ((r-1)/2)
def delta (a b : ℤ) (r : ℝ) := ((a:ℝ)+b*r)/2

theorem pair (hf : SeventhFactor x y k ε v) {r : ℝ} (hr : r^2 = 5) :
    A x y r = L r ^ ε * U r ^ k * gamma v r ^ 7 := by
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
  exact hd

theorem ordinary (v : Fin 4 → ℤ) : ∃ a b : ℤ, ∀ r : ℝ, r^2 = 5 → delta a b r = gamma v r := by
  refine ⟨2*constTerm v-edge v-diag v,edge v-diag v, fun r _ => ?_⟩
  unfold delta gamma lengthSq
  push_cast
  ring

theorem scale_T (v : Fin 4 → ℤ) :
    ∃ a b : ℤ, ∀ r : ℝ, r^2 = 5 → delta a b r = L r * gamma v r := by
  refine ⟨5*constTerm v-5*edge v,-constTerm v+3*edge v-2*diag v, fun r hr => ?_⟩
  unfold delta gamma lengthSq L
  push_cast
  linear_combination (((edge v:ℝ)-diag v)/4) * hr

theorem scale_S (v : Fin 4 → ℤ) :
    ∃ a b : ℤ, ∀ r : ℝ, r^2 = 5 → delta a b r = L (-r) * gamma v r := by
  refine ⟨5*constTerm v-5*diag v,constTerm v+2*edge v-3*diag v, fun r hr => ?_⟩
  unfold delta gamma lengthSq L
  push_cast
  linear_combination (((diag v:ℝ)-edge v)/4) * hr

end
end CyclotomicForms.Section11.SevenNorm
