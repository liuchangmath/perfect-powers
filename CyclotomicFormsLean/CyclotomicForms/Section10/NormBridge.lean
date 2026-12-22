import CyclotomicForms.Section10.FifthDescent
import CyclotomicForms.Section10.Norm
import CyclotomicForms.Section9.ComplexCover
import CyclotomicForms.Section11.ResidueRing

/-! Compute the two relative norms from the actual coefficients of β.
The orientation of the primitive root need not be chosen in advance. -/
namespace CyclotomicForms.Section10
open Section11
open scoped ComplexConjugate

private def constTerm (v : Fin 4 → ℤ) : ℤ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2
private def edge (v : Fin 4 → ℤ) : ℤ := v 0 * v 1 + v 1 * v 2 + v 2 * v 3
private def diag (v : Fin 4 → ℤ) : ℤ := v 0 * v 2 + v 0 * v 3 + v 1 * v 3
def numA (v : Fin 4 → ℤ) : ℤ := 2*constTerm v - edge v - diag v
def numB (v : Fin 4 → ℤ) : ℤ := edge v - diag v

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

variable {x y : ℤ} {ε j k : ℕ} {v : Fin 4 → ℤ}
private noncomputable def eqAt (x y : ℤ) (ε k : ℕ) (v : Fin 4 → ℤ) (t : ℝ) : Prop :=
  (x:ℝ)^2 + t*x*y + (y:ℝ)^2 = (2-t)^ε*(2+t)^k*lengthSq v t ^ 5

private theorem norm_at {w : ℂ} (hw : IsPrimitiveRoot w 5)
    (he : (x:ℂ)+w*y = (1-w)^ε*w^j*(1+w)^k*evalBeta v w ^ 5) :
    eqAt x y ε k v (2*w.re) := by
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
  simp only [norm_mul,norm_pow,h1,one_pow,mul_one,mul_pow]
  rw [← pow_mul, Nat.mul_comm ε 2, pow_mul, hm, ← pow_mul, Nat.mul_comm k 2, pow_mul, hp,
    ← pow_mul, Nat.mul_comm 5 2, pow_mul, beta_sq hw]

theorem FifthFactor.norm_pair (hf : FifthFactor x y j k ε v) :
    A x y = (2-(phi-1))^ε * (2+(phi-1))^k * delta (numA v) (numB v) ^ 5 ∧
    B x y = (2+phi)^ε * (2-phi)^k * delta (numA v) (-(numB v)) ^ 5 := by
  obtain ⟨ζ,hζ,he⟩ := hf
  have e1 := he 0
  have e2 := he 1
  norm_num at e1 e2
  have h1 := norm_at hζ e1
  have h2 := norm_at (hζ.pow_of_coprime 2 (by decide)) e2
  have ha : lengthSq v (phi-1) = delta (numA v) (numB v) := by
    unfold lengthSq delta numA numB phi
    push_cast
    ring
  have hb : lengthSq v (-phi) = delta (numA v) (-numB v) := by
    unfold lengthSq delta numA numB phi
    push_cast
    ring
  have hc : eqAt x y ε k v (phi-1) ∧ eqAt x y ε k v (-phi) := by
    rcases (Section9.fifth_root_sizes hζ).2.2 with ⟨h,h',_⟩|⟨h,h',_⟩
    · rw [h] at h1
      rw [h'] at h2
      exact ⟨h1,h2⟩
    · rw [h] at h1
      rw [h'] at h2
      exact ⟨h2,h1⟩
  unfold eqAt at hc
  rw [ha,hb] at hc
  unfold A B
  constructor
  · exact hc.1
  · simpa only [neg_mul, ← sub_eq_add_neg, sub_neg_eq_add] using hc.2

end CyclotomicForms.Section10
