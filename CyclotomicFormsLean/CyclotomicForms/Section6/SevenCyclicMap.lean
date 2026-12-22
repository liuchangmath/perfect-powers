import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# §6. Recovering the projective coordinates from the Fermat cubic

Two linear identities recover the second-to-third coordinate ratio.
Using the identities directly on both triples avoids any denominator
condition on the rotated triple (N,L,M).
-/

namespace CyclotomicForms.Section6.SevenCyclicMap
variable {K : Type*} [Field K]

def f (u A B C : K) := (-C^2-u*A*B)/(A*C-B^2)
def g (u A B C : K) := (u*A^2+B*C)/(A*C-B^2)

variable {u A B C L M N : K}

theorem norm_eq (hd : A*C ≠ B^2) (h : u*A^3+(1-u)*B^3=C^3) :
    (f u A B C)^3+(g u A B C)^3 = u*(u-1) := by
  have hn := sub_ne_zero.mpr hd
  unfold f g
  rw [div_pow,div_pow,← add_div, div_eq_iff (pow_ne_zero _ hn)]
  linear_combination (C^3+3*u*A*B*C+u^2*A^3-u*B^3)*h

private theorem first (u : K) (hd : A*C ≠ B^2) :
    f u A B C*A+g u A B C*B+C = 0 := by
  unfold f g
  rw [← eq_neg_iff_add_eq_zero,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,
    div_eq_iff (sub_ne_zero.mpr hd)]
  ring

private theorem second (u : K) (hd : A*C ≠ B^2) :
    f u A B C*B+g u A B C*C = u*A := by
  unfold f g
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff (sub_ne_zero.mpr hd)]
  ring

private theorem third (hd : A*C ≠ B^2) (h : u*A^3+(1-u)*B^3=C^3) :
    f u A B C*C+g u A B C*A = (1-u)*B := by
  unfold f g
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff (sub_ne_zero.mpr hd)]
  linear_combination h

private theorem eliminate {F G : K} (h₁ : F*A+G*B+C = 0) (h₂ : F*B+G*C = u*A) :
    (F^2+u*G)*B+(F*G+u)*C = 0 := by
  linear_combination u*h₁+F*h₂

private theorem coefficient_ne {F G : K} (hu : u ≠ 0) (hcu : ∀ r : K, r^3 ≠ u)
    (hc : C ≠ 0) (h : (F^2+u*G)*B+(F*G+u)*C = 0) : F^2+u*G ≠ 0 := by
  intro he
  rw [he,zero_mul,zero_add] at h
  have hg := (mul_eq_zero.mp h).resolve_right hc
  have hF : F^3 = u^2 := by linear_combination F*he-u*hg
  apply hcu (F^2/u)
  rw [div_pow,← pow_mul,show 2*3 = 3*2 by rfl,pow_mul,hF,
    div_eq_iff (pow_ne_zero _ hu)]
  ring

theorem recover (hu : u ≠ 0) (hcu : ∀ r : K, r^3 ≠ u)
    (hc : C ≠ 0) (hd : A*C ≠ B^2) (hd' : L*N ≠ M^2)
    (h' : ((u-1)/u)*L^3 + (1-(u-1)/u)*M^3 = N^3)
    (hf : f u A B C = -u*f ((u-1)/u) L M N)
    (hg : g u A B C = -u*g ((u-1)/u) L M N) : L*C=B*M := by
  have he := eliminate (first u hd) (second u hd)
  have h₁ : f u A B C*N + g u A B C*L + M = 0 := by
    rw [hf,hg]
    have hh : u*(1-(u-1)/u) = 1 := by field_simp; ring
    linear_combination -u*third hd' h' - M*hh
  have h₂ : f u A B C*L + g u A B C*M = u*N := by
    rw [hf,hg]
    linear_combination -u*first ((u-1)/u) hd'
  have he' := eliminate h₁ h₂
  apply mul_left_cancel₀ (coefficient_ne hu hcu hc he)
  linear_combination C*he' - M*he

end CyclotomicForms.Section6.SevenCyclicMap
