import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Leading coefficients for the inert cases of §6 in UNIFIED.md. -/
namespace CyclotomicForms.SquareDescent

variable {k : Type*} [Field k] {v : k}

def InertRoot (v : k) : Prop :=
  1 + v^2 + v^3 = 0 ∨
  1 + v + v^2 + v^4 + v^5 = 0 ∨
  1 + v + v^4 + v^5 + v^6 = 0 ∨
  1 + v + v^4 + v^5 + v^6 + v^8 + v^9 = 0

theorem not_small (h2 : (2:k) = 0) (h : InertRoot v) : v^4 ≠ v := by
  intro hv
  apply one_ne_zero (α := k)
  rcases h with h|h|h|h
  · linear_combination (1 + v + v^3) * h + (1 + v + v^2) * hv + ((-1)*v^3 + (-1)*v^4 + (-1)*v^5 + (-1)*v^6) * h2
  · linear_combination (1) * h + (1 + v) * hv + ((-1)*v^4 + (-1)*v^5) * h2
  · linear_combination (1 + v + v^3) * h + (v + v^2 + v^4 + v^5) * hv + ((-1)*v + (-1)*v^4 + (-1)*v^5 + (-1)*v^6 + (-1)*v^7 + (-1)*v^8 + (-1)*v^9) * h2
  · linear_combination (1) * h + (1 + v^4 + v^5) * hv + ((-1)*v^4 + (-1)*v^8 + (-1)*v^9) * h2

theorem inert_leading (h2 : (2:k) = 0) (h : InertRoot v) :
    let A := 1 / v
    let B := 1 / v^2
    let c := (A+B)^2 / (A*B)
    A+B ≠ 0 ∧ A+B ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧ c ≠ A*B := by
  have hn := not_small h2 h
  have h0 : v ≠ 0 := by intro hz; apply hn; rw [hz]; ring
  have ht : v+1 ≠ 0 := by
    intro he
    apply hn
    linear_combination (v^3-v^2+v-2)*he + h2
  have hq : v^2+v+1 ≠ 0 := by
    intro he
    apply hn
    linear_combination v*(v-1)*he
  dsimp only
  have hs : 1/v + 1/v^2 = (v+1)/v^2 := by field_simp
  have hp : 1/v * (1/v^2) = 1/v^3 := by field_simp
  rw [hs,hp]
  have hc : ((v+1)/v^2)^2 / (1/v^3) = (v+1)^2/v := by field_simp
  rw [hc]
  refine ⟨div_ne_zero ht (pow_ne_zero 2 h0),?_,div_ne_zero (pow_ne_zero 2 ht) h0,?_,?_⟩
  · intro he
    rw [div_eq_iff (pow_ne_zero 2 h0)] at he
    apply hq
    linear_combination -he + (v+1)*h2
  · intro he
    rw [div_eq_iff h0] at he
    apply hq
    linear_combination he
  · intro he
    field_simp at he
    apply pow_ne_zero 2 hq
    linear_combination he + (v^2+v+1)*h2

end CyclotomicForms.SquareDescent
