import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Lower bounds on residue degrees by explicit Frobenius remainders.
For each smaller positive exponent, a Bézout identity excludes fixed
points of that Frobenius iterate among the roots of the reduced polynomial. -/
namespace CyclotomicForms.SquareDescent.Dyadic
variable {k : Type*} [Field k] {v : k}
set_option maxHeartbeats 1300000

theorem deg_seven (h2 : (2:k)=0) (hf : 1+v^2+v^3=0)
    (j : ℕ) (hj : 0<j) (hv : v^(2^j)=v) : 3 ≤ j := by
  by_contra! hj'
  apply one_ne_zero (α := k)
  have h2r : v^4=1+v+v^2 := by
    rw [show v^4=(v^2)^2 by ring]
    linear_combination (1+v)*hf + (-1-v-v^2-v^3)*h2
  interval_cases j
  · norm_num at hv
    linear_combination (1)*hf + (v)*hv + (-v^3)*h2
  · norm_num at hv
    rw [h2r] at hv
    linear_combination (v)*hf + (1+v+v^2)*hv + (-v-v^2-v^3-v^4)*h2

theorem deg_eleven (h2 : (2:k)=0) (hf : 1+v+v^2+v^4+v^5=0)
    (j : ℕ) (hj : 0<j) (hv : v^(2^j)=v) : 5 ≤ j := by
  by_contra! hj'
  apply one_ne_zero (α := k)
  have h3r : v^8=v+v^3 := by
    rw [show v^8=(v^4)^2 by ring]
    linear_combination (v+v^2+v^3)*hf + (-v-v^2-2*v^3-v^4-v^5-v^6-v^7)*h2
  have h4r : v^16=1+v^2+v^3+v^4 := by
    rw [show v^16=(v^8)^2 by ring,h3r]
    linear_combination (1+v)*hf + (-1-v-v^2-v^3-v^5)*h2
  interval_cases j
  · norm_num at hv
    linear_combination (1)*hf + (1+v^3)*hv + (-v^2-v^5)*h2
  · norm_num at hv
    linear_combination (1)*hf + (1+v)*hv + (-v^4-v^5)*h2
  · norm_num at hv
    rw [h3r] at hv
    linear_combination (1+v)*hf + (1+v+v^3)*hv + (-v-v^2-v^3-v^4-v^5-v^6)*h2
  · norm_num at hv
    rw [h4r] at hv
    linear_combination (1+v+v^2)*hf + (v^2+v^3)*hv + (-v-2*v^2-v^3-v^4-2*v^5-2*v^6-v^7)*h2

theorem deg_thirteen (h2 : (2:k)=0) (hf : 1+v+v^4+v^5+v^6=0)
    (j : ℕ) (hj : 0<j) (hv : v^(2^j)=v) : 6 ≤ j := by
  by_contra! hj'
  apply one_ne_zero (α := k)
  have h3r : v^8=v+v^3+v^5 := by
    rw [show v^8=(v^4)^2 by ring]
    linear_combination (v+v^2)*hf + (-v-v^2-v^3-v^5-v^6-v^7)*h2
  have h4r : v^16=v+v^3 := by
    rw [show v^16=(v^8)^2 by ring,h3r]
    linear_combination (v+v^3+v^4)*hf + (-v-v^3-v^5+v^6-v^7-v^9)*h2
  have h5r : v^32=1+v+v^2+v^4+v^5 := by
    rw [show v^32=(v^16)^2 by ring,h4r]
    linear_combination (1)*hf + (-1-v-v^5)*h2
  interval_cases j
  · norm_num at hv
    linear_combination (1)*hf + (1+v+v^2+v^4)*hv + (-v^4-v^6)*h2
  · norm_num at hv
    linear_combination (1+v+v^3)*hf + (v+v^2+v^4+v^5)*hv + (-v-v^4-v^5-v^6-v^7-v^8-v^9)*h2
  · norm_num at hv
    rw [h3r] at hv
    linear_combination (1+v+v^2+v^3+v^4)*hf + (v+v^2+v^5)*hv + (-v-v^2-v^3-2*v^4-2*v^5-2*v^6-2*v^7-2*v^8-v^9-v^10)*h2
  · norm_num at hv
    rw [h4r] at hv
    linear_combination (1+v+v^2)*hf + (1+v+v^3+v^5)*hv + (-v-v^2-v^3-v^4-v^5-2*v^6-v^7-v^8)*h2
  · norm_num at hv
    rw [h5r] at hv
    linear_combination (1+v+v^2+v^3+v^4)*hf + (v^4+v^5)*hv + (-v-v^2-v^3-2*v^4-2*v^5-2*v^6-2*v^7-2*v^8-2*v^9-v^10)*h2

theorem deg_seventeen (h2 : (2:k)=0) (hf : 1+v^4+v^6+v^7+v^8=0)
    (j : ℕ) (hj : 0<j) (hv : v^(2^j)=v) : 4 ≤ j := by
  by_contra! hj'
  apply one_ne_zero (α := k)
  have h3r : v^8=1+v^4+v^6+v^7 := by
    rw [show v^8=(v^4)^2 by ring]
    linear_combination (1)*hf + (-1-v^4-v^6-v^7)*h2
  interval_cases j
  · norm_num at hv
    linear_combination (1)*hf + (v^3+v^4+v^6)*hv + (-v^6-v^8)*h2
  · norm_num at hv
    linear_combination (1+v+v^3)*hf + (1+v^2+v^4+v^6+v^7)*hv + (-v^4-v^6-v^7-v^8-v^9-v^10-v^11)*h2
  · norm_num at hv
    rw [h3r] at hv
    linear_combination (v^4+v^5)*hf + (1+v+v^2+v^3+v^4+v^5+v^6)*hv + (-v^4-v^5-v^6-v^7-2*v^8-2*v^9-2*v^10-2*v^11-2*v^12-v^13)*h2

theorem deg_nineteen (h2 : (2:k)=0) (hf : 1+v+v^4+v^5+v^6+v^8+v^9=0)
    (j : ℕ) (hj : 0<j) (hv : v^(2^j)=v) : 9 ≤ j := by
  by_contra! hj'
  apply one_ne_zero (α := k)
  have h4r : v^16=v+v^3 := by
    rw [show v^16=(v^8)^2 by ring]
    linear_combination (v+v^2+v^5+v^6+v^7)*hf + (-v-v^2-v^3-v^5-2*v^6-2*v^7-v^8-v^9-2*v^10-2*v^11-v^12-v^13-v^14-v^15)*h2
  have h5r : v^32=v^2+v^6 := by
    rw [show v^32=(v^16)^2 by ring,h4r]
    linear_combination (v^4)*h2
  have h6r : v^64=v+v^5+v^7 := by
    rw [show v^64=(v^32)^2 by ring,h5r]
    linear_combination (v+v^2+v^3)*hf + (-v-v^2-v^3-v^5-v^6-2*v^7-v^9-v^10-v^11)*h2
  have h7r : v^128=v+v^3+v^5 := by
    rw [show v^128=(v^64)^2 by ring,h6r]
    linear_combination (v+v^3+v^4+v^5)*hf + (-v-v^3-v^4-2*v^5-v^7-2*v^9-v^10-v^11-v^13)*h2
  have h8r : v^256=1+v^4+v^6+v^7+v^8 := by
    rw [show v^256=(v^128)^2 by ring,h7r]
    linear_combination (1+v)*hf + (-1-v-v^5-v^7-v^9)*h2
  interval_cases j
  · norm_num at hv
    linear_combination (1)*hf + (1+v+v^2+v^4+v^7)*hv + (-v^4-v^6-v^9)*h2
  · norm_num at hv
    linear_combination (1)*hf + (1+v^4+v^5)*hv + (-v^4-v^8-v^9)*h2
  · norm_num at hv
    linear_combination (1+v+v^2+v^5+v^7)*hf + (v^2+v^3+v^4+v^6+v^7+v^8)*hv + (-v-v^2-v^5-2*v^6-v^7-v^8-v^9-2*v^10-2*v^11-v^12-v^13-v^14-v^15-v^16)*h2
  · norm_num at hv
    rw [h4r] at hv
    linear_combination (1+v+v^2)*hf + (1+v+v^3+v^8)*hv + (-v-v^2-v^3-v^4-v^5-2*v^6-v^7-v^8-v^9-v^10-v^11)*h2
  · norm_num at hv
    rw [h5r] at hv
    linear_combination (1+v+v^3+v^5)*hf + (v+v^4+v^6+v^7+v^8)*hv + (-v-v^3-v^4-v^5-2*v^6-v^7-v^8-2*v^9-2*v^10-v^11-v^12-v^13-v^14)*h2
  · norm_num at hv
    rw [h6r] at hv
    linear_combination (1+v+v^2+v^3+v^5)*hf + (1+v^3+v^6+v^7)*hv + (-v-v^2-v^3-v^4-2*v^5-2*v^6-2*v^7-2*v^8-2*v^9-2*v^10-2*v^11-v^12-v^13-v^14)*h2
  · norm_num at hv
    rw [h7r] at hv
    linear_combination (1+v+v^2)*hf + (1+v+v^2+v^4+v^6)*hv + (-v-v^2-v^3-v^4-2*v^5-2*v^6-2*v^7-v^8-2*v^9-v^10-v^11)*h2
  · norm_num at hv
    rw [h8r] at hv
    linear_combination (v+v^2+v^3+v^6+v^7)*hf + (1+v^5+v^6+v^7+v^8)*hv + (-v^2-v^3-v^4-v^5-2*v^6-3*v^7-2*v^8-v^9-2*v^10-3*v^11-3*v^12-2*v^13-2*v^14-2*v^15-v^16)*h2

end CyclotomicForms.SquareDescent.Dyadic
