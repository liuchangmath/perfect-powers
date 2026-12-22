import CyclotomicForms.Section6.SevenSymmetry

/-! Three explicit roots of the cubic of the twisted seventh-form quotient. -/
namespace CyclotomicForms.Sept
open NumberField Section6.SevenSymmetry
noncomputable section

def w : 𝓞 K := primitive.toInteger
def t : 𝓞 K := w + w^6
def alpha (a : 𝓞 K) := -7*(a^2+3*a+4)

theorem w_prim : IsPrimitiveRoot w 7 := primitive.toInteger_isPrimitiveRoot

theorem t_cubic : t^3+t^2-2*t-1 = 0 := by
  have h : 1+w+w^2+w^3+w^4+w^5+w^6 = 0 := by
    simpa [Finset.sum_range_succ] using w_prim.geom_sum_eq_zero (by decide)
  unfold t
  linear_combination (w^12-w^11+3*w^7-2*w^6-w^4+3*w^2-w-1)*h

set_option maxHeartbeats 1200000

theorem roots_sum : alpha t + alpha (t^2-2) + alpha (1-t-t^2) = -98 := by
  unfold alpha
  linear_combination (-14*t)*t_cubic

theorem roots_pair : alpha t * alpha (t^2-2) + alpha (t^2-2) * alpha (1-t-t^2) +
    alpha (1-t-t^2) * alpha t = 2401 := by
  unfold alpha
  linear_combination (49*t^5+49*t^4-98*t^3+294*t^2+686*t-343)*t_cubic

theorem roots_prod : alpha t * alpha (t^2-2) * alpha (1-t-t^2) = -16807 := by
  unfold alpha
  linear_combination (-343*t^7-1372*t^6-1029*t^5+2744*t^4+3087*t^3-6517*t^2-7546*t+5145)*t_cubic

theorem prod_eq (A B : 𝓞 K) :
    (A-alpha t*B^2)*(A-alpha (t^2-2)*B^2)*(A-alpha (1-t-t^2)*B^2) =
      A*(A+49*B^2)^2+16807*B^6 := by
  linear_combination -A^2*B^2*roots_sum + A*B^4*roots_pair - B^6*roots_prod

theorem disc_eq : (alpha t-alpha (t^2-2))*(alpha (t^2-2)-alpha (1-t-t^2))*
    (alpha (1-t-t^2)-alpha t) = (7:𝓞 K)^5 := by
  unfold alpha
  linear_combination (-686*t^8+343*t^7+6860*t^6-2401*t^5-19208*t^4-2401*t^3+
    12691*t^2+21266*t+343)*t_cubic

end
end CyclotomicForms.Sept
