import CyclotomicForms.Squares.GlobalCoefficients
import CyclotomicForms.Squares.FieldMinpoly

/-!
Explicit witnesses in the power basis. The inverse and quotient polynomials
are checked in the integral ring using only its defining relation.
-/
noncomputable section
namespace CyclotomicForms.SquareDescent
open NumberField Polynomial

set_option maxHeartbeats 4000000
variable {K : Type*} [Field K]

def alpha7 {R : Type*} [CommRing R] (t : R) : R := -t^2 + 1
def beta7 {R : Type*} [CommRing R] (t : R) : R := t^2 + t - 2

theorem relation7 (t : 𝓞 (SquareField.K 7)) (he : t = SquareField.t 7 (by decide)) :
    t^3 + t^2 - 2*t - 1 = 0 := by
  have ht := minpoly.aeval ℤ t
  rw [show minpoly ℤ t = _ from he.symm ▸ SquareField.minpoly_seven] at ht
  simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,aeval_X] using ht

theorem coeff7 (t : 𝓞 K) (ht : t^3 + t^2 - 2*t - 1 = 0) :
    Coeffs t (t^2 - 2) (alpha7 t) (beta7 t) := by
  unfold alpha7 beta7
  refine ⟨?_,?_,?_,?_,?_,?_,⟨-t^2 - t + 1,?_,?_⟩,?_⟩
  · linear_combination (t^2 + t - 1)*ht
  · linear_combination (t^3 + t^2 - 2*t + 1)*ht
  · intro σ
    have h := congrArg σ ht
    simp only [map_pow,map_sub,map_add,map_mul,map_one,map_ofNat,map_zero] at h
    by_contra! hn
    have hz := sub_nonneg.mpr hn
    have hp : 0 < (σ t-2)^3 + 7*(σ t-2)^2 + 14*(σ t-2) + 7 := by positivity
    exact hp.ne' (by linear_combination h)
  · exact IsUnit.of_mul_eq_one (-2*t^2 - 4*t - 1) (by linear_combination (4*t + 4)*ht)
  · exact IsUnit.of_mul_eq_one (-2*t^2 + 2*t + 1) (by linear_combination (-4*t + 4)*ht)
  · exact IsUnit.of_mul_eq_one (t^2 + 2*t) (by linear_combination (1)*ht)
  · exact IsUnit.of_mul_eq_one (-t^2 + 1) (by linear_combination (t)*ht)
  · linear_combination (t^2 - t - 2)*ht
  · have hu : IsUnit (-t - 1) :=
      IsUnit.of_mul_eq_one (t^2 - 2) (by linear_combination (-1)*ht)
    convert associated_mul_unit_right (2-t) _ hu using 1
    ring

def alpha11 {R : Type*} [CommRing R] (t : R) : R := -t^4 + 3*t^2 - 1
def beta11 {R : Type*} [CommRing R] (t : R) : R := -t^4 - t^3 + 4*t^2 + 3*t - 3

theorem relation11 (t : 𝓞 (SquareField.K 11)) (he : t = SquareField.t 11 (by decide)) :
    t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1 = 0 := by
  have ht := minpoly.aeval ℤ t
  rw [show minpoly ℤ t = _ from he.symm ▸ SquareField.minpoly_eleven] at ht
  simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,aeval_X] using ht

theorem coeff11 (t : 𝓞 K) (ht : t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1 = 0) :
    Coeffs t (t^2 - 2) (alpha11 t) (beta11 t) := by
  unfold alpha11 beta11
  refine ⟨?_,?_,?_,?_,?_,?_,⟨-t^4 - t^3 + 3*t^2 + 2*t - 1,?_,?_⟩,?_⟩
  · linear_combination (t^4 + t^3 - 3*t^2 - 2*t + 1)*ht
  · linear_combination (t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t - 1)*ht
  · intro σ
    have h := congrArg σ ht
    simp only [map_pow,map_sub,map_add,map_mul,map_one,map_ofNat,map_zero] at h
    by_contra! hn
    have hz := sub_nonneg.mpr hn
    have hp : 0 < (σ t-2)^5 + 11*(σ t-2)^4 + 44*(σ t-2)^3 + 77*(σ t-2)^2 + 55*(σ t-2) + 11 := by positivity
    exact hp.ne' (by linear_combination h)
  · exact IsUnit.of_mul_eq_one (-2*t^4 - 4*t^3 + 2*t^2 + 4*t - 1) (by linear_combination (4*t^3 + 4*t^2 - 4*t)*ht)
  · exact IsUnit.of_mul_eq_one (-2*t^4 + 2*t^3 + 4*t^2 - 2*t - 1) (by linear_combination (4*t^3 - 4*t^2 - 8*t + 4)*ht)
  · exact IsUnit.of_mul_eq_one (2*t^3 + 3*t^2 - 2*t - 1) (by linear_combination (-4*t^2 - 4*t + 3)*ht)
  · exact IsUnit.of_mul_eq_one (-t^4 + 3*t^2 - 1) (by linear_combination (t^3 - 2*t)*ht)
  · linear_combination (t^4 - t^3 - 4*t^2 + 3*t + 2)*ht
  · have hu : IsUnit (-t - 1) :=
      IsUnit.of_mul_eq_one (-t^4 + 4*t^2 - t - 2) (by linear_combination (1)*ht)
    convert associated_mul_unit_right (2-t) _ hu using 1
    ring

def alpha13 {R : Type*} [CommRing R] (t : R) : R := -t^5 + 4*t^3 - 3*t
def beta13 {R : Type*} [CommRing R] (t : R) : R := t^5 + t^4 - 5*t^3 - 4*t^2 + 6*t + 3

theorem relation13 (t : 𝓞 (SquareField.K 13)) (he : t = SquareField.t 13 (by decide)) :
    t^6 + t^5 - 5*t^4 - 4*t^3 + 6*t^2 + 3*t - 1 = 0 := by
  have ht := minpoly.aeval ℤ t
  rw [show minpoly ℤ t = _ from he.symm ▸ SquareField.minpoly_thirteen] at ht
  simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,aeval_X] using ht

theorem coeff13 (t : 𝓞 K) (ht : t^6 + t^5 - 5*t^4 - 4*t^3 + 6*t^2 + 3*t - 1 = 0) :
    Coeffs t (t^2 - 2) (alpha13 t) (beta13 t) := by
  unfold alpha13 beta13
  refine ⟨?_,?_,?_,?_,?_,?_,⟨-t^5 - t^4 + 4*t^3 + 3*t^2 - 3*t - 1,?_,?_⟩,?_⟩
  · linear_combination (t^5 + t^4 - 4*t^3 - 3*t^2 + 3*t + 1)*ht
  · linear_combination (t^6 + t^5 - 5*t^4 - 4*t^3 + 6*t^2 + 3*t + 1)*ht
  · intro σ
    have h := congrArg σ ht
    simp only [map_pow,map_sub,map_add,map_mul,map_one,map_ofNat,map_zero] at h
    by_contra! hn
    have hz := sub_nonneg.mpr hn
    have hp : 0 < (σ t-2)^6 + 13*(σ t-2)^5 + 65*(σ t-2)^4 + 156*(σ t-2)^3 + 182*(σ t-2)^2 + 91*(σ t-2) + 13 := by positivity
    exact hp.ne' (by linear_combination h)
  · exact IsUnit.of_mul_eq_one (-2*t^5 - 4*t^4 + 4*t^3 + 8*t^2 - 2*t - 3) (by linear_combination (4*t^4 + 4*t^3 - 8*t^2 - 4*t + 4)*ht)
  · exact IsUnit.of_mul_eq_one (2*t^5 - 2*t^4 - 6*t^3 + 4*t^2 + 4*t - 1) (by linear_combination (4*t^4 - 4*t^3 - 12*t^2 + 8*t + 8)*ht)
  · exact IsUnit.of_mul_eq_one (t^5 + 2*t^4 - 2*t^3 - 3*t^2 + 2*t) (by linear_combination (t^3 - 3*t + 1)*ht)
  · exact IsUnit.of_mul_eq_one (-t^5 + 4*t^3 - 3*t) (by linear_combination (t^4 - 3*t^2 + 1)*ht)
  · linear_combination (t^5 - t^4 - 5*t^3 + 4*t^2 + 5*t - 2)*ht
  · have hu : IsUnit (-t - 1) :=
      IsUnit.of_mul_eq_one (t^5 - 5*t^3 + t^2 + 5*t - 2) (by linear_combination (-1)*ht)
    convert associated_mul_unit_right (2-t) _ hu using 1
    ring

def alpha17 {R : Type*} [CommRing R] (t : R) : R := -t^7 + 6*t^5 - 10*t^3 + 4*t
def beta17 {R : Type*} [CommRing R] (t : R) : R := t^7 + t^6 - 6*t^5 - 6*t^4 + 9*t^3 + 9*t^2 - t - 1

theorem relation17 (t : 𝓞 (SquareField.K 17)) (he : t = SquareField.t 17 (by decide)) :
    t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0 := by
  have ht := minpoly.aeval ℤ t
  rw [show minpoly ℤ t = _ from he.symm ▸ SquareField.minpoly_seventeen] at ht
  simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,aeval_X] using ht

theorem coeff17 (t : 𝓞 K) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0) :
    Coeffs t (t^3 - 3*t) (alpha17 t) (beta17 t) := by
  unfold alpha17 beta17
  refine ⟨?_,?_,?_,?_,?_,?_,⟨t + 1,?_,?_⟩,?_⟩
  · linear_combination (t^7 + t^6 - 6*t^5 - 5*t^4 + 10*t^3 + 6*t^2 - 4*t - 1)*ht
  · linear_combination (t^9 + t^8 - 8*t^7 - 7*t^6 + 21*t^5 + 15*t^4 - 20*t^3 - 10*t^2 + 5*t + 1)*ht
  · intro σ
    have h := congrArg σ ht
    simp only [map_pow,map_sub,map_add,map_mul,map_one,map_ofNat,map_zero] at h
    by_contra! hn
    have hz := sub_nonneg.mpr hn
    have hp : 0 < (σ t-2)^8 + 17*(σ t-2)^7 + 119*(σ t-2)^6 + 442*(σ t-2)^5 + 935*(σ t-2)^4 + 1122*(σ t-2)^3 + 714*(σ t-2)^2 + 204*(σ t-2) + 17 := by positivity
    exact hp.ne' (by linear_combination h)
  · exact IsUnit.of_mul_eq_one (-2*t^7 - 4*t^6 + 8*t^5 + 16*t^4 - 8*t^3 - 16*t^2 + 1) (by linear_combination (4*t^6 + 4*t^5 - 16*t^4 - 12*t^3 + 16*t^2 + 8*t)*ht)
  · exact IsUnit.of_mul_eq_one (10*t^7 - 2*t^6 - 68*t^5 + 20*t^4 + 126*t^3 - 46*t^2 - 42*t + 7) (by linear_combination (20*t^6 - 4*t^5 - 116*t^4 + 16*t^3 + 160*t^2 - 4*t - 8)*ht)
  · exact IsUnit.of_mul_eq_one (t^6 - 7*t^4 + 14*t^2 - 7) (by linear_combination (t^4 - t^3 - 5*t^2 + 3*t + 6)*ht)
  · exact IsUnit.of_mul_eq_one (t^7 - 7*t^5 + t^4 + 14*t^3 - 4*t^2 - 6*t + 2) (by linear_combination (1)*ht)
  · ring
  · have hu : IsUnit (-t^2 - 2*t) :=
      IsUnit.of_mul_eq_one (t^6 - t^5 - 5*t^4 + 4*t^3 + 7*t^2 - 4*t - 2) (by linear_combination (-1)*ht)
    convert associated_mul_unit_right (2-t) _ hu using 1
    ring

def alpha19 {R : Type*} [CommRing R] (t : R) : R := -t^8 + 7*t^6 - 15*t^4 + 10*t^2 - 1
def beta19 {R : Type*} [CommRing R] (t : R) : R := -t^8 - t^7 + 8*t^6 + 7*t^5 - 21*t^4 - 15*t^3 + 20*t^2 + 10*t - 5

theorem relation19 (t : 𝓞 (SquareField.K 19)) (he : t = SquareField.t 19 (by decide)) :
    t^9 + t^8 - 8*t^7 - 7*t^6 + 21*t^5 + 15*t^4 - 20*t^3 - 10*t^2 + 5*t + 1 = 0 := by
  have ht := minpoly.aeval ℤ t
  rw [show minpoly ℤ t = _ from he.symm ▸ SquareField.minpoly_nineteen] at ht
  simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,aeval_X] using ht

theorem coeff19 (t : 𝓞 K) (ht : t^9 + t^8 - 8*t^7 - 7*t^6 + 21*t^5 + 15*t^4 - 20*t^3 - 10*t^2 + 5*t + 1 = 0) :
    Coeffs t (t^2 - 2) (alpha19 t) (beta19 t) := by
  unfold alpha19 beta19
  refine ⟨?_,?_,?_,?_,?_,?_,⟨-t^8 - t^7 + 7*t^6 + 6*t^5 - 15*t^4 - 10*t^3 + 10*t^2 + 4*t - 1,?_,?_⟩,?_⟩
  · linear_combination (t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1)*ht
  · linear_combination (t^9 + t^8 - 8*t^7 - 7*t^6 + 21*t^5 + 15*t^4 - 20*t^3 - 10*t^2 + 5*t - 1)*ht
  · intro σ
    have h := congrArg σ ht
    simp only [map_pow,map_sub,map_add,map_mul,map_one,map_ofNat,map_zero] at h
    by_contra! hn
    have hz := sub_nonneg.mpr hn
    have hp : 0 < (σ t-2)^9 + 19*(σ t-2)^8 + 152*(σ t-2)^7 + 665*(σ t-2)^6 + 1729*(σ t-2)^5 + 2717*(σ t-2)^4 + 2508*(σ t-2)^3 + 1254*(σ t-2)^2 + 285*(σ t-2) + 19 := by positivity
    exact hp.ne' (by linear_combination h)
  · exact IsUnit.of_mul_eq_one (-2*t^8 - 4*t^7 + 10*t^6 + 20*t^5 - 14*t^4 - 28*t^3 + 4*t^2 + 8*t - 1) (by linear_combination (4*t^7 + 4*t^6 - 20*t^5 - 16*t^4 + 28*t^3 + 16*t^2 - 8*t)*ht)
  · exact IsUnit.of_mul_eq_one (-2*t^8 + 2*t^7 + 12*t^6 - 10*t^5 - 22*t^4 + 14*t^3 + 12*t^2 - 4*t - 1) (by linear_combination (4*t^7 - 4*t^6 - 24*t^5 + 20*t^4 + 44*t^3 - 28*t^2 - 24*t + 8)*ht)
  · exact IsUnit.of_mul_eq_one (t^8 + 2*t^7 - 5*t^6 - 9*t^5 + 8*t^4 + 10*t^3 - 4*t^2) (by linear_combination (-2*t^7 - 3*t^6 + 10*t^5 + 12*t^4 - 15*t^3 - 11*t^2 + 5*t - 1)*ht)
  · exact IsUnit.of_mul_eq_one (-t^8 + 7*t^6 - 15*t^4 + 10*t^2 - 1) (by linear_combination (t^7 - 6*t^5 + 10*t^3 - 4*t)*ht)
  · linear_combination (t^8 - t^7 - 8*t^6 + 7*t^5 + 20*t^4 - 14*t^3 - 16*t^2 + 7*t + 2)*ht
  · have hu : IsUnit (-t - 1) :=
      IsUnit.of_mul_eq_one (t^8 - 8*t^6 + t^5 + 20*t^4 - 5*t^3 - 15*t^2 + 5*t) (by linear_combination (-1)*ht)
    convert associated_mul_unit_right (2-t) _ hu using 1
    ring

end CyclotomicForms.SquareDescent
