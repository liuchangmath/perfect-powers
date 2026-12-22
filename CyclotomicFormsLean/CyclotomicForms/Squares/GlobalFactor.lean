import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Square classes of x for y² = x(x+a)(x+b) over a number field of class number one. -/
namespace CyclotomicForms.SquareDescent
open NumberField
section
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Separate a common divisor before extracting a square. -/
theorem factor_square {a b c : R} (ha : a ≠ 0) (hs : IsSquare (a*b))
    (hc : ∀ d : R, d ∣ a → d ∣ b → d ∣ c) :
    ∃ d : R, d ∣ c ∧ ∃ u : Rˣ, ∃ w : R, a = d * ↑u * w^2 := by
  let g := IsBezout.gcd a b
  have hg : g ∣ a := IsBezout.gcd_dvd_left _ _
  have hb : g ∣ b := IsBezout.gcd_dvd_right _ _
  have hgn := ne_zero_of_dvd_ne_zero ha hg
  refine ⟨g,hc _ hg hb,?_⟩
  obtain ⟨r,hr⟩ := hg
  obtain ⟨s,hs'⟩ := hb
  obtain ⟨i,j,hij⟩ := IsBezout.gcd_eq_sum a b
  change i*a+j*b=g at hij
  have hrs : IsCoprime r s := by
    refine ⟨i,j,mul_left_cancel₀ hgn ?_⟩
    rw [hr,hs'] at hij
    linear_combination hij
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp hs
  have hd : g^2 ∣ x^2 := by
    rw [← hx,hr,hs',sq]
    exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)
  obtain ⟨y,hy⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  have he : r*s=y^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hgn)
    rw [hr,hs',hy] at hx
    linear_combination hx
  obtain ⟨w,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hrs he
  exact ⟨u,w,by rw [hr,← hu]; ring⟩

omit [IsDomain R] [IsPrincipalIdealRing R] in
private theorem common {m n : R} (h : IsCoprime m n) (a b d : R)
    (hm : d ∣ m*n) (hp : d ∣ (m+a*n)*(m+b*n)) : d ∣ a*b := by
  have hd : d ∣ m^3 := by
    convert dvd_sub (dvd_mul_of_dvd_right hp m)
      (dvd_mul_of_dvd_left hm ((a+b)*m+a*b*n)) using 1
    ring
  have hd' : d ∣ n^3*(a*b) := by
    convert dvd_sub (dvd_mul_of_dvd_right hp n)
      (dvd_mul_of_dvd_left hm (m+(a+b)*n)) using 1
    ring
  exact ((show IsCoprime (m^3) (n^3) from h.pow).of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_left hd'
end

variable {K : Type*} [Field K] [NumberField K]
local notation "R" => 𝓞 K

theorem integral_square {z : R} (h : IsSquare (z : K)) : IsSquare z := by
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp h
  have he : IsIntegral R (w^2) := hw ▸ isIntegral_algebraMap
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 2) he
  refine (isSquare_iff_exists_sq _).mpr ⟨r,?_⟩
  apply IsFractionRing.injective R K
  rw [map_pow,hr]
  exact hw

variable [IsPrincipalIdealRing (𝓞 K)]

theorem fraction (x : K) : ∃ m n : R, (n:K) ≠ 0 ∧ IsCoprime m n ∧ x*(n:K)=(m:K) :=
  ⟨IsFractionRing.num R x,IsFractionRing.den R x,
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsFractionRing.den R x).property,
    (IsFractionRing.num_den_reduced R x).isCoprime,
    IsFractionRing.num_mul_den_eq_num_iff_eq.mpr rfl⟩

/-- The representative may be chosen as a unit times a divisor of ab. -/
theorem divisor_class {x : K} (a b : R) (hx : x ≠ 0)
    (hs : IsSquare (x*(x+(a:K))*(x+(b:K)))) :
    ∃ d : R, d ∣ a*b ∧ ∃ u : Rˣ, ∃ w : K, x = (d:K) * (↑(u:R):K) * w^2 := by
  obtain ⟨m,n,hn,hc,hx'⟩ := fraction x
  have hz : m*n ≠ 0 := by
    have h₁ : (m:K) * (n:K) ≠ 0 := hx' ▸ mul_ne_zero (mul_ne_zero hx hn) hn
    exact fun h ↦ h₁ (by exact_mod_cast h)
  have he : IsSquare (m*n*((m+a*n)*(m+b*n))) := by
    apply integral_square
    have hh := hs.mul (IsSquare.sq ((n:K)^2))
    convert hh using 1
    simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_add] at hx' ⊢
    rw [← hx']
    ring
  obtain ⟨d,hd,u,w,hw⟩ := factor_square hz he (common hc a b)
  refine ⟨d,hd,u,(w:K)/n,?_⟩
  have hh := congrArg (algebraMap R K) hw
  simp only [map_mul,map_pow] at hh
  rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero 2 hn),sq,← mul_assoc,hx']
  exact hh
end CyclotomicForms.SquareDescent
