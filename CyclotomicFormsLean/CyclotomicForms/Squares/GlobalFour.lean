import CyclotomicForms.Squares.GlobalSupport

namespace CyclotomicForms.SquareDescent
open NumberField

section
variable {R : Type*} [CommRing R] {q u v a b c m n : R}

/-- A unit is a square modulo q². -/
def SquareAt (q u : R) : Prop := ∃ r, q^2 ∣ u-r^2

theorem SquareAt.fraction (hq : IsCoprime q m) (h : q^2 ∣ u*m^2-n^2) : SquareAt q u := by
  obtain ⟨i,j,hij⟩ := (show IsCoprime (q^2) m from hq.pow_left)
  refine ⟨n*j,?_⟩
  have h₁ : q^2 ∣ 1-(m*j)^2 := by
    refine ⟨i*(1+m*j),?_⟩
    linear_combination -(1+m*j)*hij
  convert dvd_add (dvd_mul_of_dvd_right h₁ u) (dvd_mul_of_dvd_left h (j^2)) using 1
  ring

theorem SquareAt.mul {p : R} (hc : IsCoprime p q) (hp : SquareAt p u)
    (hq : SquareAt q u) : SquareAt (p*q) u := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  obtain ⟨i,j,hij⟩ := (show IsCoprime (p^2) (q^2) from hc.pow)
  let r := i*p^2*t+j*q^2*s
  refine ⟨r,?_⟩
  rw [mul_pow]
  apply (show IsCoprime (p^2) (q^2) from hc.pow).mul_dvd
  · have hh : p^2 ∣ s-r := by
      refine ⟨i*(s-t),?_⟩
      unfold r
      linear_combination -s*hij
    convert dvd_add hs (dvd_mul_of_dvd_left hh (s+r)) using 1
    ring
  · have hh : q^2 ∣ t-r := by
      refine ⟨j*(t-s),?_⟩
      unfold r
      linear_combination -t*hij
    convert dvd_add ht (dvd_mul_of_dvd_left hh (t+r)) using 1
    ring

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- For the integral and denominator branches at q one argument works:
if q divides c, it divides c to order at least two. Otherwise c can serve
as denominator in the square congruence. -/
theorem square_at_of_pair (hp : Prime q) (hv : ¬q ∣ v)
    (ha : q^2 ∣ a+1) (hd : q^2 ∣ a-b) (hm : IsCoprime m n)
    (hc : c = u*m^2+a*n^2) (h₁ : IsSquare (c*v))
    (h₂ : IsSquare (u*c*(u*m^2+b*n^2))) : SquareAt q u := by
  by_cases hq : q ∣ c
  · obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp h₁
    have hw' : q ∣ w := hp.dvd_of_dvd_pow (hw ▸ dvd_mul_of_dvd_left hq v : q ∣ w^2)
    have hq' : q^2 ∣ c := (hp.coprime_iff_not_dvd.mpr hv).pow_left.dvd_of_dvd_mul_right
      (hw.symm ▸ pow_dvd_pow_of_dvd hw' 2 : q^2 ∣ c*v)
    have h : q^2 ∣ u*m^2-n^2 := by
      convert dvd_sub hq' (dvd_mul_of_dvd_left ha (n^2)) using 1
      rw [hc]
      ring
    apply SquareAt.fraction _ h
    refine hp.coprime_iff_not_dvd.mpr fun hf ↦ ?_
    have h' : q ∣ n^2 := by
      convert dvd_sub (dvd_mul_of_dvd_right (dvd_pow hf (by decide : 2 ≠ 0)) u)
        ((dvd_pow_self q (by decide : 2 ≠ 0)).trans h) using 1
      ring
    exact hp.not_isUnit (hm.isUnit_of_dvd' hf (hp.dvd_of_dvd_pow h'))
  · obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp h₂
    apply SquareAt.fraction (hp.coprime_iff_not_dvd.mpr hq) (n := w)
    rw [← hw,hc]
    convert dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd (n^2)) (u*(u*m^2+a*n^2)) using 1
    ring
end

variable {K : Type*} [Field K] [NumberField K]
local notation "R" => 𝓞 K
local notation "ι" => algebraMap (𝓞 K) K
variable {a b : 𝓞 K} {x : K}

omit [NumberField K] in
theorem UC.rep (hx : UC x) : ∃ u : Rˣ, ∃ w : K, x = ι (u:R) * w^2 := by
  obtain ⟨u,h⟩ := hx
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp h
  refine ⟨u⁻¹,w,?_⟩
  rw [← hw,mul_left_comm,← map_mul,Units.inv_mul,map_one,mul_one]

variable [IsPrincipalIdealRing (𝓞 K)]

theorem Frame.mod_four (H : Frame a b) (hx : x ≠ 0)
    (hy : IsSquare (x*(x+ι a)*(x+ι b))) {u : Rˣ} {w : K} (he : x = ι (u:R)*w^2)
    {q v : R} (hp : Prime q) (h2 : q ∣ 2) (hv : ¬q ∣ v)
    (hc : IsSquare ((x+ι a)*ι v)) : SquareAt q (u:R) := by
  obtain ⟨m,n,hn,hm,hw⟩ := fraction w
  let c := (u:R)*m^2+a*n^2
  have h4 : q^2 ∣ 4 := by rw [show (4:R) = 2^2 by norm_num]; exact pow_dvd_pow_of_dvd h2 2
  obtain ⟨d,_,hd⟩ := H.diff
  have ec (r : R) : ι ((u:R)*m^2+r*n^2) = (x+ι r)*(ι n)^2 := by
    change w*ι n = ι m at hw
    rw [map_add,map_mul,map_pow,map_mul,map_pow,← hw,he]
    ring
  apply square_at_of_pair hp hv (h4.trans H.plus)
    (h4.trans (show (4:R) ∣ a-b from ⟨d,hd⟩)) hm (show c = _ from rfl)
  · apply integral_square
    change IsSquare (ι (c*v))
    rw [map_mul,show ι c = _ from ec a,mul_right_comm]
    exact hc.mul (IsSquare.sq _)
  · have hn' : ι n ≠ 0 := hn
    have hw' : w ≠ 0 := fun h ↦ hx (by rw [he,h]; simp)
    apply integral_square
    change IsSquare (ι ((u:R)*c*((u:R)*m^2+b*n^2)))
    rw [map_mul,map_mul,show ι c = _ from ec a,ec b]
    convert (hy.div (IsSquare.sq w)).mul (IsSquare.sq ((ι n)^2)) using 1
    rw [he]
    field_simp

end CyclotomicForms.SquareDescent
