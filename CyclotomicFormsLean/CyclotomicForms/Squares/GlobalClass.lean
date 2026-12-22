import CyclotomicForms.Squares.GlobalFactor

namespace CyclotomicForms.SquareDescent
open NumberField
variable {K : Type*} [Field K] [NumberField K]
local notation "R" => 𝓞 K
local notation "ι" => algebraMap (𝓞 K) K
variable {x y z a b : K}

/-- The square class is represented by an integral unit. -/
def UC (x : K) : Prop := ∃ u : (𝓞 K)ˣ, IsSquare (x*ι (u:R))

omit [NumberField K] in
theorem UC.sq (h : IsSquare x) : UC x := ⟨1,by simpa using h⟩

omit [NumberField K] in
theorem UC.unit {r : R} (h : IsUnit r) : UC (ι r) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u,_,rfl⟩

omit [NumberField K] in
theorem UC.mul (h : UC x) (g : UC y) : UC (x*y) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := g
  refine ⟨u*v,?_⟩
  rw [Units.val_mul,map_mul,mul_mul_mul_comm]
  exact hu.mul hv

theorem UC.cancel (h : UC (x*y)) (g : UC x) (hx : x ≠ 0) : UC y := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := g
  refine ⟨u/v,?_⟩
  have hn := (v.isUnit.map ι).ne_zero
  convert hu.div hv using 1
  rw [div_eq_mul_inv,Units.val_mul,map_mul,
    show ι (↑(v⁻¹):R) = (ι (v:R))⁻¹ from
      eq_inv_of_mul_eq_one_right (by rw [← map_mul,Units.mul_inv,map_one])]
  field_simp

theorem UC.unsq (h : UC (x*y^2)) (hy : y ≠ 0) : UC x := by
  rw [mul_comm] at h
  exact h.cancel (.sq (IsSquare.sq _)) (pow_ne_zero 2 hy)

theorem UC.change (h : UC (x*z)) (g : IsSquare (x*y)) (hx : x ≠ 0) : UC (y*z) := by
  have hh := h.mul (UC.sq g)
  rw [show x*z*(x*y) = y*z*x^2 by ring] at hh
  exact hh.unsq hx

def Line (a x : K) : Prop := UC x ∨ UC (x*a)

theorem Line.mul (h : Line a x) (g : Line a y) (ha : a ≠ 0) : Line a (x*y) := by
  rcases h with h|h <;> rcases g with g|g
  · exact .inl (h.mul g)
  · exact .inr (by rw [mul_assoc]; exact h.mul g)
  · exact .inr (by rw [mul_right_comm]; exact h.mul g)
  · have h' := h.mul g
    rw [mul_mul_mul_comm,← sq] at h'
    exact .inl (h'.unsq ha)

theorem Line.flip (h : Line a x) (g : UC (y*a)) (ha : a ≠ 0) : Line a (x*y) :=
  h.mul (.inr g) ha

theorem Line.change (h : Line a (x*z)) (g : IsSquare (x*y)) (hx : x ≠ 0) :
    Line a (y*z) := by
  rcases h with h|h
  · exact .inl (h.change g hx)
  · right
    rw [mul_assoc] at h ⊢
    exact h.change g hx

theorem Line.divisor {p d : R} (hp : Prime p) (hd : d ∣ p) (h : Line a (ι p))
    (ha : a ≠ 0) : Line a (ι d) := by
  rcases hp.irreducible.dvd_iff.mp hd with hu|⟨u,rfl⟩
  · exact .inl (UC.unit hu)
  rw [map_mul]
  exact h.mul (.inl (UC.unit u.isUnit)) ha

variable [IsPrincipalIdealRing (𝓞 K)]

theorem Line.product {p q : R} (ha : a ≠ 0)
    (hp : ∀ d, d ∣ p → Line a (ι d)) (hq : ∀ d, d ∣ q → Line a (ι d)) :
    ∀ d, d ∣ p*q → Line a (ι d) := by
  intro d hd
  obtain ⟨r,s,hr,hs,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rw [map_mul]
  exact (hp _ hr).mul (hq _ hs) ha

theorem Line.pair {p q : R} (hp : Prime p) (hq : Prime q)
    (h : UC (ι p*ι q)) : ∀ d, d ∣ p*q → Line (ι p) (ι d) := by
  have hn := (map_ne_zero_iff ι (IsFractionRing.injective R K)).mpr hp.ne_zero
  apply Line.product hn
  · exact fun _ hd ↦ Line.divisor hp hd (.inr (.sq ⟨_,rfl⟩)) hn
  · rw [mul_comm] at h
    exact fun _ hd ↦ Line.divisor hq hd (.inr h) hn

omit [IsPrincipalIdealRing (𝓞 K)] in
theorem Line.absorb {d : R} (h : Line a (ι d)) (u : Rˣ) (w : K) (ha : a ≠ 0) :
    Line a (ι d * ι (u:R) * w^2) :=
  (h.mul (.inl (.unit u.isUnit)) ha).mul (.inl (.sq (IsSquare.sq w))) ha

/-- Separate the powers of primes over 2, retaining just a divisor of 2. -/
theorem dyadic_divisor {p q : R} (hp : Prime p) (hq : Prime q)
    (h : UC (ι p*ι q)) {d : R} (hd : d ∣ p*q*4) :
    ∃ r : R, r ∣ 2 ∧ Line (ι p) (ι d * ι r) := by
  have hn := (map_ne_zero_iff ι (IsFractionRing.injective R K)).mpr hp.ne_zero
  obtain ⟨s,w,hs,hw,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have hs' := Line.pair hp hq h s hs
  rw [show (4:R)=2*2 by norm_num] at hw
  obtain ⟨r,t,hr,ht,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hw
  -- Split off the common square factor of r and t.
  let g := IsBezout.gcd r t
  obtain ⟨u,hu⟩ := IsBezout.gcd_dvd_left r t
  obtain ⟨v,hv⟩ := IsBezout.gcd_dvd_right r t
  change r=g*u at hu
  change t=g*v at hv
  have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero (by norm_num : (2:R) ≠ 0)
    ((IsBezout.gcd_dvd_left r t).trans hr)
  obtain ⟨i,j,hij⟩ := IsBezout.gcd_eq_sum r t
  change i*r+j*t=g at hij
  have huv : IsCoprime u v := by
    refine ⟨i,j,mul_left_cancel₀ hg ?_⟩
    rw [hu,hv] at hij
    linear_combination hij
  rw [hu] at hr
  rw [hv] at ht
  refine ⟨u*v,huv.mul_dvd (dvd_of_mul_left_dvd hr) (dvd_of_mul_left_dvd ht),?_⟩
  rw [hu,hv,map_mul,map_mul,map_mul,map_mul,map_mul]
  rw [show ι s * (ι g * ι u * (ι g * ι v)) * (ι u * ι v) =
    ι s * (ι g * ι u * ι v)^2 by ring]
  exact hs'.mul (.inl (.sq (IsSquare.sq _))) hn

end CyclotomicForms.SquareDescent
