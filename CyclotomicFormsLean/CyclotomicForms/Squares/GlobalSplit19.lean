import CyclotomicForms.Squares.GlobalWitness
import CyclotomicForms.Squares.FieldOrbit

/-! The two small split rational primes for conductor 19.
The nine conjugates multiply to the prime itself. All intermediate
products below are certified in the integral power basis. -/
noncomputable section
namespace CyclotomicForms.SquareField
open NumberField Ideal

set_option maxHeartbeats 4000000
section
variable {R : Type*} [CommRing R]

private def fac37 (x : R) := x^3-4*x-1
private def fac113 (x : R) := x^2-x-3

private theorem tr1 (t : R) : tracePoly t 1 = t := by
  rfl
private theorem tr2 (t : R) : tracePoly t 2 = t^2 - 2 := by
  simp only [tracePoly]; ring
private theorem tr3 (t : R) : tracePoly t 3 = t^3 - 3*t := by
  simp only [tracePoly]; ring
private theorem tr4 (t : R) : tracePoly t 4 = t^4 - 4*t^2 + 2 := by
  simp only [tracePoly]; ring
private theorem tr5 (t : R) : tracePoly t 5 = t^5 - 5*t^3 + 5*t := by
  simp only [tracePoly]; ring
private theorem tr6 (t : R) : tracePoly t 6 = t^6 - 6*t^4 + 9*t^2 - 2 := by
  simp only [tracePoly]; ring
private theorem tr7 (t : R) : tracePoly t 7 = t^7 - 7*t^5 + 14*t^3 - 7*t := by
  simp only [tracePoly]; ring
private theorem tr8 (t : R) : tracePoly t 8 = t^8 - 8*t^6 + 20*t^4 - 16*t^2 + 2 := by
  simp only [tracePoly]; ring
private theorem tr9 (t : R) : tracePoly t 9 = t^9 - 9*t^7 + 27*t^5 - 30*t^3 + 9*t := by
  simp only [tracePoly]; ring

private theorem product37 (t : R) (ht : t^9 + t^8 - 8*t^7 - 7*t^6 + 21*t^5 + 15*t^4 - 20*t^3 - 10*t^2 + 5*t + 1 = 0) :
    ∏ i ∈ Finset.range 9, fac37 (tracePoly t (i+1)) = 37 := by
  have h1 : ∏ i ∈ Finset.range 1, fac37 (tracePoly t (i+1)) =
      t^3 - 4*t - 1 := by
    rw [Finset.prod_range_succ,Finset.prod_range_zero,tr1,fac37]
    linear_combination (0)*ht
  have h2 : ∏ i ∈ Finset.range 2, fac37 (tracePoly t (i+1)) =
      -t^8 - 2*t^7 + 6*t^6 + 11*t^5 - 9*t^4 - 13*t^3 + 2*t^2 - t := by
    rw [Finset.prod_range_succ,h1,tr2,fac37]
    linear_combination (1)*ht
  have h3 : ∏ i ∈ Finset.range 3, fac37 (tracePoly t (i+1)) =
      t^8 - t^7 - 11*t^6 + 3*t^5 + 32*t^4 - 23*t^2 + t := by
    rw [Finset.prod_range_succ,h2,tr3,fac37]
    linear_combination (-t^8 - t^7 + 8*t^6 + 6*t^5 - 18*t^4 - 8*t^3 + 9*t^2)*ht
  have h4 : ∏ i ∈ Finset.range 4, fac37 (tracePoly t (i+1)) =
      -t^8 + t^7 + 11*t^6 - t^5 - 31*t^4 - 8*t^3 + 25*t^2 + 14*t + 3 := by
    rw [Finset.prod_range_succ,h3,tr4,fac37]
    linear_combination (t^11 - 2*t^10 - 13*t^9 + 19*t^8 + 60*t^7 - 62*t^6 - 115*t^5 + 80*t^4 + 76*t^3 - 32*t^2 - 3)*ht
  have h5 : ∏ i ∈ Finset.range 5, fac37 (tracePoly t (i+1)) =
      2*t^8 - t^7 - 19*t^6 + 3*t^5 + 56*t^4 + 9*t^3 - 53*t^2 - 29*t - 1 := by
    rw [Finset.prod_range_succ,h4,tr5,fac37]
    linear_combination (-t^14 + 2*t^13 + 16*t^12 - 23*t^11 - 100*t^10 + 98*t^9 + 310*t^8 - 184*t^7 - 497*t^6 + 123*t^5 + 380*t^4 + 29*t^3 - 97*t^2 - 35*t - 2)*ht
  have h6 : ∏ i ∈ Finset.range 6, fac37 (tracePoly t (i+1)) =
      2*t^8 + 9*t^7 - 7*t^6 - 60*t^5 - 12*t^4 + 100*t^3 + 38*t^2 - 17*t - 2 := by
    rw [Finset.prod_range_succ,h5,tr6,fac37]
    linear_combination (2*t^17 - 3*t^16 - 36*t^15 + 47*t^14 + 270*t^13 - 293*t^12 - 1095*t^11 + 914*t^10 + 2601*t^9 - 1446*t^8 - 3635*t^7 + 960*t^6 + 2783*t^5 + 14*t^4 - 917*t^3 - 182*t^2 + 31*t + 3)*ht
  have h7 : ∏ i ∈ Finset.range 7, fac37 (tracePoly t (i+1)) =
      -18*t^8 - 36*t^7 + 107*t^6 + 216*t^5 - 150*t^4 - 339*t^3 - 18*t^2 + 70*t + 5 := by
    rw [Finset.prod_range_succ,h6,tr7,fac37]
    linear_combination (2*t^20 + 7*t^19 - 40*t^18 - 139*t^17 + 339*t^16 + 1153*t^15 - 1576*t^14 - 5173*t^13 + 4338*t^12 + 13568*t^11 - 7089*t^10 - 20953*t^9 + 6479*t^8 + 18179*t^7 - 2839*t^6 - 7888*t^5 + 445*t^4 + 1381*t^3 - 56*t^2 - 94*t - 3)*ht
  have h8 : ∏ i ∈ Finset.range 8, fac37 (tracePoly t (i+1)) =
      12*t^8 + 18*t^7 - 87*t^6 - 109*t^5 + 179*t^4 + 177*t^3 - 96*t^2 - 57*t + 13 := by
    rw [Finset.prod_range_succ,h7,tr8,fac37]
    linear_combination (-18*t^23 - 18*t^22 + 413*t^21 + 397*t^20 - 4095*t^19 - 3785*t^18 + 22947*t^17 + 20394*t^16 - 79758*t^15 - 68105*t^14 + 177536*t^13 + 145303*t^12 - 252206*t^11 - 196699*t^10 + 220941*t^9 + 162085*t^8 - 111213*t^7 - 74576*t^6 + 28478*t^5 + 16320*t^4 - 2933*t^3 - 1091*t^2 + 77*t - 18)*ht
  have h9 : ∏ i ∈ Finset.range 9, fac37 (tracePoly t (i+1)) =
      37 := by
    rw [Finset.prod_range_succ,h8,tr9,fac37]
    linear_combination (12*t^26 + 6*t^25 - 321*t^24 - 142*t^23 + 3780*t^22 + 1483*t^21 - 25787*t^20 - 8990*t^19 + 112845*t^18 + 34981*t^17 - 331321*t^16 - 91124*t^15 + 663338*t^14 + 160581*t^13 - 902529*t^12 - 188657*t^11 + 817236*t^10 + 141589*t^9 - 472839*t^8 - 62316*t^7 + 163301*t^6 + 13367*t^5 - 30089*t^4 - 559*t^3 + 2453*t^2 - 161*t - 50)*ht
  exact h9

private theorem product113 (t : R) (ht : t^9 + t^8 - 8*t^7 - 7*t^6 + 21*t^5 + 15*t^4 - 20*t^3 - 10*t^2 + 5*t + 1 = 0) :
    ∏ i ∈ Finset.range 9, fac113 (tracePoly t (i+1)) = 113 := by
  have h1 : ∏ i ∈ Finset.range 1, fac113 (tracePoly t (i+1)) =
      t^2 - t - 3 := by
    rw [Finset.prod_range_succ,Finset.prod_range_zero,tr1,fac113]
    linear_combination (0)*ht
  have h2 : ∏ i ∈ Finset.range 2, fac113 (tracePoly t (i+1)) =
      t^6 - t^5 - 8*t^4 + 5*t^3 + 18*t^2 - 3*t - 9 := by
    rw [Finset.prod_range_succ,h1,tr2,fac113]
    linear_combination (0)*ht
  have h3 : ∏ i ∈ Finset.range 3, fac113 (tracePoly t (i+1)) =
      4*t^8 + 8*t^7 - 31*t^6 - 51*t^5 + 78*t^4 + 90*t^3 - 72*t^2 - 39*t + 22 := by
    rw [Finset.prod_range_succ,h2,tr3,fac113]
    linear_combination (t^3 - 2*t^2 - 4*t + 5)*ht
  have h4 : ∏ i ∈ Finset.range 4, fac113 (tracePoly t (i+1)) =
      -t^8 - 4*t^7 + 18*t^6 + 32*t^5 - 76*t^4 - 73*t^3 + 98*t^2 + 44*t - 30 := by
    rw [Finset.prod_range_succ,h3,tr4,fac113]
    linear_combination (4*t^7 + 4*t^6 - 35*t^5 - 20*t^4 + 86*t^3 + 15*t^2 - 45*t + 8)*ht
  have h5 : ∏ i ∈ Finset.range 5, fac113 (tracePoly t (i+1)) =
      4*t^8 + 14*t^7 - 36*t^6 - 91*t^5 + 112*t^4 + 160*t^3 - 141*t^2 - 77*t + 45 := by
    rw [Finset.prod_range_succ,h4,tr5,fac113]
    linear_combination (-t^9 - 3*t^8 + 23*t^7 + 18*t^6 - 125*t^5 - 24*t^4 + 234*t^3 - 23*t^2 - 130*t + 45)*ht
  have h6 : ∏ i ∈ Finset.range 6, fac113 (tracePoly t (i+1)) =
      6*t^8 + 26*t^7 - 57*t^6 - 154*t^5 + 195*t^4 + 251*t^3 - 240*t^2 - 110*t + 88 := by
    rw [Finset.prod_range_succ,h5,tr6,fac113]
    linear_combination (4*t^11 + 10*t^10 - 62*t^9 - 89*t^8 + 339*t^7 + 253*t^6 - 813*t^5 - 244*t^4 + 864*t^3 + 42*t^2 - 356*t + 47)*ht
  have h7 : ∏ i ∈ Finset.range 7, fac113 (tracePoly t (i+1)) =
      -23*t^8 - 66*t^7 + 207*t^6 + 444*t^5 - 640*t^4 - 856*t^3 + 746*t^2 + 439*t - 237 := by
    rw [Finset.prod_range_succ,h6,tr7,fac113]
    linear_combination (6*t^13 + 20*t^12 - 113*t^11 - 203*t^10 + 768*t^9 + 716*t^8 - 2419*t^7 - 1007*t^6 + 3665*t^5 + 444*t^4 - 2499*t^3 + 36*t^2 + 642*t - 27)*ht
  have h8 : ∏ i ∈ Finset.range 8, fac113 (tracePoly t (i+1)) =
      106*t^8 + 112*t^7 - 831*t^6 - 740*t^5 + 2150*t^4 + 1426*t^3 - 2067*t^2 - 725*t + 538 := by
    rw [Finset.prod_range_succ,h7,tr8,fac113]
    linear_combination (-23*t^15 - 43*t^14 + 434*t^13 + 561*t^12 - 3251*t^11 - 2799*t^10 + 12399*t^9 + 6614*t^8 - 25548*t^7 - 7235*t^6 + 27559*t^5 + 2505*t^4 - 13412*t^3 + 732*t^2 + 1791*t - 301)*ht
  have h9 : ∏ i ∈ Finset.range 9, fac113 (tracePoly t (i+1)) =
      113 := by
    rw [Finset.prod_range_succ,h8,tr9,fac113]
    linear_combination (106*t^17 + 6*t^16 - 1897*t^15 - 69*t^14 + 14127*t^13 + 192*t^12 - 56620*t^11 + 684*t^10 + 131800*t^9 - 5453*t^8 - 179020*t^7 + 13634*t^6 + 134697*t^5 - 16326*t^4 - 49090*t^3 + 9194*t^2 + 5968*t - 1727)*ht
  exact h9

end

local notation "T" => (t 19 (by decide))
local notation "R" => 𝓞 (K 19)
local instance fact19 : Fact (Nat.Prime 19) := ⟨by decide⟩

private theorem by_product (P : Ideal R) [hP : P.IsPrime]
    (g : R → R) (hg : ∀ (e : R ≃+* R) (x : R), e (g x) = g (e x))
    {N : ℕ} (hn : N.Prime) (hm : (N:R) ∈ P)
    (he : ∏ i ∈ Finset.range 9, g (tracePoly T (i+1)) = (N:R)) :
    Submodule.IsPrincipal P := by
  have hinv (i : ℕ) (hi : i ∈ Finset.range 9) :
      Algebra.norm ℤ (g (tracePoly T (i+1))) = Algebra.norm ℤ (g T) := by
    have hc := coprime_of_lt 19 (by omega : 0 < i+1) (by have := Finset.mem_range.mp hi; omega)
    rw [← sigma_trace 19 (by decide) _ hc,← hg,sigma_norm]
  have hnorm : (Algebra.norm ℤ (g T))^9 = (N:ℤ)^9 := by
    calc
      _ = ∏ _ ∈ Finset.range 9, Algebra.norm ℤ (g T) := by rw [Finset.prod_const,Finset.card_range]
      _ = Algebra.norm ℤ (∏ i ∈ Finset.range 9, g (tracePoly T (i+1))) := by
        rw [map_prod]
        exact Finset.prod_congr rfl fun i hi ↦ (hinv i hi).symm
      _ = _ := by rw [he,Algebra.norm_natCast,RingOfIntegers.rank,degree 19 (by decide)]
  have ha : (Algebra.norm ℤ (g T)).natAbs=N := by
    apply Nat.pow_left_injective (by decide : 9 ≠ 0)
    simpa only [Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs hnorm
  rw [← he] at hm
  obtain ⟨i,hi,hx⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
  let x := g (tracePoly T (i+1))
  have hnx : (Algebra.norm ℤ x).natAbs=N := (congrArg Int.natAbs (hinv i hi)).trans ha
  have hnz : x ≠ 0 := by
    intro hz
    rw [show Algebra.norm ℤ x = 0 from Algebra.norm_eq_zero_iff.mpr hz,Int.natAbs_zero] at hnx
    exact hn.ne_zero hnx.symm
  have hpx : Prime x := Ideal.prime_of_irreducible_absNorm_span hnz
    (by rw [absNorm_span_singleton,hnx]; exact (Nat.prime_iff.mp hn).irreducible)
  have hM := ((Ideal.span_singleton_prime hnz).mpr hpx).isMaximal_of_ne_bot
    (mt Ideal.span_singleton_eq_bot.mp hnz)
  rw [← hM.eq_of_le hP.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr hx)]
  infer_instance

theorem principal19 (P : Ideal R) [P.IsPrime] (h : (37:R) ∈ P ∨ (113:R) ∈ P) :
    Submodule.IsPrincipal P := by
  have ht := SquareDescent.relation19 T rfl
  rcases h with h|h
  · apply by_product P fac37 _ (N:=37) (by decide) (by simpa using h)
    · simpa using product37 T ht
    · intro e x; simp [fac37,map_ofNat]
  · apply by_product P fac113 _ (N:=113) (by decide) (by simpa using h)
    · simpa using product113 T ht
    · intro e x; simp [fac113,map_ofNat]

end CyclotomicForms.SquareField
