import CyclotomicForms.Section6.SevenSymmetry
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-!
# Reduction at three in the seventh cyclotomic field

The inertia degree above three is six, hence three is prime. For a
unit denominator, comparison of the sum of cubes modulo nine yields
coincident residues for the two coordinates of the normalized twist.
-/

namespace CyclotomicForms.Section6.SeptLocalThree
open NumberField SevenSymmetry

local instance : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ

open Ideal in
theorem prime3 : Prime (3 : 𝓞 K) := by
  have ho : orderOf (3 : ZMod 7) = 6 := by
    apply IsPrimitiveRoot.iff_orderOf.mp
    refine (IsPrimitiveRoot.iff (by decide)).mpr ⟨by decide,?_⟩
    intro i hi hl
    interval_cases i <;> decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let p : Ideal ℤ := span {((3:ℕ):ℤ)}
  obtain ⟨⟨P,hP,hL⟩⟩ := p.nonempty_primesOver (S := 𝓞 K)
  have hn : absNorm P = 3^6 := by
    rw [← pow_inertiaDeg 3 P,
      IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd 3 K P (by decide : ¬ 3 ∣ 7),Nat.cast_ofNat,ho]
  have hd : P ∣ span {(3:𝓞 K)} := by
    apply dvd_iff_le.mpr
    apply (span_singleton_le_iff_mem P).mpr
    have hx := (mem_of_liesOver P p (3:ℤ)).mp (by simp [p])
    simpa using hx
  obtain ⟨I,hI⟩ := hd
  have he : absNorm (span {(3:𝓞 K)}) = 3^6 := by
    change absNorm (span {((3:ℕ):𝓞 K)}) = 3^6
    rw [absNorm_span_natCast,RingOfIntegers.rank,IsCyclotomicExtension.Rat.finrank 7 K,
      Nat.totient_prime Nat.prime_seven]
  rw [hI,map_mul,hn] at he
  have hi : I = ⊤ := absNorm_eq_one_iff.mp (by omega)
  rw [hi,Ideal.mul_top] at hI
  apply (span_singleton_prime (by norm_num : (3:𝓞 K) ≠ 0)).mp
  rwa [hI]

private theorem coincident {X Y C : 𝓞 K} (h : X^3+Y^3=7*C^3) (hc : ¬(3:𝓞 K) ∣ C) :
    (3 : 𝓞 K) ∣ X-Y := by
  let S := X+Y
  have hs : (3:𝓞 K) ∣ S-C := by
    apply prime3.dvd_of_dvd_pow (n := 3)
    refine ⟨S*X*Y+2*C^3-S*C*(S-C),?_⟩
    dsimp [S]
    linear_combination h
  obtain ⟨r,hr⟩ := hs
  have hp : (3 : 𝓞 K) ∣ C*(X*Y-C^2) := by
    refine ⟨r*C^2 + 3*r^2*C + 3*r^3 - r*X*Y - C^3,?_⟩
    apply mul_left_cancel₀ prime3.ne_zero
    dsimp [S] at hr
    linear_combination -h + ((X+Y)^2+(X+Y)*(C+3*r)+(C+3*r)^2-3*X*Y)*hr
  obtain ⟨q,hq⟩ := (prime3.dvd_or_dvd hp).resolve_left hc
  apply prime3.dvd_of_dvd_pow (n := 2)
  refine ⟨r*(S+C)-4*q-C^2,?_⟩
  dsimp [S] at hr ⊢
  linear_combination (X+Y+C)*hr - 4*hq

theorem equal_mod_three {A B C d δ : 𝓞 K} (hw : d*δ^3=7)
    (h : A^3+B^3=d*C^3) (hc : ¬(3:𝓞 K) ∣ C) : (3:𝓞 K) ∣ A-B := by
  have hh : (δ*A)^3+(δ*B)^3=7*C^3 := by
    rw [mul_pow,mul_pow,← mul_add,h,← mul_assoc,mul_comm (δ^3),hw]
  have hd := coincident hh hc
  rw [← mul_sub] at hd
  apply (prime3.dvd_or_dvd hd).resolve_left
  intro hδ
  obtain ⟨r,hr⟩ := hδ
  apply prime3.not_isUnit
  apply isUnit_of_dvd_one
  refine ⟨d*r*δ^2-2,?_⟩
  linear_combination -hw + d*δ^2*hr

end CyclotomicForms.Section6.SeptLocalThree
