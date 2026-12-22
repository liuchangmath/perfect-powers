import CyclotomicForms.Section6.SevenSymmetry
import CyclotomicForms.Section6.SevenUnit
import CyclotomicForms.Section6.SevenDiagonalReal

/-! Real unit representatives for the descent on the seventh-field cubic.
Powers of ζ can be absorbed in the cube because 3 is coprime to 7. -/
namespace CyclotomicForms.Section6.SeptEnd
open NumberField SevenSymmetry
local notation "R" => 𝓞 K

local instance : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ

private noncomputable abbrev w : R := primitive.toInteger

private theorem hw : IsPrimitiveRoot w 7 := primitive.toInteger_isPrimitiveRoot

private theorem trace_cubic : (w+w^6)^3+(w+w^6)^2-2*(w+w^6)-1 = 0 := by
  have hg : 1+w+w^2+w^3+w^4+w^5+w^6 = 0 := by
    simpa [Finset.sum_range_succ] using hw.geom_sum_eq_zero (by decide)
  linear_combination (w^12-w^11+3*w^7-2*w^6-w^4+3*w^2-w-1)*hg

private theorem trace_fixed : kappa ((w+w^6 : R):K) = ((w+w^6 : R):K) := by
  have h : kappa (root^6) = root := by rw [← kappa_apply,kappa_kappa]
  rw [RingOfIntegers.coe_eq_algebraMap,map_add,map_pow]
  change kappa (root+root^6) = root+root^6
  rw [map_add,kappa_apply,h,add_comm]

/-- Replace 7 by a real unit times a real integral cube. -/
theorem delta : ∃ d δ : R, IsUnit d ∧ d*δ^3=7 ∧
    kappa (d:K)=(d:K) ∧ kappa (δ:K)=(δ:K) := by
  let t := w+w^6
  have ht : t^3+t^2-2*t-1 = 0 := trace_cubic
  have hk : kappa (t:K) = (t:K) := trace_fixed
  refine ⟨t*(t+1), -3+t+2*t^2, ?_, ?_, ?_, ?_⟩
  · apply IsUnit.of_mul_eq_one ((t^2+t-2)*(2-t^2))
    linear_combination (1+2*t-t^2-t^3)*ht
  · linear_combination (7+13*t-19*t^2-14*t^3+12*t^4+8*t^5)*ht
  · simp only [map_mul,map_add,map_one]
    change kappa (t:K) * (kappa (t:K)+1) = (t:K)*((t:K)+1)
    rw [hk]
  · simp only [map_add,map_neg,map_ofNat,map_mul,map_pow]
    change -3+kappa (t:K)+2*kappa (t:K)^2 = -3+(t:K)+2*(t:K)^2
    rw [hk]

private theorem real_u : kappa ((w^3*(1+w) : R):K) = ((w^3*(1+w) : R):K) := by
  have h₃ : kappa (root^3) = root^4 := by
    rw [map_pow,kappa_apply,← pow_mul,show 6*3 = 7*2+4 by decide,
      pow_add,pow_mul,primitive.pow_eq_one,one_pow,one_mul]
  have h₄ : kappa (root^4) = root^3 := by rw [← h₃,kappa_kappa]
  rw [RingOfIntegers.coe_eq_algebraMap,map_mul,map_add,map_pow,map_one]
  change kappa (root^3*(1+root)) = root^3*(1+root)
  rw [mul_add,mul_one,← pow_succ,map_add,h₃,h₄,add_comm]

private theorem real_v :
    kappa ((w^6*(1+w+w^2) : R):K) = ((w^6*(1+w+w^2) : R):K) := by
  have h : w^6*(1+w+w^2) = w+w^6+1 := by
    linear_combination (1+w)*hw.pow_eq_one
  rw [h,RingOfIntegers.coe_eq_algebraMap,map_add,map_one,map_add kappa,map_one]
  exact congrArg (fun x : K ↦ x+1) trace_fixed

private theorem unit_real (u : Rˣ) :
    ∃ e X : R, IsUnit e ∧ kappa (e:K)=(e:K) ∧ (u:R) = e*X^3 := by
  obtain ⟨a,b,g,_,_,hu⟩ := seven_cube_units primitive u
  let e := (w^3*(1+w))^a * (w^6*(1+w+w^2))^b
  let h := w^a * (w^2)^b
  have hh : IsUnit h := ((hw.isUnit (by decide)).pow a).mul
    (((hw.isUnit (by decide)).pow 2).pow b)
  obtain ⟨r,hr⟩ := hh.exists_right_inv
  have he : e = h^3*((1+w)^a*(1+w+w^2)^b) := by
    dsimp [e,h]
    rw [mul_pow,mul_pow,mul_pow (w^a),← pow_mul,← pow_mul,← pow_mul,← pow_mul]
    rw [Nat.mul_comm 3 a,show 6*b = 2*b*3 by omega]
    ring
  have hv : (u:R) = e*(r*g)^3 := by
    rw [he,mul_pow]
    calc
      _ = (h*r)^3 * ((1+w)^a*(1+w+w^2)^b*g^3) := by rw [hr,one_pow,one_mul]; exact hu
      _ = _ := by rw [mul_pow]; ring
  refine ⟨e,r*g,isUnit_of_mul_isUnit_left (hv ▸ u.isUnit : IsUnit (e*(r*g)^3)),?_,hv⟩
  have h1 := real_u
  have h2 := real_v
  rw [RingOfIntegers.coe_eq_algebraMap] at h1 h2
  dsimp only [e]
  rw [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow,map_pow,map_mul kappa,
    map_pow kappa,map_pow kappa,h1,h2]

theorem factor {a b c d : R} (hd : IsUnit d) (h : a*b=d*c^3) (hab : IsCoprime a b) :
    ∃ e X : R, IsUnit e ∧ kappa (e:K)=(e:K) ∧ a=e*X^3 := by
  have : IsPrincipalIdealRing R := classNumber_eq_one_iff.mp (classNumber_seven K)
  have hassoc : Associated (c^3) (a*b) := ⟨hd.unit,by rw [hd.unit_spec,mul_comm,h]⟩
  obtain ⟨v,u,hu⟩ := exists_associated_pow_of_associated_pow_mul hab hassoc
  obtain ⟨e,g,he,hk,hg⟩ := unit_real u
  refine ⟨e,g*v,he,hk,?_⟩
  rw [← hu,hg,mul_pow]
  ring

theorem cube_injective {a b : K} (h : a^3=b^3) : a=b := by
  by_cases hb : b = 0
  · rw [hb,zero_pow (by decide : 3 ≠ 0)] at h
    exact (eq_zero_of_pow_eq_zero h).trans hb.symm
  exact (div_eq_one_iff_eq hb).mp (seven_cube_one primitive
    (by rw [div_pow,h,div_self (pow_ne_zero 3 hb)] : (a/b)^3 = 1))

theorem decrease (C : R) (hC : C ≠ 0) (Z : R) (hZ : Z ≠ 0) (h : 3 * Z ∣ C) :
    (Algebra.norm ℤ Z).natAbs < (Algebra.norm ℤ C).natAbs := by
  have norm3 : Algebra.norm ℤ (3 : R) = 729 := by
    change Algebra.norm ℤ ((3:ℕ) : R) = 729
    rw [Algebra.norm_natCast,RingOfIntegers.rank,
      IsCyclotomicExtension.Rat.finrank 7 K,Nat.totient_prime Nat.prime_seven]
    norm_num
  have hn : 0 < (Algebra.norm ℤ C).natAbs :=
    Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hC)
  have hz : 0 < (Algebra.norm ℤ Z).natAbs :=
    Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hZ)
  have hd := Int.natAbs_dvd_natAbs.mpr (map_dvd (Algebra.norm ℤ) h)
  rw [map_mul,norm3,Int.natAbs_mul] at hd
  have hl := Nat.le_of_dvd hn hd
  change 729 * (Algebra.norm ℤ Z).natAbs ≤ (Algebra.norm ℤ C).natAbs at hl
  omega

end CyclotomicForms.Section6.SeptEnd
