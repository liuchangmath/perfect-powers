import CyclotomicForms.Section6.FiveSymmetry
import CyclotomicForms.Section8.AtRoots

/-!
# Real representatives for the unit classes modulo cubes

At the primitive root ξ² the usual unit 1 + ξ² is ξ times the real
unit θ = ξ + ξ⁴. Every fifth root of unity is a cube. The evaluation
ξ ↦ 2 modulo 31 shows that θ itself is not a cube.
-/

namespace CyclotomicForms.Section6.FiveUnitClass
open NumberField FiveSymmetry Section11
noncomputable section

local instance : IsCyclotomicExtension {5} ℚ K := CyclotomicField.isCyclotomicExtension 5 ℚ

def theta : 𝓞 K := primitive.toInteger + primitive.toInteger^4

private theorem sq_root : IsPrimitiveRoot (root^2) 5 := primitive.pow_of_coprime 2 (by decide)

private theorem shift : 1 + sq_root.toInteger = theta * primitive.toInteger := by
  have hh : sq_root.toInteger = primitive.toInteger^2 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow]
    rfl
  rw [hh,theta,add_mul,← pow_succ,primitive.toInteger_isPrimitiveRoot.pow_eq_one,sq,add_comm]

theorem theta_unit : IsUnit theta := by
  obtain ⟨U,hU⟩ := fifth_unit_exists sq_root.toInteger_isPrimitiveRoot
  rw [shift] at hU
  exact isUnit_of_mul_isUnit_left (hU ▸ U.isUnit : IsUnit (theta * primitive.toInteger))

theorem theta_fixed : kappa (theta:K) = (theta:K) := by
  have h : (theta:K) = root + root^4 := by
    rw [theta,RingOfIntegers.coe_eq_algebraMap,map_add,map_pow]
    rfl
  have h4 : kappa (root^4) = root := by rw [← kappa_apply,kappa_kappa]
  rw [h,map_add,kappa_apply,h4,add_comm]

theorem theta_not_cube (x : K) : x^3 ≠ (theta:K) := by
  intro he
  have hi : IsIntegral (𝓞 K) (x^3) := IsIntegrallyClosed.isIntegral_iff.mpr ⟨theta,he.symm⟩
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0<3) hi
  have hh : a^3 = theta := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,map_pow,ha,he]
  have hn : ∀ t : ZMod 31, t^3 ≠ 2+2^4 := by decide +kernel
  have hw : IsPrimitiveRoot (2:ZMod 31) 5 := by
    refine (IsPrimitiveRoot.iff (by decide)).mpr ⟨by decide,?_⟩
    intro i hi hl
    interval_cases i <;> decide
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  obtain ⟨f,hf⟩ := exists_split_evaluation primitive (by decide : 5 ∣ 31-1) hw
  have hm := congrArg f hh
  rw [theta,map_pow,map_add,map_pow,hf] at hm
  exact hn (f a) hm

private theorem unit_factor (u : (𝓞 K)ˣ) :
    ∃ (i : Fin 3) (x : 𝓞 K), (u:𝓞 K) = theta^i.val*x^3 := by
  obtain ⟨U,hU⟩ := fifth_unit_exists sq_root.toInteger_isPrimitiveRoot
  obtain ⟨m,i,hi⟩ := fifth_unit_decomposition sq_root U hU u
  let k := (m % 3).toNat
  let t := m / 3
  have hk : k < 3 := by dsimp [k]; omega
  have hm : U^m = U^k * (U^t)^3 := by
    calc
      _ = U ^ ((k : ℤ) + t * (↑(3 : ℕ) : ℤ)) := by
        congr 1
        dsimp [k,t]
        omega
      _ = _ := by rw [zpow_add,zpow_mul,zpow_natCast,zpow_natCast]
  have hr {w : 𝓞 K} (hw : IsPrimitiveRoot w 5) (j : ℕ) : (w^(j*2))^3 = w^j := by
    rw [← pow_mul,show j*2*3 = j+5*j by omega,pow_add,pow_mul,
      hw.pow_eq_one,one_pow,mul_one]
  let r := primitive.toInteger^(k*2)
  let s := sq_root.toInteger^(i*2)
  have hr' : r^3 = primitive.toInteger^k := hr primitive.toInteger_isPrimitiveRoot k
  have hs' : s^3 = sq_root.toInteger^i := hr sq_root.toInteger_isPrimitiveRoot i
  rw [hm,Units.val_mul,Units.val_pow_eq_pow_val,hU,shift,mul_pow,
    Units.val_pow_eq_pow_val] at hi
  rcases hi with he | he
  · refine ⟨⟨k,hk⟩,r * ↑(U^t) * s,?_⟩
    rw [he,mul_pow,mul_pow,hr',hs']
    simp only [mul_assoc]
  · refine ⟨⟨k,hk⟩,r * ↑(U^t) * (-s),?_⟩
    rw [he,mul_pow,mul_pow,(show Odd 3 by decide).neg_pow,hr',hs']
    simp only [mul_assoc]

theorem factor {a b c d : 𝓞 K} (hd : IsUnit d) (h : a*b=d*c^3) (hab : IsCoprime a b) :
    ∃ (i : Fin 3) (x : 𝓞 K), a = theta^i.val*x^3 := by
  have : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.five_pid K
  have hassoc : Associated (c^3) (a*b) := ⟨hd.unit,by rw [hd.unit_spec,mul_comm,h]⟩
  obtain ⟨v,u,hu⟩ := exists_associated_pow_of_associated_pow_mul hab hassoc
  obtain ⟨i,x,hx⟩ := unit_factor u
  refine ⟨i,x*v,?_⟩
  rw [← hu,hx,mul_pow]
  ring

end
end CyclotomicForms.Section6.FiveUnitClass
