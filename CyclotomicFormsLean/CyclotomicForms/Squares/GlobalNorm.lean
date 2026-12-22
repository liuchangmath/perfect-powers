import CyclotomicForms.Squares.GlobalCoefficients
import CyclotomicForms.Squares.FieldOrbit
import CyclotomicForms.Section3.RealNorm23

/-! Transfer a square ideal from the full cyclotomic field to its real subfield.
Only the real ring of integers needs to be principal. -/
namespace CyclotomicForms.SquareField
open NumberField NumberField.IsCMField

variable {p : ℕ} [NeZero p] {m n z : ℤ} {ε : ℕ}

private theorem norm_identity (hp : 2 < p) [IsCMField (L p)] {a : 𝓞 (L p)}
    (ha : a * (1-(primitive p).toInteger)^ε =
      (m:𝓞 (L p)) + n*(primitive p).toInteger) :
    Algebra.intNorm (𝓞 (K p)) (𝓞 (L p)) a * (2-t p hp)^ε =
      (m:𝓞 (K p))^2 + t p hp*m*n + n^2 := by
  let g := algebraMap (𝓞 (L p)) (L p)
  have h : (a:L p)*(1-root p)^ε = (m:L p)+n*root p := by
    have h := congrArg g ha
    rw [map_mul,map_pow,map_sub,map_one,map_add,map_mul,map_intCast,map_intCast] at h
    exact h
  have hc := congrArg (complexConj (L p)) h
  rw [map_mul,map_pow,map_sub,map_one,conjugate_root,map_add,map_mul,map_intCast,map_intCast,conjugate_root] at hc
  have hr := mul_inv_cancel₀ ((primitive p).ne_zero (NeZero.ne _))
  have eq : 2-(root p+(root p)⁻¹)=(1-root p)*(1-(root p)⁻¹) := by linear_combination -hr
  apply injective p
  rw [map_mul,Section3.RealNorm23.norm_eq_mul_conj,map_pow,map_sub,map_ofNat,t_eq,eq,mul_pow,
    mul_mul_mul_comm (a:L p),h,hc]
  simp only [map_add,map_pow,map_mul,map_intCast,t_eq]
  linear_combination (n:L p)^2 * hr

theorem norm_square_unit (hp : 2 < p) [IsPrincipalIdealRing (𝓞 (K p))]
    (hs : IsSolution p m n z ε 2) :
    ∃ (u : (𝓞 (K p))ˣ) (b : 𝓞 (K p)), (u:𝓞 (K p))*b^2 ≠ 0 ∧
      (u:𝓞 (K p))*b^2 * (2-t p hp)^ε =
      (m:𝓞 (K p))^2 + t p hp*m*n + n^2 := by
  let := cm p hp
  obtain ⟨a,ha,hprod,_,_,hI⟩ := hs.cyclotomic_splitting (primitive p).toInteger_isPrimitiveRoot
  let i : Fin (p-1) := ⟨0,by omega⟩
  obtain ⟨I,hi⟩ := hI i
  have hn : a i ≠ 0 := by
    intro he
    have hc := Finset.prod_eq_zero (Finset.mem_univ i) he
    rw [hprod] at hc
    exact pow_ne_zero 2 (by exact_mod_cast hs.z_ne_zero : (z:𝓞 (L p)) ≠ 0) hc
  have hn' : (a i:L p) ≠ 0 := fun e ↦ hn (RingOfIntegers.ext e)
  have hJ := congrArg (Ideal.relNorm (𝓞 (K p))) hi
  rw [Ideal.relNorm_singleton,map_pow] at hJ
  have hc : Odd (classNumber (K p)) := by
    rw [classNumber_eq_one_iff.mpr inferInstance]
    exact odd_one
  obtain ⟨u,b,he⟩ := unit_mul_pow_of_ideal_power hJ (Nat.coprime_two_left.mpr hc)
  refine ⟨u,b,?_,?_⟩
  · rw [← he]
    intro hh
    have he' := Section3.RealNorm23.norm_eq_mul_conj (a i)
    rw [hh,map_zero] at he'
    exact mul_ne_zero hn' ((map_ne_zero_iff _ (complexConj (L p)).injective).mpr hn') he'.symm
  · rw [← he]
    exact norm_identity hp (by simpa only [Splitting.root,i,Nat.zero_add,pow_one] using ha i)

end CyclotomicForms.SquareField
