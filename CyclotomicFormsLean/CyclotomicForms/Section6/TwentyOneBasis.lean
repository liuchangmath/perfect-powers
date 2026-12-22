import CyclotomicForms.Section6.SevenSymmetry

/-!
# Integral coordinates over the seventh cyclotomic field

Embed the seventh root as the cube of a primitive twenty-first root. Adjoining
the seventh power, a primitive cube root, gives an integral basis of length
two. The automorphism with exponent 8 detects the second coordinate.
-/
namespace CyclotomicForms.Section6.TwentyOneBasis

open NumberField SevenSymmetry IsCyclotomicExtension Polynomial
noncomputable section

abbrev L := CyclotomicField 21 ℚ
local instance : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
local instance : IsCyclotomicExtension {21} ℚ L := CyclotomicField.isCyclotomicExtension 21 ℚ

def root21 : L := zeta 21 ℚ L

theorem primitive21 : IsPrimitiveRoot root21 21 := zeta_spec 21 ℚ L

def z : 𝓞 L := primitive21.toInteger

theorem z_primitive : IsPrimitiveRoot z 21 := primitive21.toInteger_isPrimitiveRoot

def w : 𝓞 L := z^7

theorem w_primitive : IsPrimitiveRoot w 3 :=
  z_primitive.pow (by decide) (show 21 = 7 * 3 by decide)

theorem w_poly : w^2 + w + 1 = 0 := by
  have h := w_primitive.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at h
  linear_combination h

private theorem emb_aeval :
    aeval (root21^3) (minpoly ℚ (primitive.powerBasis ℚ).gen) = 0 := by
  have h : IsPrimitiveRoot (root21^3) 7 :=
    primitive21.pow (by decide) (show 21 = 3 * 7 by decide)
  have hirr := cyclotomic.irreducible_rat (by decide : 0 < 7)
  rw [primitive.powerBasis_gen ℚ,← primitive.minpoly_eq_cyclotomic_of_irreducible hirr,
    h.minpoly_eq_cyclotomic_of_irreducible hirr,minpoly.aeval]

def emb : K →ₐ[ℚ] L := (primitive.powerBasis ℚ).lift (root21^3) emb_aeval

theorem emb_root : emb root = root21^3 := by
  have h := (primitive.powerBasis ℚ).lift_gen (root21^3) emb_aeval
  rw [primitive.powerBasis_gen ℚ] at h
  exact h

def f : 𝓞 K →+* 𝓞 L := RingOfIntegers.mapRingHom emb.toRingHom

theorem coe_f (a : 𝓞 K) : (f a : L) = emb (a : K) := rfl

theorem f_root : f primitive.toInteger = z^3 := by
  apply RingOfIntegers.coe_injective
  rw [map_pow]
  exact emb_root

theorem injective : Function.Injective f := by
  intro a b h
  apply RingOfIntegers.ext
  apply emb.injective
  exact congrArg (fun y : 𝓞 L => (y:L)) h

def tau : L ≃ₐ[ℚ] L :=
  fromZetaAut (primitive21.pow_of_coprime 8 (by decide))
    (cyclotomic.irreducible_rat (by decide))

theorem tau_root : tau root21 = root21^8 :=
  fromZetaAut_spec (primitive21.pow_of_coprime 8 (by decide))
    (cyclotomic.irreducible_rat (by decide))

def t : 𝓞 L →+* 𝓞 L := RingOfIntegers.mapRingHom tau.toRingEquiv.toRingHom

theorem t_z : t z = z^8 := by
  apply RingOfIntegers.coe_injective
  rw [map_pow]
  exact tau_root

theorem t_w : t w = w^2 := by
  rw [w,map_pow,t_z,←pow_mul,←pow_mul,show 8*7 = 21*2+7*2 by decide,
    pow_add,pow_mul,z_primitive.pow_eq_one,one_pow,one_mul]

theorem tau_emb (a : K) : tau (emb a) = emb a := by
  have h : tau.toAlgHom.comp emb = emb := by
    apply (primitive.powerBasis ℚ).algHom_ext
    rw [primitive.powerBasis_gen ℚ]
    change tau (emb root) = emb root
    rw [emb_root,map_pow,tau_root,← pow_mul,show 8*3 = 21+3 by decide,
      pow_add,primitive21.pow_eq_one,one_mul]
  exact DFunLike.congr_fun h a

theorem t_f (a : 𝓞 K) : t (f a) = f a :=
  RingOfIntegers.ext (tau_emb (a:K))

/-- The two relative conjugates of the cube root are distinct. -/
theorem w_ne_sq : w ≠ w^2 := by
  intro h
  have he : (1:ℕ) = 2 :=
    w_primitive.pow_inj (by decide) (by decide) (by rwa [pow_one])
  contradiction

theorem unique {a b c d : 𝓞 K} (h : f a + w * f b = f c + w * f d) : a=c ∧ b=d := by
  have ht := congrArg t h
  simp only [map_add,map_mul,t_f,t_w] at ht
  have hh : (w-w^2)*(f b-f d) = 0 := by linear_combination h-ht
  have hbd := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr w_ne_sq))
  rw [hbd] at h
  exact ⟨injective (add_right_cancel h),injective hbd⟩

private theorem z_coords : ∃ a b : 𝓞 K, z = f a + w * f b := by
  refine ⟨0,primitive.toInteger^5,?_⟩
  rw [map_zero,zero_add,map_pow,f_root,w,← pow_mul,← pow_add,
    show 7+3*5 = 21+1 by decide,pow_succ,z_primitive.pow_eq_one,one_mul]

/-- Integral coordinates need no correction by the relative discriminant. -/
theorem coords (x : 𝓞 L) : ∃ a b : 𝓞 K, x = f a + w * f b := by
  have htop : Algebra.adjoin ℤ ({z} : Set (𝓞 L)) = ⊤ := by
    have h := primitive21.integralPowerBasis.adjoin_gen_eq_top
    rw [primitive21.integralPowerBasis_gen] at h
    exact h
  have hx : x ∈ Algebra.adjoin ℤ ({z} : Set (𝓞 L)) := by rw [htop]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff.mp hy]
    exact z_coords
  | algebraMap r => exact ⟨r,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by simp only [map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    refine ⟨a*c-b*d,a*d+b*c-b*d,?_⟩
    simp only [map_add,map_mul,map_sub]
    linear_combination f b * f d * w_poly

end
end CyclotomicForms.Section6.TwentyOneBasis
