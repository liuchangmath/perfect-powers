import CyclotomicForms.Section6.SeptEndUnits
import CyclotomicForms.Section6.SeptPrimitive
import CyclotomicForms.Section8.AtRoots

/-!
# A conjugation reduction on the Fermat cubic over the seventh cyclotomic field

The involution swaps the coordinates and conjugates both. If no affine point
is fixed by this involution, the third intersection of a chord joining a point
to its image lies at infinity. Its direction determines the sum of coordinates,
and hence both coordinates up to permutation.
-/

namespace CyclotomicForms.Section6.SeptAnti
open NumberField SevenSymmetry

local instance : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ

private theorem third_point {A B C D t : K}
    (hp : (A+C)^3 + (B+D)^3 = 56)
    (hq : (A-C)^3 + (B-D)^3 = 56)
    (ht : 3*(A*C^2 + B*D^2) + t*(C^3+D^3) = 0) :
    ((A+t*C)/2)^3 + ((B+t*D)/2)^3 = 7 := by
  linear_combination (1+t)/16 * hp + (1-t)/16 * hq + (t^2-1)/8 * ht

private theorem direction {a b : K} (hp : a^3+b^3 = 7)
    (hq : (kappa b)^3+(kappa a)^3 = 7)
    (h : ∀ a b : K, a^3+b^3 = 7 → kappa a = b → False) :
    (a-kappa b)^3+(b-kappa a)^3 = 0 := by
  let A := a+kappa b
  let B := b+kappa a
  let C := a-kappa b
  let D := b-kappa a
  have ha : kappa A = B := by simp [A,B,kappa_kappa,add_comm]
  have hb : kappa B = A := by simp [A,B,kappa_kappa,add_comm]
  have hc : kappa C = -D := by simp [C,D,kappa_kappa]
  have hd : kappa D = -C := by simp [C,D,kappa_kappa]
  let M := 3*(A*C^2 + B*D^2)
  let N := C^3 + D^3
  by_contra hne
  change N ≠ 0 at hne
  let t := -(M / N)
  have hm : kappa M = M := by simp [map_ofNat,M,ha,hb,hc,hd,add_comm]
  have hn : kappa N = -N := by
    simp only [N,map_add,map_pow,hc,hd]
    ring
  have ht : kappa t = -t := by simp [t,map_div₀,hm,hn,div_neg]
  apply h ((A+t*C)/2) ((B+t*D)/2)
  · apply third_point
    · dsimp [A,B,C,D]; linear_combination 8*hp
    · dsimp [A,B,C,D]; linear_combination 8*hq
    · change M + -(M/N) * N = 0
      rw [neg_mul,div_mul_cancel₀ _ hne,add_neg_cancel]
  · simp [map_ofNat,map_div₀,ha,ht,hc]

theorem of_no_anti (h : ∀ a b : K, a^3+b^3 = 7 → kappa a = b → False) :
    SevenReality := by
  intro a b hp
  have hq : (kappa b)^3+(kappa a)^3 = 7 := by
    rw [add_comm,← map_pow,← map_pow,← map_add,hp,map_ofNat]
  have he : a-kappa b = -(b-kappa a) := by
    apply SeptEnd.cube_injective
    linear_combination direction hp hq h
  have hv : kappa b = a+b-kappa a := by linear_combination -he
  have hn : a+b ≠ 0 := by
    intro hab
    rw [eq_neg_of_add_eq_zero_left hab] at hp
    apply (by norm_num : (0:K) ≠ 7)
    linear_combination hp
  rw [hv] at hq
  have hz : 3*(a+b)*(a-kappa a)*(kappa a-b) = 0 := by linear_combination hp-hq
  have hne : kappa a-b ≠ 0 := sub_ne_zero.mpr (h a b hp)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hne)).resolve_left
    (mul_ne_zero (by norm_num) hn))).symm

/-- A diagonal point on the cubic would give an integral cube root of 28. -/
private theorem different {a b : K} (he : a^3+b^3=7) : a^3 ≠ b^3 := by
  intro hab
  have h : (2*a)^3 = 28 := by linear_combination 4*he + 4*hab
  have hi : IsIntegral (𝓞 K) ((2*a)^3) := by
    refine IsIntegrallyClosed.isIntegral_iff.mpr ⟨28,?_⟩
    rw [map_ofNat,h]
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0 < 3) hi
  have h28 : u^3 = 28 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat,hu,h]
  have hn : ∀ t : ZMod 43, t^3 ≠ 28 := by decide +kernel
  have hw : IsPrimitiveRoot (4:ZMod 43) 7 := by
    refine (IsPrimitiveRoot.iff (by decide)).mpr ⟨by decide,?_⟩
    intro i hi hl
    interval_cases i <;> decide
  have : Fact (Nat.Prime 43) := ⟨by decide⟩
  obtain ⟨f,_⟩ := exists_split_evaluation primitive (by decide : 7 ∣ 43-1) hw
  have hm := congrArg f h28
  rw [map_pow,map_ofNat] at hm
  exact hn (f u) hm

private noncomputable def tangent (u v : K) : K :=
  u*(u^3+2*v^3)/(u^3-v^3)

private theorem tangent_cubic {u v : K} (hn : u^3 ≠ v^3) :
    tangent u v ^ 3 + tangent v u ^ 3 = u^3 + v^3 := by
  have hn' : u^3-v^3 ≠ 0 := sub_ne_zero.mpr hn
  unfold tangent
  rw [show v^3-u^3 = -(u^3-v^3) by ring,div_neg]
  field_simp
  ring

private theorem tangent_conj {u v : K} (hk : kappa u = v) :
    kappa (tangent u v) = tangent v u := by
  have hk' : kappa v = u := by rw [← hk,kappa_kappa]
  simp only [tangent,map_div₀,map_mul,map_add,map_sub,map_pow,map_ofNat,hk,hk']

private theorem tangent_cross {u v : K} {A B C X Z : 𝓞 K}
    (hn : u^3 ≠ v^3) (ha : u*(C:K)=(A:K)) (hb : v*(C:K)=(B:K))
    (hx : tangent u v * (Z:K) = (X:K)) :
    A*(A^3+2*B^3)*Z = X*C*(A^3-B^3) := by
  have ht : u*(u^3+2*v^3)*(Z:K) = (X:K)*(u^3-v^3) := by
    rw [← hx,tangent,div_mul_eq_mul_div,div_mul_cancel₀ _ (sub_ne_zero.mpr hn)]
  apply RingOfIntegers.ext
  simp only [map_mul,map_add,map_pow,map_sub,map_ofNat]
  change (A:K)*((A:K)^3+2*(B:K)^3)*(Z:K) = (X:K)*(C:K)*((A:K)^3-(B:K)^3)
  rw [← ha,← hb]
  linear_combination (C:K)^4 * ht

/-- Coincident nonzero residues give one extra factor of 3 in the denominator,
even after passing to a primitive representative of the new point. -/
private theorem tangent_denominator {A B C X Z : 𝓞 K} (hab : IsCoprime A B)
    (hs : (3:𝓞 K) ∣ A-B) (ht : A*(A^3+2*B^3)*Z = X*C*(A^3-B^3)) :
    (3:𝓞 K) ∣ Z := by
  have hp := SeptLocalThree.prime3
  have ha : ¬ (3:𝓞 K) ∣ A := by
    intro hA
    have hB : (3:𝓞 K) ∣ B := by simpa only [sub_sub_cancel] using dvd_sub hA hs
    exact hp.not_isUnit (hab.isUnit_of_dvd' hA hB)
  have hb : ¬ (3:𝓞 K) ∣ B := by
    intro hB
    exact ha (by simpa only [sub_add_cancel] using dvd_add hs hB)
  have h9 : (9:𝓞 K) ∣ A^3-B^3 := by
    obtain ⟨r,hr⟩ := hs
    rw [sub_eq_iff_eq_add.mp hr]
    exact ⟨r*(3*r^2+3*r*B+B^2),by ring⟩
  obtain ⟨q,hq⟩ := h9
  have hz : (3:𝓞 K) ∣ A*B^3*Z := by
    refine ⟨(X*C-A*Z)*q,?_⟩
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination ht + (X*C-A*Z)*hq
  apply (hp.dvd_or_dvd hz).resolve_left
  intro hd
  exact hb (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hd).resolve_left ha))

private theorem fraction_conj {u v : K} {A B C : 𝓞 K} (hk : kappa u = v)
    (hc : C ≠ 0) (ha : u*(C:K)=(A:K)) (hb : v*(C:K)=(B:K)) :
    kappa ((A:K)/(C:K)) = (B:K)/(C:K) := by
  have hc' := RingOfIntegers.coe_ne_zero_iff.mpr hc
  rw [← ha,← hb,mul_div_cancel_right₀ _ hc',mul_div_cancel_right₀ _ hc',hk]

theorem start {a b : K} {d δ : 𝓞 K} (hd : IsUnit d) (hw : d*δ^3=7)
    (hk : kappa (δ:K)=(δ:K)) (he : a^3+b^3=7) (hκ : kappa a=b) :
    ∃ A B C : 𝓞 K, C ≠ 0 ∧ IsCoprime A B ∧ A^3+B^3=d*C^3 ∧
      kappa ((A:K)/(C:K)) = (B:K)/(C:K) ∧ (3:𝓞 K) ∣ C := by
  have hw' : (d:K)*(δ:K)^3=7 := by
    simpa only [map_mul,map_pow,map_ofNat] using congrArg (algebraMap (𝓞 K) K) hw
  have hδ : (δ:K)^3 ≠ 0 := by
    intro hn
    rw [hn,mul_zero] at hw'
    norm_num at hw'
  let u := a/(δ:K)
  let v := b/(δ:K)
  have huv : u^3+v^3=(d:K) := by
    unfold u v
    rw [div_pow,div_pow,← add_div,he,div_eq_iff hδ,hw']
  have hk' : kappa u = v := by simp only [u,v,map_div₀,hκ,hk]
  obtain ⟨A,B,C,hC,hab,ha,hb,h⟩ := SeptPrimitive.clear hd huv
  by_cases hc : (3:𝓞 K) ∣ C
  · exact ⟨A,B,C,hC,hab,h,fraction_conj hk' hC ha hb,hc⟩
  have hn : u^3 ≠ v^3 := by
    unfold u v
    rw [div_pow,div_pow]
    intro hh
    exact different he ((div_left_inj' hδ).mp hh)
  have ht := (tangent_cubic hn).trans huv
  obtain ⟨X,Y,Z,hZ,hxy,hx,hy,hxyz⟩ := SeptPrimitive.clear hd ht
  refine ⟨X,Y,Z,hZ,hxy,hxyz,fraction_conj (tangent_conj hk') hZ hx hy,?_⟩
  exact tangent_denominator hab (SeptLocalThree.equal_mod_three hw h hc)
    (tangent_cross hn ha hb hx)

end CyclotomicForms.Section6.SeptAnti
