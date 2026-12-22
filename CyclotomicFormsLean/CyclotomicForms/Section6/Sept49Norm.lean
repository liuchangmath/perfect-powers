import CyclotomicForms.Section6.Sept49Gain

/-! Normalize at the unit twist while retaining congruences for the original cubic. -/
namespace CyclotomicForms.Section6.Sept49
open NumberField SevenSymmetry SeptLocalThree
local notation "R" => 𝓞 K
variable {A B C U V W d Δ t : R} {n : ℕ}

theorem nzK (h : C ≠ 0) : (C:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr h

theorem delta_ne (hw : d*Δ^3=49) : Δ ≠ 0 := by
  rintro rfl
  norm_num at hw

theorem reduce_point {a b : K} (hd : IsUnit d) (hw : d*Δ^3=49) (he : a^3+b^3=49) :
    ∃ A B C : R, C ≠ 0 ∧ IsCoprime A B ∧ A^3+B^3=d*C^3 ∧
      ((Δ*A:R):K)/(C:K)=a ∧ ((Δ*B:R):K)/(C:K)=b := by
  have hn := nzK (delta_ne hw)
  have heq : (a/(Δ:K))^3+(b/(Δ:K))^3=(d:K) := by
    rw [div_pow,div_pow,← add_div,he,div_eq_iff (pow_ne_zero _ hn)]
    simpa only [map_mul,map_pow,map_ofNat] using congrArg (algebraMap R K) hw.symm
  obtain ⟨A,B,C,hC,hp,hA,hB,h⟩ := SeptPrimitive.clear hd heq
  refine ⟨A,B,C,hC,hp,h,?_,?_⟩
  · change (Δ:K)*(A:K)/(C:K)=a
    rw [← hA]
    have h0 := nzK hC
    field_simp
  · change (Δ:K)*(B:K)/(C:K)=b
    rw [← hB]
    have h0 := nzK hC
    field_simp

theorem raw_eq (hw : d*Δ^3=49) (h : A^3+B^3=d*C^3) :
    (Δ*A)^3+(Δ*B)^3=49*C^3 := by
  rw [mul_pow,mul_pow,← mul_add,h,← hw]
  ring

theorem prime_A (hw : d*Δ^3=49) (h : A^3+B^3=d*C^3) (hp : IsCoprime A B)
    (hc : (3:R) ∣ C) : ¬ (3:R) ∣ Δ*A := by
  have he : B^3+A^3=d*C^3 := by rw [add_comm,h]
  have ha := (SeptPrimitive.nine he hp.symm hc).2
  intro hh
  exact prime3.not_isUnit (((cop_delta hw).mul_right ha).isUnit_of_dvd' dvd_rfl hh)

theorem near_one (h : A^3+B^3=49*C^3) (hc : (3:R) ∣ C) : Near 1 A B C := by
  obtain ⟨q,hq⟩ := hc
  have hh : (3:R) ∣ A+B := by
    apply prime3.dvd_of_dvd_pow (n := 3)
    refine ⟨441*q^3+A*B*(A+B),?_⟩
    rw [hq] at h
    linear_combination h
  obtain ⟨s,hs⟩ := hh
  have h1 := congrArg S hs
  have h2 := congrArg S hq
  simp only [map_add,map_mul,map_ofNat] at h1 h2
  simp only [Near,pow_one]
  exact ⟨⟨S A*s-A*S s,by linear_combination S A*hs-A*h1⟩,
    ⟨S A*q-A*S q,by linear_combination S A*hq-A*h2⟩,
    ⟨S B*q-B*S q,by linear_combination S B*hq-B*h2⟩⟩

theorem normalize (hd : IsUnit d) (hw : d*Δ^3=49)
    (he : U^3+V^3=49*W^3) (hW : W≠0) (hu : ¬ (3:R) ∣ U) :
    ∃ A B C : R, C≠0 ∧ IsCoprime A B ∧ A^3+B^3=d*C^3 ∧
      ((Δ*A:R):K)/(C:K)=(U:K)/(W:K) ∧ ((Δ*B:R):K)/(C:K)=(V:K)/(W:K) ∧
      (∀ m : ℕ, (3:R)^m ∣ W → (3:R)^m ∣ C) ∧
      (∀ k, Near k (Δ*A) (Δ*B) C → Near k U V W) := by
  have hn := nzK hW
  have heq : ((U:K)/(W:K))^3 + ((V:K)/(W:K))^3 = 49 := by
    rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero _ hn)]
    simpa only [map_add,map_mul,map_pow,map_ofNat] using congrArg (algebraMap R K) he
  obtain ⟨A,B,C,hC,hp,h,ha,hb⟩ := reduce_point hd hw heq
  refine ⟨A,B,C,hC,hp,h,ha,hb,?_⟩
  have h1 : Δ*W*A=U*C := by
    rw [div_eq_div_iff (nzK hC) hn] at ha
    apply RingOfIntegers.ext
    change (Δ:K)*(W:K)*(A:K)=(U:K)*(C:K)
    rw [← ha]; change _ = (Δ:K)*(A:K)*(W:K); ring
  have h2 : Δ*W*B=V*C := by
    rw [div_eq_div_iff (nzK hC) hn] at hb
    apply RingOfIntegers.ext
    change (Δ:K)*(W:K)*(B:K)=(V:K)*(C:K)
    rw [← hb]; change _ = (Δ:K)*(B:K)*(W:K); ring
  constructor
  · intro m hm
    apply (cop3 hu).pow_left.dvd_of_dvd_mul_left
    rw [← h1]
    exact (hm.mul_left Δ).mul_right _
  intro k hk
  obtain ⟨r,s,hrs⟩ := hp
  let t := r*U+s*V
  have ht : t*C = Δ*W := by
    unfold t
    linear_combination Δ*W*hrs - r*h1 - s*h2
  have hU : t*A=U := by
    apply mul_right_cancel₀ hC
    linear_combination A*ht+h1
  have hV : t*B=V := by
    apply mul_right_cancel₀ hC
    linear_combination B*ht+h2
  apply Near.cancel _ (cop_delta hw)
  convert hk.scale t using 1
  · rw [← hU]; ring
  · rw [← hV]; ring
  · exact ht.symm

theorem all_fixed (hn : ∀ n : ℕ, Near n A B C) :
    sigma ((A:K)/(C:K)) = (A:K)/(C:K) := by
  by_cases hc : C=0
  · simp [hc]
  have hh : S A*C-A*S C=0 := by
    by_contra h
    exact FiniteMultiplicity.not_iff_forall.mpr (fun n ↦ (hn n).2.1)
      (FiniteMultiplicity.of_not_isUnit prime3.not_isUnit h)
  rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff sigma sigma.injective).mpr (nzK hc)) (nzK hc)]
  exact congrArg (fun x : R ↦ (x:K)) (sub_eq_zero.mp hh)

theorem real_iff (hn : Δ≠0) (hk : kappa (Δ:K)=(Δ:K)) :
    RealPt (Δ*A) (Δ*B) C ↔ SeptLift.Fixed A B C := by
  have eq (a : R) : ((Δ*a:R):K)/(C:K)=(Δ:K)*((a:K)/(C:K)) := (mul_div_assoc _ _ _)
  simp only [RealPt,SeptLift.Fixed,eq,map_mul kappa,hk,mul_right_inj' (nzK hn)]

theorem anti_iff (hn : Δ≠0) (hk : kappa (Δ:K)=(Δ:K)) :
    AntiPt (Δ*A) (Δ*B) C ↔ SeptLift.Swapped A B C := by
  have eq (a : R) : ((Δ*a:R):K)/(C:K)=(Δ:K)*((a:K)/(C:K)) := (mul_div_assoc _ _ _)
  simp only [AntiPt,SeptLift.Swapped,eq,map_mul kappa,hk,mul_right_inj' (nzK hn)]

end CyclotomicForms.Section6.Sept49
