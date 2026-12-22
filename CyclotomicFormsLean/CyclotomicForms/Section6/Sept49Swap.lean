import CyclotomicForms.Section6.Sept49Norm
import CyclotomicForms.Section6.Sept49Anti

/-! Projective congruences at all powers of three for the exchanged coordinates. -/
namespace CyclotomicForms.Section6.Sept49
open NumberField SevenSymmetry SeptEnd
local notation "R" => 𝓞 K

theorem unit_twist : ∃ d Δ : R, IsUnit d ∧ d*Δ^3=49 ∧
    kappa (d:K)=(d:K) ∧ kappa (Δ:K)=(Δ:K) := by
  obtain ⟨d,δ,hd,hw,hk,hh⟩ := delta
  refine ⟨d^2,δ^2,hd.pow 2,?_,?_,?_⟩
  · rw [show (δ^2)^3=(δ^3)^2 by ring,← mul_pow,hw]; norm_num
  · rw [RingOfIntegers.coe_eq_algebraMap,map_pow (algebraMap R K),map_pow kappa,hk]
  · rw [RingOfIntegers.coe_eq_algebraMap,map_pow (algebraMap R K),map_pow kappa,hh]

theorem transferred {d e x y z X Y Z : R} (hd : IsUnit d) (hk : kappa (d:K)=(d:K))
    (he : IsUnit e) (hZ : Z ≠ 0) (hx : x=e*X^3) (hy : y=e*Y^3) (hz : z= -d*e*Z^3)
    (hr : kappa ((x:K)/(z:K))=(y:K)/(z:K)) : kappa ((X:K)/(Z:K))=(Y:K)/(Z:K) := by
  apply cube_injective
  rw [← map_pow,ratio he hd hZ hx hz,ratio he hd hZ hy hz,map_mul,map_neg,hk,hr]

private theorem near_anti {d Δ : R} (hd : IsUnit d) (hw : d*Δ^3=49)
    (hk : kappa (d:K)=(d:K)) (hl : kappa (Δ:K)=(Δ:K)) (n : ℕ) :
    ∀ A B C : R, C≠0 → IsCoprime A B → A^3+B^3=d*C^3 → SeptLift.Swapped A B C →
      Near n (Δ*A) (Δ*B) C := by
  induction n with
  | zero =>
    intro A B C _ _ _ _
    simp [Near]
  | succ n ih =>
    have deep (U V W : R) (he : U^3+V^3=49*W^3) (hW : W ≠ 0)
        (hr : AntiPt U V W) (hc : (3:R) ∣ W) (hu : ¬ (3:R) ∣ U) : Near (n+1) U V W := by
      by_cases h0 : n=0
      · subst n
        exact near_one he hc
      obtain ⟨A,B,C,hC,hp,h,ha,hb,ht,hback⟩ := normalize hd hw he hW hu
      have h3 := ht 1 (by simpa using hc)
      rw [pow_one] at h3
      have hs : SeptLift.Swapped A B C := (anti_iff (delta_ne hw) hl).mp (by
        unfold AntiPt
        rw [ha,hb]
        exact hr)
      obtain ⟨c,x,y,z,hm,hf⟩ := SeptLift.swapped h hd hC hp hs h3
      obtain ⟨e,X,Y,he',hx,hy⟩ := aligned hd hm.sum hm.cop hm.prod hm.nz hf
      obtain ⟨Z,hZ,hco,heq,hz,hc'⟩ := complete hd hm.sum hm.cop hm.prod hm.nz he' hx hy
      have hq := ih X Y Z hZ hco heq (transferred hd hk he' hZ hx hy hz hf)
      exact hback _ (improve (Nat.pos_of_ne_zero h0) hw hm hx hy hc' hq)
    intro A B C hC hp h hs
    have hr := (anti_iff (delta_ne hw) hl).mpr hs
    by_cases hc : (3:R) ∣ C
    · exact deep _ _ _ (raw_eq hw h) hC hr hc (prime_A hw h hp hc)
    · exact anti_move deep _ _ _ (raw_eq hw h) hC hr hc

theorem anti_fixed (a b : K) (he : a^3+b^3=49) (hr : kappa a=b) : sigma a=a := by
  obtain ⟨d,Δ,hd,hw,hk,hl⟩ := unit_twist
  obtain ⟨A,B,C,hC,hp,h,ha,hb⟩ := reduce_point hd hw he
  have hs : SeptLift.Swapped A B C := (anti_iff (delta_ne hw) hl).mp (by
    unfold AntiPt
    rw [ha,hb,hr])
  exact ha ▸ all_fixed (fun n ↦ near_anti hd hw hk hl n A B C hC hp h hs)

end CyclotomicForms.Section6.Sept49
