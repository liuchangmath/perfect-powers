import CyclotomicForms.Section6.Sept49Deep
import CyclotomicForms.Section6.Sept49Filter
import CyclotomicForms.Section6.Sept49RealLocal
import CyclotomicForms.Section6.Sept49Move

/-! Improve congruence of a real point at every depth. When its denominator is
divisible by 3 but not by 9, first translate by a rational point. -/
namespace CyclotomicForms.Section6.Sept49
open NumberField SevenSymmetry SeptEnd
local notation "R" => 𝓞 K

private theorem near_real {d Δ : R} (hd : IsUnit d) (hw : d*Δ^3=49)
    (hk : kappa (d:K)=(d:K)) (hl : kappa (Δ:K)=(Δ:K)) (n : ℕ) : FixedDepth d Δ n := by
  induction n with
  | zero =>
    intro A B C _ _ _ _
    simp [Near]
  | succ n ih =>
    intro A B C hC hp h hs
    have he := raw_eq hw h
    have hr := (real_iff (delta_ne hw) hl).mpr hs
    have h3 := real_den he hr
    by_cases hn : n=0
    · subst n
      exact near_one he h3
    have hpos := Nat.pos_of_ne_zero hn
    obtain ⟨c,x,y,z,hm,hf⟩ := SeptLift.fixed h hd hC hp hs h3
    by_cases hdiv : (3:R) ∣ c
    · exact model_gain hd hw hk hpos ih hm hf hdiv
    have hres := Sept49Filter.residue hd hw hm.sum hm.cop hm.prod hm.nz hm.diff hf hdiv
    obtain ⟨e,hu,ha,hb,hc⟩ := hm.eqs
    let H := e*(x^2+x*y+y^2)*c
    have hc' : C=3*H := by rw [hc]; unfold H; ring
    have ht : Δ^3*(x*y*z)=49*c^3 := by rw [hm.prod,← hw]; ring
    have hh := real_res ht hm.sum hu (congrArg (Δ*·) ha) (congrArg (Δ*·) hb)
      (show H=e*(x^2+x*y+y^2)*c by rfl) hres
    have hA := prime_A hw h hp h3
    rw [hc'] at he hC hr ⊢
    exact real_move (deep_step hd hw hk hl hpos ih) he hC hr hA hh

theorem real_fixed (a b : K) (he : a^3+b^3=49) (ha : kappa a=a) (hb : kappa b=b) :
    sigma a=a := by
  obtain ⟨d,Δ,hd,hw,hk,hl⟩ := unit_twist
  obtain ⟨A,B,C,hC,hp,h,hA,hB⟩ := reduce_point hd hw he
  have hs : SeptLift.Fixed A B C := (real_iff (delta_ne hw) hl).mp (by
    unfold RealPt
    rw [hA,hB]
    exact ⟨ha,hb⟩)
  exact hA ▸ all_fixed (fun n ↦ near_real hd hw hk hl n A B C hC hp h hs)

end CyclotomicForms.Section6.Sept49
