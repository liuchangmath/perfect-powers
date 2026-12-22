import CyclotomicForms.Section6.Sept49Swap
import CyclotomicForms.Section6.Sept49FilterAlign

/-! Descent from a real point of the original cubic with 9 dividing its denominator. -/
namespace CyclotomicForms.Section6.Sept49
open NumberField SevenSymmetry SeptEnd SeptLocalThree
local notation "R" => 𝓞 K

variable {d Δ A B C c x y z : R} {n : ℕ}

def FixedDepth (d Δ : R) (n : ℕ) : Prop :=
  ∀ A B C : R, C≠0 → IsCoprime A B → A^3+B^3=d*C^3 → SeptLift.Fixed A B C →
    Near n (Δ*A) (Δ*B) C

private theorem paired (hd : IsUnit d) (hw : d*Δ^3=49) (hk : kappa (d:K)=(d:K))
    (hn : 0<n) (ih : FixedDepth d Δ n) (hm : SeptLift.Model d A B C c x y z)
    (hr : SeptLift.Fixed x y z) (hal : Sept49Filter.Aligned x y z) :
    Near (n+1) (Δ*A) (Δ*B) C := by
  obtain ⟨_,e,X,Y,he,hx,hy⟩ := hal
  obtain ⟨Z,hZ,hco,heq,hz,hc'⟩ := complete hd hm.sum hm.cop hm.prod hm.nz he hx hy
  apply improve hn hw hm hx hy hc'
  exact ih X Y Z hZ hco heq ⟨transferred hd hk he hZ hx hx hz hr.1,
    transferred hd hk he hZ hy hy hz hr.2⟩

theorem model_gain (hd : IsUnit d) (hw : d*Δ^3=49) (hk : kappa (d:K)=(d:K))
    (hn : 0<n) (ih : FixedDepth d Δ n) (hm : SeptLift.Model d A B C c x y z)
    (hr : SeptLift.Fixed x y z) (h3 : (3:R) ∣ c) :
    Near (n+1) (Δ*A) (Δ*B) C := by
  rcases Sept49Filter.rotate hd hm.sum hm.cop hm.prod hm.nz h3 with ha|hb|hc
  · exact paired hd hw hk hn ih hm hr ha
  · exact paired hd hw hk hn ih hm.rot (hr.rot hm.toTriple) hb
  · exact paired hd hw hk hn ih hm.rot.rot ((hr.rot hm.toTriple).rot hm.rot.toTriple) hc

private theorem deep_factor (hm : SeptLift.Model d A B C c x y z) (h9 : (9:R) ∣ C) :
    (3:R) ∣ c := by
  obtain ⟨e,hu,_,_,he⟩ := hm.eqs
  obtain ⟨q,hq⟩ := h9
  have hh : (3:R) ∣ e*(x^2+x*y+y^2)*c := by
    refine ⟨q,?_⟩
    apply mul_left_cancel₀ prime3.ne_zero
    linear_combination hq - he
  have hN : ¬ (3:R) ∣ x^2+x*y+y^2 := by
    rintro ⟨t,ht⟩
    apply hm.diff
    exact prime3.dvd_of_dvd_pow (n := 2) ⟨t-x*y,by linear_combination ht⟩
  exact (prime3.dvd_or_dvd hh).resolve_left (fun h ↦
    (prime3.dvd_or_dvd h).elim (fun h' ↦ prime3.not_isUnit (isUnit_of_dvd_unit h' hu)) hN)

def Deep (n : ℕ) : Prop :=
  ∀ A B C : R, A^3+B^3=49*C^3 → C ≠ 0 → RealPt A B C → (9:R) ∣ C →
    ¬ (3:R) ∣ A → Near n A B C

theorem deep_step (hd : IsUnit d) (hw : d*Δ^3=49)
    (hk : kappa (d:K)=(d:K)) (hl : kappa (Δ:K)=(Δ:K))
    (hn : 0<n) (ih : FixedDepth d Δ n) : Deep (n+1) := by
  intro U V W he hW hr hc hu
  obtain ⟨A,B,C,hC,hp,h,ha,hb,ht,hback⟩ := normalize hd hw he hW hu
  have h9 : (9:R) ∣ C := by
    simpa only [show (3:R)^2=9 by norm_num] using ht 2 (by norm_num; exact hc)
  have h3 : (3:R) ∣ C := (show (3:R) ∣ 9 from ⟨3,by norm_num⟩).trans h9
  have hs : SeptLift.Fixed A B C := (real_iff (delta_ne hw) hl).mp (by
    unfold RealPt
    rw [ha,hb]
    exact hr)
  obtain ⟨c,x,y,z,hm,hf⟩ := SeptLift.fixed h hd hC hp hs h3
  exact hback _ (model_gain hd hw hk hn ih hm hf (deep_factor hm h9))

end CyclotomicForms.Section6.Sept49
