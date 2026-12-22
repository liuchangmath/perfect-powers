import CyclotomicForms.Section6.Sept49Base
import CyclotomicForms.Section6.SeptLift
import CyclotomicForms.Section6.SeptEnd

/-! A cubic improves projective congruence by at least one power of 3. -/
namespace CyclotomicForms.Section6.Sept49
open NumberField SevenSymmetry
local notation "R" => 𝓞 K
local notation "F" => SeptRotate.F
local instance : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
local instance : IsPrincipalIdealRing R := classNumber_eq_one_iff.mp (classNumber_seven K)

variable {A B C X Y Z U V u v : R} {n : ℕ}

theorem cop3 (h : ¬ (3:R) ∣ u) : IsCoprime (3:R) u :=
  SeptLocalThree.prime3.coprime_iff_not_dvd.mpr h

theorem copS (h : IsCoprime (3:R) u) : IsCoprime (3:R) (S u) := by
  simpa only [map_ofNat] using h.map S

theorem Near.scale (h : Near n A B C) (t : R) : Near n (t*A) (t*B) (t*C) := by
  have hh (a b : R) : S (t*a)*(t*b)-t*a*S (t*b) = (S t*t)*(S a*b-a*S b) := by
    rw [map_mul,map_mul]; ring
  simp only [Near,hh]
  exact ⟨h.1.mul_left _,h.2.1.mul_left _,h.2.2.mul_left _⟩

theorem Near.cancel (h : Near n (u*A) (u*B) (u*C)) (hu : IsCoprime (3:R) u) :
    Near n A B C := by
  have hh (a b : R) : S (u*a)*(u*b)-u*a*S (u*b) = (S u*u)*(S a*b-a*S b) := by
    rw [map_mul,map_mul]; ring
  simp only [Near,hh] at h
  have hp : IsCoprime ((3:R)^n) (S u*u) := ((copS hu).mul_right hu).pow_left
  exact ⟨hp.dvd_of_dvd_mul_left h.1,hp.dvd_of_dvd_mul_left h.2.1,hp.dvd_of_dvd_mul_left h.2.2⟩

noncomputable abbrev I (n : ℕ) : Ideal R := Ideal.span {(3:R)^n}

theorem congr3 : (u ≡ v [SMOD I n]) ↔ (3:R)^n ∣ u-v :=
  SModEq.sub_mem.trans Ideal.mem_span_singleton

private theorem gain (hn : 0 < n) (h : u ≡ v [SMOD I n]) :
    u^3 ≡ v^3 [SMOD I (n+1)] := by
  have hu : (3:R) ∣ u-v := (dvd_pow_self _ hn.ne').trans (congr3.mp h)
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := congr3.mp h
  apply congr3.mpr
  rw [pow_succ]
  refine ⟨b*(a*(u-v)+u*v),?_⟩
  linear_combination (u^2+u*v+v^2)*hb + 3^n*b*(u-v)*ha

private noncomputable def G (a b c : R) := -3*(a^6+a^3*b^3+b^6)*a*b*c

private theorem form_gain (hn : 0 < n) (h : A ≡ X [SMOD I n]) (g : B ≡ Y [SMOD I n]) :
    F (A^3) (B^3) ≡ F (X^3) (Y^3) [SMOD I (n+1)] := by
  have a := gain hn h
  have b := gain hn g
  unfold SeptRotate.F
  exact (((a.pow 3).sub (b.pow 3)).sub
    (((SModEq.refl (3:R)).mul (a.pow 2)).mul b)).sub
    (((SModEq.refl (6:R)).mul a).mul (b.pow 2))

private theorem g_gain (h : A ≡ X [SMOD I n]) (g : B ≡ Y [SMOD I n]) (f : C ≡ Z [SMOD I n]) :
    G A B C ≡ G X Y Z [SMOD I (n+1)] := by
  have he := (((((h.pow 6).add ((h.pow 3).mul (g.pow 3))).add (g.pow 6)).mul h).mul g).mul f
  obtain ⟨a,ha⟩ := congr3.mp he
  apply congr3.mpr
  rw [pow_succ]
  refine ⟨-a,?_⟩
  unfold G
  linear_combination -3*ha

private theorem minor {a b l r : R} (hl : IsCoprime (3:R) l) (hr : IsCoprime (3:R) r)
    (ha : l*S a ≡ r*a [SMOD I n]) (hb : l*S b ≡ r*b [SMOD I n]) :
    (3:R)^n ∣ S a*b-a*S b := by
  apply (hl.mul_right hr).pow_left.dvd_of_dvd_mul_left
  convert congr3.mp (ha.mul hb.symm) using 1
  ring

private theorem up (hn : 0 < n) (h : Near n U V Z) (hp : IsCoprime (3:R) (U-V)) :
    Near (n+1) (F (U^3) (V^3)) (F (V^3) (U^3)) (G U V Z) := by
  let l := U-V
  let r := S l
  have hu : l*S U ≡ r*U [SMOD I n] := by
    apply congr3.mpr
    convert dvd_neg.mpr h.1 using 1
    simp only [r,l,map_sub]
    ring
  have hv : l*S V ≡ r*V [SMOD I n] := by
    apply congr3.mpr
    convert dvd_neg.mpr h.1 using 1
    simp only [r,l,map_sub]
    ring
  have hz : l*S Z ≡ r*Z [SMOD I n] := by
    apply congr3.mpr
    convert dvd_sub h.2.2 h.2.1 using 1
    simp only [r,l,map_sub]
    ring
  have hf (a b : R) (ha : l*S a ≡ r*a [SMOD I n]) (hb : l*S b ≡ r*b [SMOD I n]) :
      l^9*S (F (a^3) (b^3)) ≡ r^9*F (a^3) (b^3) [SMOD I (n+1)] := by
    convert form_gain hn ha hb using 1 <;>
      simp only [SeptRotate.F,map_sub,map_mul,map_pow,map_ofNat] <;> ring
  have hg : l^9*S (G U V Z) ≡ r^9*G U V Z [SMOD I (n+1)] := by
    convert g_gain hu hv hz using 1 <;>
      simp only [G,map_neg,map_mul,map_pow,map_add,map_ofNat] <;> ring
  have hr : IsCoprime (3:R) (r^9) := (copS hp).pow_right
  have hl : IsCoprime (3:R) (l^9) := hp.pow_right
  exact ⟨minor hl hr (hf _ _ hu hv) (hf _ _ hv hu),
    minor hl hr (hf _ _ hu hv) hg,minor hl hr (hf _ _ hv hu) hg⟩

variable {d Δ c x y z : R}

theorem cop_delta (hd : d*Δ^3=49) : IsCoprime (3:R) Δ := by
  have h : IsCoprime (3:R) (d*Δ^3) := by
    rw [hd]
    exact ⟨-16,1,by ring⟩
  exact h.of_isCoprime_of_dvd_right ((dvd_pow_self Δ (by decide : 3 ≠ 0)).mul_left _)

theorem improve (hn : 0 < n) (hd : d*Δ^3=49) (ht : SeptLift.Model d A B C c x y z)
    {e : R} (hx : x=e*X^3) (hy : y=e*Y^3) (hc : c= -e*X*Y*Z)
    (h : Near n (Δ*X) (Δ*Y) Z) : Near (n+1) (Δ*A) (Δ*B) C := by
  have hΔ := cop_delta hd
  have hu : IsCoprime (3:R) (Δ*X-Δ*Y) := by
    rw [← mul_sub]
    apply hΔ.mul_right
    apply cop3
    intro hxy
    apply ht.diff
    rw [hx,hy,← mul_sub,show X^3-Y^3=(X-Y)*(X^2+X*Y+Y^2) by ring]
    exact (hxy.mul_right _).mul_left _
  obtain ⟨u,_,hA,hB,hC⟩ := ht.eqs
  have hh := (up hn h hu).scale (u*e^3)
  apply Near.cancel (u := Δ^8) _ hΔ.pow_right
  rw [hA,hB,hC,hx,hy,hc]
  convert hh using 1 <;> simp only [SeptRotate.F,G] <;> ring

end CyclotomicForms.Section6.Sept49
