import CyclotomicForms.Section8.SevenMore8
import CyclotomicForms.Section8.SevenMore6Table
import CyclotomicForms.Section9.Composite

/-!
# Seventh form at exponent six

The divisor test leaves only 29, 43, 71 and 113.  A single small prime
gives a smaller height by §1. A square divisor gives a larger modulus.
For two distinct small primes we use the CRT combination of §9 with
six choices of slope at either factor. Other factors may be omitted.
-/
namespace CyclotomicForms.Section8
open SevenMore
open Section9 (crtSlope reconstruct reconstruct_eq)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private theorem combine_factors {t n m u v c : ℤ} {i j : ℕ}
    (h₁ : -t ≡ u ^ i [ZMOD n]) (h₂ : -t ≡ v ^ j [ZMOD m])
    (hc : c ≡ 1 [ZMOD n]) (hc' : c ≡ 0 [ZMOD m]) :
    IsCoprime n m ∧ crtSlope (n * m) u v c i j ≡ t [ZMOD n * m] := by
  have hcop : IsCoprime n m := by
    obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp hc
    obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp hc'
    exact ⟨a, -b, by linear_combination hb - ha⟩
  have h₃ : -t ≡ u ^ i * c + v ^ j * (1 - c) [ZMOD n] := by
    apply h₁.trans
    simpa using ((Int.ModEq.refl (u ^ i)).mul hc).symm.add
      ((Int.ModEq.refl (v ^ j)).mul ((Int.ModEq.refl 1).sub hc)).symm
  have h₄ : -t ≡ u ^ i * c + v ^ j * (1 - c) [ZMOD m] := by
    apply h₂.trans
    simpa using ((Int.ModEq.refl (u ^ i)).mul hc').symm.add
      ((Int.ModEq.refl (v ^ j)).mul ((Int.ModEq.refl 1).sub hc')).symm
  have he : -t ≡ u ^ i * c + v ^ j * (1 - c) [ZMOD n * m] :=
    Int.modEq_iff_dvd.mpr (hcop.mul_dvd (Int.modEq_iff_dvd.mp h₃) (Int.modEq_iff_dvd.mp h₄))
  refine ⟨hcop, (Int.mod_modEq _ _).trans ?_⟩
  simpa only [neg_neg] using he.neg.symm

private def pairCheck (p r : ℕ) (u v c : ℤ) : Bool :=
  let n := (p : ℤ)^6
  let m := (r : ℤ)^6
  decide (u^7 ≡ 1 [ZMOD n] ∧ ¬ (p:ℤ) ∣ u-1 ∧
    v^7 ≡ 1 [ZMOD m] ∧ ¬ (r:ℤ) ∣ v-1 ∧
    c ≡ 1 [ZMOD n] ∧ c ≡ 0 [ZMOD m] ∧ 2 * (330000:ℤ) * 330000 < n * m ∧
    ∀ i j : Fin 6, 330000 ≤
      |(reconstruct (n*m) (crtSlope (n*m) u v c (i.val+1) (j.val+1)) 330000).1|)

private theorem reject_pair {x y z : ℤ} {ε p r : ℕ}
    (hs : IsSolution 7 x y z ε 6) (hy : |y| < x) (hx : x < 330000)
    (hp : p.Prime) (hp7 : p ≠ 7) (hr : r.Prime) (hr7 : r ≠ 7)
    (hd : (p:ℤ) * r ∣ z) (u v c : ℤ) (hc : pairCheck p r u v c = true) : False := by
  unfold pairCheck at hc
  obtain ⟨hu,hu',hv,hv',hc,hc',hbig,hcheck⟩ := of_decide_eq_true hc
  have hx0 := (abs_nonneg _).trans_lt hy
  obtain ⟨a,b,hab⟩ := coprime_power hs
  have hn : 0 < |z|^6 := pow_pos (abs_pos.mpr hs.z_ne_zero) _
  let t := a * y % (|z|^6)
  have hxy : x * t ≡ y [ZMOD |z|^6] := by
    refine ((Int.mod_modEq _ _).mul_left x).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨b * y, by linear_combination -y * hab⟩
  have ht := slope_of_congruence hs (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn) hxy
  have hd1 : (p:ℤ) ∣ z := (dvd_mul_right _ _).trans hd
  have hd2 : (r:ℤ) ∣ z := (dvd_mul_left _ _).trans hd
  have hM : (p:ℤ)^6 ∣ |z|^6 := pow_dvd_pow_of_dvd (by rwa [dvd_abs]) _
  have hN : (r:ℤ)^6 ∣ |z|^6 := pow_dvd_pow_of_dvd (by rwa [dvd_abs]) _
  obtain ⟨i, hi, hi', hu''⟩ := ht.local_powers hp hp7 (by decide) hd1 hM hu hu'
  obtain ⟨j, hj, hj', hv''⟩ := ht.local_powers hr hr7 (by decide) hd2 hN hv hv'
  obtain ⟨hcop,he⟩ := combine_factors hu'' hv'' hc hc'
  have hcrt := (he.mul_left x).trans (hxy.of_dvd (hcop.mul_dvd hM hN))
  have hpos : 0 < (p:ℤ)^6 * (r:ℤ)^6 := lt_trans (by decide) hbig
  have hr := reconstruct_eq hbig (by rw [abs_of_pos hx0]; exact hx.le) (hy.trans hx).le
    hs.y_ne_zero hx0 hs.hcop (Int.emod_nonneg _ hpos.ne') hcrt
  have hbad := hcheck ⟨i-1,by omega⟩ ⟨j-1,by omega⟩
  dsimp only at hbad
  rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, crtSlope, hr] at hbad
  exact hx.not_ge (by simpa only [abs_of_pos hx0] using hbad)

private theorem small {l : ℕ} (hp : l.Prime) (hm : l % 14 = 1) (hl : l < 14*9) :
    l = 29 ∨ l = 43 ∨ l = 71 ∨ l = 113 := by
  let i := l / 14
  have hi : i < 9 := by dsimp [i]; omega
  have he : l = 14*i+1 := by dsimp [i]; omega
  rw [he] at hp ⊢
  revert hp
  interval_cases i <;> decide

theorem trivial_seven_6 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 6) :
    IsTrivialSolution x y z ε 6 := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨hb,hu⟩ := SevenMore.solution_box hs (by decide) hn
  obtain ⟨X,Y,h,_,he,_,hy,_⟩ := hs.normalization hn
  rw [← he] at hb
  rcases split_base h hy hb.le hu clear6 (by decide) with
    ⟨l,hp,hm,hl,hz⟩ | ⟨l,k,hp,hk,hm,hm',hle,hl,hd⟩
  · rcases small hp hm hl with rfl|rfl|rfl|rfl
    · exact reject_single (A := 1000) h hy hp (by decide) hz (by decide) (by decide)
        0x398000000000000000000000000000001fd0000000000000000000000000000025f000000000000000000000000000001750000000000000000000000000000024d0000000000000000000000000000017e00000000000000000000000004bbbce8 (by decide +kernel)
    · exact reject_single (A := 1000) h hy hp (by decide) hz (by decide) (by decide)
        0x2af000000000000000000000000000001d7000000000000000000000000000000bb000000000000000000000000000002620000000000000000000000000000030c000000000000000000000000000000c70000000000000000000000005eab3542 (by decide +kernel)
    · exact reject_single (A := 1000) h hy hp (by decide) hz (by decide) (by decide)
        0x18e0000000000000000000000000000023b000000000000000000000000000000c1000000000000000000000000000002390000000000000000000000000000034400000000000000000000000000000005000000000000000000000011e6a96bf4 (by decide +kernel)
    · exact reject_single (A := 1000) h hy hp (by decide) hz (by decide) (by decide)
        0x11600000000000000000000000000000049000000000000000000000000000000b6000000000000000000000000000000180000000000000000000000000000016a000000000000000000000000000000b10000000000000000000000f1003e1af1 (by decide +kernel)
  · rcases small hp hm (hle.trans_lt hl) with rfl|rfl|rfl|rfl <;>
      rcases small hk hm' hl with rfl|rfl|rfl|rfl
    · exact reject_square h hy hb.le hp (by decide) hd
        0x1adfd0000000000000000000000000003d54c0000000000000000000000000001b4a500000000000000000000000000002e9100000000000000000000000000005f980000000000000000000000000003d615000000000000000001aa4243c3e3f6e9 (by decide +kernel)
    · exact reject_pair h hy hb hp (by decide) hk (by decide) hd
        79412456 1588278594 667328584623666702 (by decide +kernel)
    · exact reject_pair h hy hb hp (by decide) hk (by decide) hd
        79412456 76884306932 10137083896695612449 (by decide +kernel)
    · exact reject_pair h hy hb hp (by decide) hk (by decide) hd
        79412456 1035091188465 364642654814892571407 (by decide +kernel)
    · omega
    · exact reject_square h hy hb.le hp (by decide) hd
        0x3d2260000000000000000000000000004dd040000000000000000000000000003ce4e000000000000000000000000000151170000000000000000000000000001c64500000000000000000000000000027f990000000000000000fe9db08a7a7cbd40 (by decide +kernel)
    · exact reject_pair h hy hb hp (by decide) hk (by decide) hd
        1588278594 76884306932 734960746357505772012 (by decide +kernel)
    · exact reject_pair h hy hb hp (by decide) hk (by decide) hd
        1588278594 1035091188465 2296636161205655239491 (by decide +kernel)
    · omega
    · omega
    · exact reject_square h hy hb.le hp (by decide) hd
        0xf3230000000000000000000000000002649d000000000000000000000000000221ec0000000000000000000000000001b94a000000000000000000000000000171e40000000000000000000000000002828d00000000000000e8d15efb2e6ff7ffce (by decide +kernel)
    · exact reject_pair h hy hb hp (by decide) hk (by decide) hd
        76884306932 1035091188465 236044905519040065633043 (by decide +kernel)
    · omega
    · omega
    · omega
    · exact reject_square h hy hb.le hp (by decide) hd
        0x2fbf00000000000000000000000000000f2b10000000000000000000000000001a9b60000000000000000000000000000a47a00000000000000000000000000030ed2000000000000000000000000000189e700000000000276a5876683ad0b289e1a (by decide +kernel)

end CyclotomicForms.Section8