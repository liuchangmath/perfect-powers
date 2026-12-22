import CyclotomicForms.Section10.PureArchBounds
import CyclotomicForms.Section2.Applications
import CyclotomicForms.Section9.FifthOrbit
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Balancing the two complex-conjugate pairs by roots of cyclotomic units.
All finite absolute values of the scaling factor remain one. -/
namespace CyclotomicForms.Section10
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
namespace PureArch

private theorem cyclotomic_unit {K : Type*} [Field K] {t : K}
    (ht : IsPrimitiveRoot t 5) : (1+t)*(-(t+t^3)) = 1 := by
  have h : 1+t+t^2+t^3+t^4 = 0 := by
    simpa [Finset.sum_range_succ] using ht.geom_sum_eq_zero (by decide)
  linear_combination -h

private theorem finite_norm {p : Nat.Primes} {t : PadicAlgCl p.val}
    (ht : IsPrimitiveRoot t 5) : ‖1+t‖ = 1 := by
  have ht' : ‖t‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (5:ℕ) ≠ 0)).mp
    rw [← norm_pow, ht.pow_eq_one, norm_one, one_pow]
  have hh : ‖-(t+t^3)‖ ≤ 1 := by
    rw [norm_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    simp [ht', norm_pow]
  apply le_antisymm
  · apply (IsUltrametricDist.norm_add_le_max _ _).trans
    simp [ht']
  · calc
      1 = ‖1+t‖ * ‖-(t+t^3)‖ := by rw [← norm_mul, cyclotomic_unit ht, norm_one]
      _ ≤ ‖1+t‖ := mul_le_of_le_one_right (norm_nonneg _) hh

private theorem scaled_log {α u v t : ℂ} {k : ℤ} (ha : α^10000 = (1+t)^k) (ha0 : α ≠ 0)
    (h : 0 < ‖v‖ + ‖u‖) :
    log (‖α*v‖ + ‖α*u‖) = log (‖v‖ + ‖u‖) + k * log ‖1+t‖ / 10000 := by
  have hlog := congrArg (fun x : ℂ => log ‖x‖) ha
  rw [norm_pow, norm_zpow, log_pow, log_zpow] at hlog
  push_cast at hlog
  rw [norm_mul, norm_mul, ← mul_add, log_mul (norm_ne_zero_iff.mpr ha0) h.ne']
  linarith only [hlog]

end PureArch

open PureArch

theorem pure_arch {X y z : ℤ} {w : Qbar} {u v : Fin 4 → Qbar}
    (hs : IsSolution 5 X y z 0 5) (hy : |y| < X) (hw : IsPrimitiveRoot w 5)
    (hu : ∀ i, let t := w^(i.val+1); (u i)^2 = -(t * (1+t) * ((X:Qbar)+y*t^2)))
    (hv : ∀ i, let t := w^(i.val+1); (v i)^2 = -t * ((X:Qbar)+y*t^3)) :
    ∃ α : Fin 4 → Qbar, (∀ i, α i ≠ 0) ∧
      (∀ i (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val), ‖σ (α i)‖ = 1) ∧
      ∀ i (σ : Qbar →+* ℂ), log (‖σ (α i * v i)‖ + ‖σ (α i * u i)‖) ≤
        5 * log (|z| : ℤ) / 8 + log 2 + 0.0074 := by
  obtain ⟨k,hup,hdn⟩ := rounded hs
  let t (i : Fin 4) := w^(i.val+1)
  have ht (i) : IsPrimitiveRoot (t i) 5 := Section9.orb_prim hw i
  choose α hα using fun i => IsAlgClosed.exists_pow_nat_eq ((1+t i)^k) (by decide : 0 < 10000)
  have hn (i) : α i ≠ 0 := by
    have h1 : 1+t i ≠ 0 := left_ne_zero_of_mul ((cyclotomic_unit (ht i)).trans_ne one_ne_zero)
    have h2 := zpow_ne_zero k h1
    rw [← hα i] at h2
    exact fun h => h2 (by rw [h,zero_pow (by decide : (10000 : ℕ) ≠ 0)])
  refine ⟨α, hn, ?_, ?_⟩
  · intro i p σ
    have h := finite_norm (p := p) ((ht i).map_of_injective σ.injective)
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (10000:ℕ) ≠ 0)).mp
    rw [← norm_pow, ← map_pow, hα i, map_zpow₀, map_add, map_one,
      norm_zpow, h, one_zpow, one_pow]
  · intro i σ
    have hu' : (σ (u i))^2 = -(σ (t i) * (1+σ (t i)) * ((X:ℂ)+y*σ (t i)^2)) := by
      rw [← map_pow, hu i]
      simp only [map_neg,map_mul,map_add,map_one,map_intCast,map_pow,t]
    have hv' : (σ (v i))^2 = -σ (t i) * ((X:ℂ)+y*σ (t i)^3) := by
      rw [← map_pow, hv i]
      simp only [map_neg,map_mul,map_add,map_intCast,map_pow,t]
    have ha' : σ (α i)^10000 = (1+σ (t i))^k := by
      rw [← map_pow, hα i, map_zpow₀, map_add, map_one]
    have ha0 : σ (α i) ≠ 0 := by simpa only [map_zero] using σ.injective.ne (hn i)
    obtain ⟨hpos,hcase⟩ := alternatives ((abs_nonneg _).trans_lt hy).ne'
      ((ht i).map_of_injective σ.injective) hu' hv'
    rw [map_mul, map_mul, scaled_log ha' ha0 hpos]
    rcases hcase with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂]
      exact hup
    · rw [h₁,h₂, log_inv, mul_neg, neg_div, ← sub_eq_add_neg]
      exact hdn

end CyclotomicForms.Section10

