import CyclotomicForms.Section8.CubeSplitCoverage
import CyclotomicForms.Section8.CubeSplitLocal
import CyclotomicForms.Section8.CubeImprovedBounds
import CyclotomicForms.Section8.CubeTwistAll
import CyclotomicForms.Section8.CubeAxisAll
import CyclotomicForms.Section8.CubePlusAll

/-! The twisted seventh-form cubic has no solution. The remaining untwisted
case has a squarefree base and must lie above the two certified boxes. -/
namespace CyclotomicForms.Section8.CubeSplit
variable {x y z : ℤ} {ε h : ℕ}

private theorem outside {c : Sieve} {L R : List (ℕ × ℕ)} {l r n : ℕ}
    (hl : Sieve.validate c.mode L c.leftData l = true)
    (hr : Sieve.validate c.mode R c.rightData r = true)
    (hcl : choices c.mode L = l) (hcr : choices c.mode R = r)
    (hsz : c.size = l) (hn : n = l*r)
    (hpL : ∀ z ∈ L, z.1 ∈ Sieve.Moduli c.mode) (hpR : ∀ z ∈ R, z.1 ∈ Sieve.Moduli c.mode)
    (hdL : ∀ z ∈ L, c.M ∣ z.2 * z.1) (hdR : ∀ z ∈ R, c.M ∣ z.2 * z.1)
    (hw : weightSum L + weightSum R ≡ 1 [MOD c.M])
    (hc : Sieve.Clear c 0 n)
    (haux : ∀ p ∈ c.aux, p ∈ splitPrimes c.mode)
    (hs : IsSolution 7 x y z ε 3) (hne : |x| ≠ |y|) (hf : Factor x y ε h)
    (he : ε = c.mode.e) (hh : h = c.mode.h) (ht : c.mode = .twist → 63 ∣ x+y) :
    (c.B:ℤ) < max |x| |y| := by
  by_contra! hm
  have ha : |x+2*y| ≤ ((3*c.B:ℕ):ℤ) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]
    push_cast
    omega
  have hb := (le_max_right |x| |y|).trans hm
  have h₁ : x+2*y ≠ y := by have := hs.add_ne_zero; omega
  have h₂ : x+2*y ≠ 2*y := by have := hs.x_ne_zero; omega
  have h₃ : x+2*y ≠ 3*y := by intro h; exact hne (congrArg abs (by omega : x = y))
  have hp := pass hs hf c.mode he hh
  exact Sieve.eliminate hl hr hcl hcr hsz hn hpL hpR hdL hdR hw hc ha hb hs.y_ne_zero h₁ h₂ h₃
    (fits_of_pass hp (fun h => by have := ht h; omega)) (fun p h => hp p (haux p h))

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem no_twist (hs : IsSolution 7 x y z 1 3) : False := by
  have hn : |x| ≠ |y| := fun he => (by decide : (1:ℕ) ≠ 0) (hs.trivial_of_abs_eq he).1
  obtain ⟨h,hh,hf,ht,_⟩ := cube_factor hs
  have h₀ : h = 0 := by omega
  subst h
  have hd := ht rfl
  have hc : (Twist.c.B:ℤ) < max |x| |y| :=
    outside Twist.left_ok Twist.right_ok (by decide +kernel) (by decide +kernel) rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) Twist.all_clear (by decide +kernel) hs hn hf rfl rfl (fun _ => by omega)
  exact (twist_bound hs hn).not_gt hc

theorem axis_lower (hs : IsSolution 7 x y z 0 3) (hn : |x| ≠ |y|) (hf : Factor x y 0 0) :
    185000000000000000 < max |x| |y| :=
  outside Axis.left_ok Axis.right_ok (by decide +kernel) (by decide +kernel) rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Axis.all_clear (by decide +kernel) hs hn hf rfl rfl (by intro h; contradiction)

theorem plus_lower (hs : IsSolution 7 x y z 0 3) (hn : |x| ≠ |y|) (hf : Factor x y 0 1) :
    400000000000000000 < max |x| |y| :=
  outside Plus.left_ok Plus.right_ok (by decide +kernel) (by decide +kernel) rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Plus.all_clear (by decide +kernel) hs hn hf rfl rfl (by intro h; contradiction)

/-- Every nontrivial solution has one of the two indicated unit classes. -/
theorem necessary (hs : IsSolution 7 x y z ε 3) (hn : |x| ≠ |y|) :
    ε = 0 ∧ Squarefree z ∧ 185000000000000000 < max |x| |y| ∧
      ((Factor x y 0 0 ∧ (9 ∣ x ∨ 9 ∣ y)) ∨
       (Factor x y 0 1 ∧ 9 ∣ x-y ∧ 400000000000000000 < max |x| |y|)) := by
  rcases hs.hε with he|he <;> subst ε
  · obtain ⟨h,hk,hf,_,hp,ha⟩ := cube_factor hs
    rcases hk with rfl|⟨_,rfl⟩
    · have hh := axis_lower hs hn hf
      exact ⟨rfl,squarefree_of_large hs hn hh,hh,.inl ⟨hf,ha rfl rfl⟩⟩
    · have hh := plus_lower hs hn hf
      have hl : 185000000000000000 < max |x| |y| := by omega
      exact ⟨rfl,squarefree_of_large hs hn hl,hl,.inr ⟨hf,hp rfl rfl,hh⟩⟩
  · exact (no_twist hs).elim

theorem squarefree (hs : IsSolution 7 x y z ε 3) : Squarefree z := by
  by_cases hn : |x| = |y|
  · have h : z^3 = 1 := (hs.trivial_of_abs_eq hn).2.2
    have hh : z = 1 := (by decide : Odd 3).pow_inj.mp (by rw [h,one_pow])
    rw [hh]
    exact squarefree_one
  exact (necessary hs hn).2.1
end CyclotomicForms.Section8.CubeSplit
