import CyclotomicForms.Section10.Elliptic
import CyclotomicForms.Section10.Pure

/-! Separate the two verified elliptic branches from the pure sieve. -/
namespace CyclotomicForms.Section10

structure FifthInputs : Prop where
  descent : ∀ {x y z : ℤ} {ε : ℕ}, IsSolution 5 x y z ε 5 → |y| < x →
    ∃ a b : ℤ, Coefficients a b ∧
      ((UnitNorm x y a b ∨ LambdaNorm x y a b) ∨
        (ε = 0 ∧ ((PureNorm x y a b ∧ 25 ∣ y) ∨ (PureNorm y x a b ∧ 25 ∣ x))))
  pure : ∀ {x y z a b : ℤ}, IsSolution 5 x y z 0 5 → |x| ≠ |y| → 25 ∣ y →
    Coefficients a b → PureNorm x y a b →
    Real.log (max |(x:ℝ)| |(y:ℝ)|) < 145.52 → False

theorem FifthInputs.exclude {x y z : ℤ} {ε : ℕ} (d : FifthInputs)
    (hs : IsSolution 5 x y z ε 5) (hy : |y| < x) (hh : Real.log x < 145.52) : False := by
  have hn := (hy.trans_le (le_abs_self x)).ne'
  have hx : Real.log (max |(x:ℝ)| |(y:ℝ)|) < 145.52 := by
    have he : max |x| |y| = x := by
      rw [abs_of_pos ((abs_nonneg y).trans_lt hy), max_eq_left hy.le]
    have ht : Real.log (max |x| |y| : ℤ) < 145.52 := by rwa [he]
    push_cast at ht
    exact ht
  obtain ⟨a,b,hc,hp|⟨rfl,hp⟩⟩ := d.descent hs hy
  · exact exclude_nonpure hc hn hp hx
  rcases hp with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact d.pure hs hn h2 hc h1 hx
  · exact d.pure hs.swap (Ne.symm hn) h2 hc h1 (by rwa [max_comm])

end CyclotomicForms.Section10
