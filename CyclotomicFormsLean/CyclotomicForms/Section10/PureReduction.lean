import CyclotomicForms.Section10.NormBridge
import CyclotomicForms.Section10.FifthResidue
import CyclotomicForms.Section10.NormProduct
import CyclotomicForms.Section10.CoeffArithmetic
import CyclotomicForms.Section9.ResidualBases

/-! The two non-pure cases are excluded without assuming FifthInputs.
The pure case is expressed with the remaining norm and divisibility data. -/
namespace CyclotomicForms.Section10
variable {x y z : ℤ} {ε j k : ℕ} {v : Fin 4 → ℤ}

private theorem forms :
    2+(phi-1) = phi^2 ∧ 2-phi = (phi⁻¹)^2 ∧
    2-(phi-1) = Real.sqrt 5 / phi ∧ 2+phi = Real.sqrt 5 * phi := by
  have hp : 0 < phi := by unfold phi; positivity
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hinv : phi⁻¹ = phi-1 := by
    apply inv_eq_of_mul_eq_one_right
    unfold phi
    linear_combination hs / 4
  rw [hinv]
  refine ⟨?_,?_,(eq_div_iff hp.ne').mpr ?_,?_⟩ <;> unfold phi
  · linear_combination -hs / 4
  · linear_combination -hs / 4
  · linear_combination -hs / 4
  · linear_combination -hs / 2

private theorem pure_of_factor (hf : FifthFactor x y j 0 0 v) :
    PureNorm x y (numA v) (numB v) := by
  simpa [PureNorm] using hf.norm_pair

private theorem unit_of_factor (hf : FifthFactor x y j 1 0 v) :
    UnitNorm x y (numA v) (numB v) := by
  simpa only [UnitNorm,pow_zero,pow_one,one_mul,forms.1,forms.2.1] using hf.norm_pair

private theorem lambda_of_factor (hf : FifthFactor x y j 0 1 v) :
    LambdaNorm x y (numA v) (numB v) := by
  simpa only [LambdaNorm,pow_zero,pow_one,mul_one,forms.2.2.1,forms.2.2.2] using hf.norm_pair

/-- Both pure projective classes have the same pair of relative norms. -/
theorem fifth_norm_cases (hs : IsSolution 5 x y z ε 5) :
    ∃ a b : ℤ, Coefficients a b ∧ a^2-5*b^2 = 4*|z| ∧
      ((ε = 0 ∧ PureNorm x y a b ∧ (25 ∣ y ∨ 25 ∣ x)) ∨
       (ε = 0 ∧ UnitNorm x y a b) ∨ (ε = 1 ∧ LambdaNorm x y a b)) := by
  obtain ⟨j,k,v,hj,hk,hf⟩ := fifth_descent hs
  let a := numA v
  let b := numB v
  have h : (ε = 0 ∧ PureNorm x y a b ∧ (25 ∣ y ∨ 25 ∣ x)) ∨
      (ε = 0 ∧ UnitNorm x y a b) ∨ (ε = 1 ∧ LambdaNorm x y a b) := by
    rcases fifth_filter hs hj hk hf with ⟨rfl,rfl,_,hy⟩|⟨rfl,rfl,_,hx⟩|
      ⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_,_⟩
    · exact .inl ⟨rfl,pure_of_factor hf,.inl hy⟩
    · exact .inl ⟨rfl,pure_of_factor hf,.inr hx⟩
    · exact .inr (.inl ⟨rfl,unit_of_factor hf⟩)
    · exact .inr (.inr ⟨rfl,lambda_of_factor hf⟩)
  obtain ⟨ha,he⟩ := norm_numerator (a := a) (b := b) hs (by tauto)
  exact ⟨a,b,coefficients_of_norm hs ha he (by tauto),he,h⟩

/-- The only possible nontrivial solutions are pure, with the twist zero. -/
theorem fifth_pure_only (hs : IsSolution 5 x y z ε 5) (hn : |x| ≠ |y|) :
    ε = 0 ∧ ∃ a b : ℤ, Coefficients a b ∧ a^2-5*b^2 = 4*|z| ∧
      PureNorm x y a b ∧ (25 ∣ y ∨ 25 ∣ x) := by
  obtain ⟨a,b,hc,he,h⟩ := fifth_norm_cases hs
  rcases h with ⟨hε,hp,hd⟩|hu
  · exact ⟨hε,a,b,hc,he,hp,hd⟩
  have hh : Real.log (max |x| |y| : ℤ) < 145.52 := by
    simpa [Section9.logCap] using Section9.quintic_height hs hn (by decide)
  push_cast at hh
  exact (exclude_nonpure hc hn (by tauto) hh).elim

theorem fifth_no_twist (hs : IsSolution 5 x y z 1 5) : False := by
  by_cases hn : |x| = |y|
  · have hx := (hs.trivial_of_abs_eq hn).1
    contradiction
  · have hx := (fifth_pure_only hs hn).1
    contradiction

private theorem pure_swap {a b : ℤ} (h : PureNorm x y a b) : PureNorm y x a b := by
  rwa [PureNorm, show A y x = A x y by unfold A; ring, show B y x = B x y by unfold B; ring]

/-- The descent field of FifthInputs is now proved, including primitive coefficients. -/
theorem verified_fifth_descent (hs : IsSolution 5 x y z ε 5) (hy : |y| < x) :
    ∃ a b : ℤ, Coefficients a b ∧
      ((UnitNorm x y a b ∨ LambdaNorm x y a b) ∨
        (ε = 0 ∧ ((PureNorm x y a b ∧ 25 ∣ y) ∨ (PureNorm y x a b ∧ 25 ∣ x)))) := by
  obtain ⟨he,a,b,hc,_,h,hd⟩ := fifth_pure_only hs (hy.trans_le (le_abs_self _)).ne'
  refine ⟨a,b,hc,.inr ⟨he,?_⟩⟩
  exact hd.imp (fun h1 ↦ ⟨h,h1⟩) (fun h2 ↦ ⟨pure_swap h,h2⟩)

theorem fifth_remaining (hs : IsSolution 5 x y z ε 5) (hn : |x| ≠ |y|) :
    ε = 0 ∧ 100000 < |z| ∧ |z| < 14 * 10^48 ∧
    ∃ a b : ℤ, Coefficients a b ∧ a^2-5*b^2 = 4*|z| ∧
      PureNorm x y a b ∧ (25 ∣ y ∨ 25 ∣ x) ∧ b ≠ 0 ∧ 5 ∣ b := by
  obtain ⟨rfl,a,b,hc,he,hp,hd⟩ := fifth_pure_only hs hn
  have hlim := Section9.remaining_base_interval hs hn (.inl rfl)
  refine ⟨rfl,hlim.1,hlim.2,a,b,hc,he,hp,hd,hp.nonzero hs.x_ne_zero hs.y_ne_zero,?_⟩
  rcases hd with h | h
  · exact hp.five_dvd hc.unit5 h
  · exact (pure_swap hp).five_dvd hc.unit5 h

end CyclotomicForms.Section10
