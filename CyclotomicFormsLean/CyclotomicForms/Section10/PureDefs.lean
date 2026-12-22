import CyclotomicForms.Section9.FifthComplete

/-! The signed square-root ratios for the sharper fifth-power estimate. -/
namespace CyclotomicForms.Section10
open OAI.NumberTheory.Beal.Cyclic Section2
noncomputable section

def signedV (v : Fin 4 → Qbar) (j : Fin 4 × Bool) : Qbar :=
  if j.2 then v j.1 else -v j.1

def plainU (u : Fin 4 → Qbar) (j : Fin 4 × Bool) : Qbar := u j.1

def pureGain (z : ℤ) (ℓ : ℕ) : ℝ :=
  0.5679 * (5 * (z.natAbs.factorization ℓ : ℝ)) / 4 -
  (if ℓ = 2 then 1 else 0) - (if ℓ = 5 then 3/4 else 0)

end
end CyclotomicForms.Section10
