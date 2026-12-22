import CyclotomicForms.Squares.GlobalExtract
import CyclotomicForms.Squares.LocalParameters

namespace CyclotomicForms.SquareDescent
open NumberField SquareField

variable {p : ℕ} [NeZero p] [Fact p.Prime] [IsPrincipalIdealRing (𝓞 (K p))]
local notation "R" => 𝓞 (K p)
local notation "ι" => algebraMap (𝓞 (K p)) (K p)

theorem Coeffs.ready [DecidableEq (K p)] {hp : 2 < p} {s α β : R}
    (C : Coeffs (t p hp) s α β) (T : Tests (4*α^2-1))
    (hπ : Prime (2-t p hp))
    (ha : s = (t p hp)^2-2 ∨ 3 < p ∧ s = (t p hp)^3-3*t p hp)
    {i : Type} (H : Nonempty (Arithmetic i (ι (4*α^2-1)) (ι (4*β^2-1)))) (ε : ℕ) :
    Ready p ε :=
  ⟨K p,i,inferInstance,inferInstance,inferInstance,_,_,_,_,C.full_extract T hπ ha ε,H⟩

theorem Coeffs.inert {hp : 2 < p} {α β : R}
    (C : Coeffs (t p hp) ((t p hp)^2-2) α β) (T : Tests (4*α^2-1))
    (hπ : Prime (2-t p hp)) (hd : Prime (2:R) ∧
      ∀ (k : Type) [Field k] (f : R →+* k), (2:k)=0 → InertRoot (f (t p hp))) :
    ∀ ε, Ready p ε := by
  classical
  obtain ⟨k,_,f,v,_,_,hv⟩ := residue_place hd.1 (w := 1) ⟨0,1,by ring⟩ (mul_one _)
  let L := LocalParams.ofInert (hv (t p hp)) (hd.2 k f v.two_zero) C.left C.right
  exact C.ready T hπ (.inl rfl) ((C.frame hπ).inert_arithmetic C.roots T hd.1 L)

end CyclotomicForms.SquareDescent
