import CyclotomicForms.Squares.GlobalCover
import CyclotomicForms.Squares.GlobalFields
import CyclotomicForms.Squares.FieldDyadic

/-! Both orderings of the two primes over 2 are required. -/
namespace CyclotomicForms.SquareDescent
open NumberField SquareField

local notation "T" => (t 17 (by decide))
local notation "R" => 𝓞 (K 17)
local notation "ι" => algebraMap (𝓞 (K 17)) (K 17)
local notation "a₀" => (4*(alpha17 T)^2-1)
local notation "b₀" => (4*(beta17 T)^2-1)
local notation "X₀" => ((1+2*alpha17 T)*(1+2*beta17 T))
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

set_option maxHeartbeats 2400000
variable [DecidableEq (K 17)] [IsPrincipalIdealRing (𝓞 (K 17))]

def Check17 (q w : R) (first : Bool) : Prop :=
  ∀ {k : Type} [Field k] (f : R →+* k) {v : Place (K 17) k},
    (∀ x, f x=0 ↔ q ∣ x) → (∀ x : R, v.Red (x:K 17) (f x)) →
    q*w=2 → IsCoprime q w →
    (if first then (f T)^4+f T+1=0 else (f T)^4+(f T)^3+(f T)^2+f T+1=0) →
    ∀ (L : LocalParams (ι a₀) (ι b₀) v), L.A=1/f T → L.B=1/((f T)^3+f T) →
      MixedAt a₀ b₀ X₀ q w (fun Z => v.depth Z=1 ∧ L.safe Z)

theorem split17 (M₁ : Check17 (qMinus T) (qPlus T) true)
    (M₂ : Check17 (qPlus T) (qMinus T) false) : ∀ ε, Ready 17 ε := by
  have ht := SquareDescent.relation17 T rfl
  have C := coeff17 T ht
  have hπ := prime_pi 17 (by decide)
  obtain ⟨hq,hw,hc,he⟩ := Dyadic.split17 ht norm_qPlus norm_qMinus
  have he' := (mul_comm _ _).trans he
  obtain ⟨k₁,_,f₁,v₁,_,ker₁,red₁⟩ := residue_place hq hc he
  obtain ⟨k₂,_,f₂,v₂,_,ker₂,red₂⟩ := residue_place hw hc.symm he'
  have hf₁ := Dyadic.first17 ht f₁ v₁.two_zero ((ker₁ _).mpr (dvd_refl _))
  have hf₂ := Dyadic.second17 ht f₂ v₂.two_zero ((ker₂ _).mpr (dvd_refl _))
  let L₁ := LocalParams.ofFirst (red₁ T) hf₁ C.left C.right
  let L₂ := LocalParams.ofSecond (red₂ T) hf₂ C.left C.right
  refine C.ready tests17 hπ (.inr ⟨by decide,rfl⟩)
    ((C.frame hπ).split_arithmetic C.roots tests17 hq hw he hc pos_qMinus pos_qPlus L₁ L₂ ?_ ?_)
  · exact M₁ f₁ ker₁ red₁ he hc (by simpa using hf₁) L₁ rfl rfl
  · exact M₂ f₂ ker₂ red₂ he' hc.symm (by simpa using hf₂) L₂ rfl rfl

end CyclotomicForms.SquareDescent
