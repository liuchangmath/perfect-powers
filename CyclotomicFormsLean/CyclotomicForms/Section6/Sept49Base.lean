import CyclotomicForms.Section6.SeptLocalThree
import CyclotomicForms.Section6.SeptPrimitive

/-! Projective congruence to the image under the order-three automorphism. -/
namespace CyclotomicForms.Section6.Sept49
open NumberField SevenSymmetry
local notation "R" => 𝓞 K

noncomputable def S : R →+* R := RingOfIntegers.mapRingHom sigma.toRingEquiv.toRingHom

def Near (n : ℕ) (A B C : R) : Prop :=
  (3:R)^n ∣ S A*B-A*S B ∧ (3:R)^n ∣ S A*C-A*S C ∧ (3:R)^n ∣ S B*C-B*S C

def RealPt (A B C : R) : Prop :=
  kappa ((A:K)/(C:K))=(A:K)/(C:K) ∧ kappa ((B:K)/(C:K))=(B:K)/(C:K)

def AntiPt (A B C : R) : Prop := kappa ((A:K)/(C:K))=(B:K)/(C:K)

end CyclotomicForms.Section6.Sept49
