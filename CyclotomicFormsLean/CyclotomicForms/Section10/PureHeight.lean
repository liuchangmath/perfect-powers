import CyclotomicForms.Section10.PureEnvelope
import CyclotomicForms.Section10.PureFlags
import CyclotomicForms.Section10.PureArch

/-! Square-cover height bound in the untwisted fifth-power case. -/
namespace CyclotomicForms.Section10
open OAI.NumberTheory.Beal.Cyclic Section9

theorem pure_height {X y z : ℤ} (hs : IsSolution 5 X y z 0 5) (hy : |y| < X) :
    Real.log X < 78.43 := by
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 5
  choose u hu using (fun i : Fin 4 =>
    IsAlgClosed.exists_pow_nat_eq (PureRatios.U X y (orb w i)) (by decide : 0 < 2))
  choose v hv using (fun i : Fin 4 =>
    IsAlgClosed.exists_pow_nat_eq (PureRatios.V X y (orb w i)) (by decide : 0 < 2))
  apply height_of_pure_envelope hs hy
  exact envelope_of_balance hs hw hu hv (pure_local hs hw hu hv) (pure_arch hs hy hw hu hv)

end CyclotomicForms.Section10
