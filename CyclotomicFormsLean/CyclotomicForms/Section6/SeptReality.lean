import CyclotomicForms.Section6.SeptLift
import CyclotomicForms.Section6.SeptEnd

/-! The coordinates of every point of the Fermat cubic with right side 7
are real. The descent uses no assumption on the group of rational points. -/

namespace CyclotomicForms.Section6
open NumberField SevenSymmetry
local notation "R" => 𝓞 K

theorem seven_reality : SevenReality := by
  classical
  apply SeptAnti.of_no_anti
  intro a b he hk
  obtain ⟨d,δ,hd,hw,hkd,hkδ⟩ := SeptEnd.delta
  obtain ⟨A,B,C,hC,hco,h,ha,h3⟩ := SeptAnti.start hd hw hkδ he hk
  let found (n : ℕ) := ∃ x y z : R, z ≠ 0 ∧ IsCoprime x y ∧ x^3+y^3=d*z^3 ∧
    SeptLift.Swapped x y z ∧ (3:R) ∣ z ∧ (Algebra.norm ℤ z).natAbs = n
  have hf : ∃ n, found n := ⟨_,A,B,C,hC,hco,h,ha,h3,rfl⟩
  obtain ⟨u,v,w,hn,hp,heq,hr,hw3,hm⟩ := Nat.find_spec hf
  obtain ⟨c,x,y,z,ht,hs⟩ := SeptLift.swapped heq hd hn hp hr hw3
  obtain ⟨X,Y,Z,hZ,hxy,hh,hκ,hdiv,hZ3⟩ := SeptEnd.scale hd hw hkd ht.sum ht.cop
    ht.prod ht.div ht.nz hs ht.diff
  exact Nat.find_min hf (hm ▸ SeptEnd.decrease w hn Z hZ hdiv) ⟨X,Y,Z,hZ,hxy,hh,hκ,hZ3,rfl⟩

end CyclotomicForms.Section6
