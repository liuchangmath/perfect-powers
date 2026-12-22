import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Basic

/-! Local slopes of the real norm. The negative row uses the slope of −b/a. -/
namespace CyclotomicForms.Section6.NinthNorm

def residues (axisRow : Bool) (p : ℕ) : List ℕ :=
  if axisRow then
    match p with
    | 179 => [0, 15, 35, 164]
    | 449 => [0, 97, 352, 392]
    | 719 => [0, 79, 89, 109, 116, 420, 610, 687]
    | 1259 => [0, 4, 40, 71, 310, 646, 867, 1098, 1219]
    | 1439 => [0, 82, 115, 229, 306, 379, 431, 595, 1008, 1032, 1422, 1438]
    | 809 => [0, 59, 65, 132, 165, 192, 451, 479, 617, 642, 701, 749]
    | 359 => [0, 155, 204, 276, 343, 356]
    | 269 => [0, 23, 26, 53, 57, 95, 216, 241]
    | _ => []
  else
    match p with
    | 179 => [0, 104, 144, 164]
    | 449 => [0, 57, 60, 97]
    | 719 => [0, 27, 89, 109, 201, 253, 299, 335]
    | 1259 => [0, 242, 405, 485, 504, 705, 730, 949, 1219]
    | 1439 => [0, 37, 267, 487, 500, 544, 564, 701, 1008, 1121, 1154, 1210]
    | 809 => [0, 95, 136, 256, 466, 475, 492, 522, 617, 695, 702, 744]
    | 359 => [0, 83, 150, 155, 314, 324]
    | 269 => [0, 9, 27, 31, 53, 235, 243, 261]
    | _ => []

def Pass (axisRow : Bool) (a b : ℤ) (p : ℕ) : Prop :=
  IsCoprime a (p : ℤ) ∧ ∃ r ∈ residues axisRow p, a * (r:ℤ) ≡ b [ZMOD (p : ℤ)]

end CyclotomicForms.Section6.NinthNorm
