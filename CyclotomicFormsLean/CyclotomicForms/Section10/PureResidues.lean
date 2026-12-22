import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Basic

/-! Local slopes of the halved coefficients for fifth powers. -/
namespace CyclotomicForms.Section10.PureCRT

def residues : ℕ → List ℕ
  | 3 => [0]
  | 19 => [0]
  | 29 => [0]
  | 59 => [0]
  | 5 => [0]
  | 751 => [0, 37, 120, 631, 714]
  | 79 => [0, 27, 45]
  | 199 => [0, 28, 66, 133]
  | 271 => [0, 59, 103, 168, 212]
  | 251 => [0, 77, 120, 131, 174]
  | 239 => [0, 3, 14, 49, 71, 137]
  | 109 => [0, 11, 41, 72, 75]
  | 101 => [0, 44, 48, 53, 57]
  | 499 => [0, 7, 46, 85, 115, 198, 440, 492, 495]
  | 661 => [0, 44, 238, 316, 345, 348, 393, 439, 617, 641]
  | 421 => [0, 102, 105, 160, 190, 228, 261, 279, 316, 409]
  | 401 => [0, 52, 87, 106, 168, 191, 210, 295, 303, 331]
  | 349 => [0, 11, 105, 255, 265, 326, 331, 338]
  | _ => []

def moduli : List ℕ := [3, 19, 29, 59, 5, 751, 79, 199, 271, 251, 239, 109, 101, 499, 661, 421, 401, 349]

def Pass (a b : ℤ) (m : ℕ) : Prop :=
  IsCoprime a (m : ℤ) ∧ ∃ r ∈ residues m, a * (r:ℤ) ≡ b [ZMOD (m : ℤ)]

end CyclotomicForms.Section10.PureCRT
