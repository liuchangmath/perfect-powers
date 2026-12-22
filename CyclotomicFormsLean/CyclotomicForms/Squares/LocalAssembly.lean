import CyclotomicForms.Squares.LocalConstruct
import CyclotomicForms.Squares.LocalFour
import CyclotomicForms.Squares.LocalNear

/-! Assemble the dyadic statements from the specified places and their
two parameter residues. Only the half and the Kummer cover are supplied
separately as global input. -/
namespace CyclotomicForms.SquareDescent
open SevenSquareHalf WeierstrassCurve.Affine

variable {K ι : Type*} [Field K] [CharZero K] [DecidableEq K] {a b : K}

noncomputable def Arithmetic.ofPlaces {k : ι → Type*} [∀ i, Field (k i)]
    {v : ∀ i, Place K (k i)} (L : ∀ i, LocalParams a b (v i)) (base : ι)
    {yP : K} (hP : (E a b).Nonsingular 1 yP) (R : (E a b).Point)
    (half : (2:ℕ) • R = Point.some 1 yP hP)
    (cover : ∀ S, TorsionClass S ∨ TorsionClass (S-R) ∨
      ∃ i, (v i).depth ((2:ℕ) • S)=1 ∧ (L i).safe ((2:ℕ) • S)) :
    Arithmetic ι a b where
  ha := (L base).ha
  hb := (L base).hb
  hab := (L base).hab
  yP := yP
  nonsing := hP
  R := R
  half := half
  irrational := (L base).irrational
  base := base
  depth := fun i ↦ (v i).depth
  safe := fun i ↦ (L i).safe
  cover := cover
  four := fun i ↦ (L i).four
  double := fun i ↦ (L i).double
  pivot := ⟨lt_of_lt_of_eq zero_lt_one ((L base).pivot hP).1.symm,((L base).pivot hP).2⟩
  shift := (L base).shift hP
  away := fun i ↦ (L i).away
  near := fun i ↦ (L i).near hP
end CyclotomicForms.SquareDescent
