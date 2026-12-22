import CyclotomicForms.Section11.ResidueRing

/-! Lifting one residue modulo 7 gives a well-defined seventh power modulo 49.
Use an explicit binomial expansion in the integral power basis. -/
namespace CyclotomicForms.Section11.Residue

private def term (b t : V) (i j : ℕ) (n : ℤ) : V :=
  ((b.power i).prod (t.power j)).scale n

private def correction (b t : V) : V :=
  (term b t 6 1 1).plus <|
  (term b t 5 2 21).plus <|
  (term b t 4 3 245).plus <|
  (term b t 3 4 1715).plus <|
  (term b t 2 5 7203).plus <|
  (term b t 1 6 16807).plus (term b t 0 7 16807)

private theorem lift_at {w : ℂ} (hw : IsPrimitiveRoot w 5) (b t : V) :
    (b.atRoot w + 7*t.atRoot w)^7 =
    b.seven.atRoot w + 49*(correction b t).atRoot w := by
  simp only [correction,term,plus_at,scale_at,prod_at hw,power_at hw,seven_at hw]
  push_cast
  ring

def rem7 (n : ℤ) : Fin 7 := ⟨(n%7).toNat,by omega⟩

def residues (a : Fin 4 → ℤ) : V :=
  ⟨rem7 (a 0),rem7 (a 1),rem7 (a 2),rem7 (a 3)⟩

private def quotient (a : Fin 4 → ℤ) : V :=
  ⟨a 0 / 7, a 1 / 7, a 2 / 7, a 3 / 7⟩

private theorem split_coeffs (a : Fin 4 → ℤ) :
    ofCoeffs a = (residues a).plus ((quotient a).scale 7) := by
  simp only [ofCoeffs,residues,rem7,V.plus,quotient,V.scale,V.mk.injEq]
  omega

theorem lift49 {x y k : ℤ} {ε : ℕ} {a : Fin 4 → ℤ}
    (h : SeventhFactor x y k ε a) :
    ∃ t : V, V.mk x y 0 0 =
      ((V.factor ε k).prod (residues a).seven).plus (t.scale 49) := by
  obtain ⟨ζ,hζ,he⟩ := h
  refine ⟨(V.factor ε k).prod (correction (residues a) (quotient a)),ext_at hζ ?_⟩
  intro i
  have hw := hζ.pow_of_coprime (i.val+1) (by fin_cases i <;> decide)
  have hxy := he i
  dsimp only at hxy
  have ha : (V.mk x y 0 0).atRoot (ζ^(i.val+1)) =
      (x:ℂ)+ζ^(i.val+1)*y := by simp [V.atRoot,mul_comm]
  rw [ha,hxy,← ofCoeffs_at,split_coeffs,plus_at,scale_at]
  simp only [Int.cast_ofNat,lift_at hw,plus_at,scale_at,prod_at hw,factor_at hw]
  ring

end CyclotomicForms.Section11.Residue
