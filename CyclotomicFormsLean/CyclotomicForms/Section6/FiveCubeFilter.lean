import CyclotomicForms.Section11.ResidueRing

/-!
# §6. Cubic powers in the fifth cyclotomic field modulo nine

The four coefficients modulo three determine the cube modulo nine.
We keep the sixteen primitive signed residue pairs, then project them
to linear congruences. Both twists occur in the local table.
-/
namespace CyclotomicForms.Section6
open Section11.Residue

namespace FiveCubeFilter

/-- Simultaneous sign on a residue pair modulo nine. -/
def point (x y r s : ℤ) : Prop :=
  (x % 9 = r % 9 ∧ y % 9 = s % 9) ∨
  (x % 9 = (-r) % 9 ∧ y % 9 = (-s) % 9)

/-- All primitive pairs for the four surviving choices of the unit and twist. -/
def rows (ε k : ℕ) (x y : ℤ) : Prop :=
  (ε = 0 ∧ k = 0 ∧ (point x y 1 0 ∨ point x y 0 1)) ∨
  (ε = 0 ∧ k = 1 ∧ (point x y 1 1 ∨ point x y 2 (-2))) ∨
  (ε = 1 ∧ k = 0 ∧ (point x y 4 4 ∨ point x y 1 (-1))) ∨
  (ε = 1 ∧ k = 2 ∧ (point x y 4 0 ∨ point x y 0 4))

private instance (ε k : ℕ) (x y : ℤ) : Decidable (rows ε k x y) := by
  unfold rows point
  infer_instance

set_option maxHeartbeats 2000000 in
private theorem table : ∀ (ε : Fin 2) (k a b c d : Fin 3),
    let u : V := ⟨a,b,c,d⟩
    let v := (V.factor ε.val k.val).prod (u.power 3)
    9 ∣ v.c → 9 ∣ v.d → (3 ∣ v.a ∧ 3 ∣ v.b) ∨ rows ε.val k.val v.a v.b := by
  decide +kernel

private def correction (b t : V) : V :=
  ((b.power 2).prod t).plus (((b.prod (t.power 2)).plus (t.power 3)).scale 3)

private theorem lift_at {w : ℂ} (hw : IsPrimitiveRoot w 5) (b t : V) :
    (b.atRoot w + 3 * t.atRoot w)^3 =
      (b.power 3).atRoot w + 9 * (correction b t).atRoot w := by
  simp only [correction, plus_at, scale_at, prod_at hw, power_at hw]
  push_cast
  ring

private def rem3 (n : ℤ) : Fin 3 := ⟨(n % 3).toNat, by omega⟩
private def residues (a : Fin 4 → ℤ) : V :=
  ⟨rem3 (a 0), rem3 (a 1), rem3 (a 2), rem3 (a 3)⟩
private def quotient (a : Fin 4 → ℤ) : V :=
  ⟨a 0 / 3, a 1 / 3, a 2 / 3, a 3 / 3⟩

private theorem split_coeffs (a : Fin 4 → ℤ) :
    ofCoeffs a = (residues a).plus ((quotient a).scale 3) := by
  simp only [ofCoeffs, residues, rem3, V.plus, quotient, V.scale, V.mk.injEq]
  omega

private theorem lift9 {x y : ℤ} {ε k : ℕ} {a : Fin 4 → ℤ}
    (rep : ∃ ζ : ℂ, IsPrimitiveRoot ζ 5 ∧ ∀ i : Fin 4, let w := ζ ^ (i.val + 1)
      (x : ℂ) + w * y = (1 - w) ^ ε * (1 + w) ^ k * Section11.evalBeta a w ^ 3) :
    ∃ t : V, V.mk x y 0 0 =
      ((V.factor ε k).prod ((residues a).power 3)).plus (t.scale 9) := by
  obtain ⟨ζ, hζ, he⟩ := rep
  refine ⟨(V.factor ε k).prod (correction (residues a) (quotient a)), ext_at hζ ?_⟩
  intro i
  have hw := hζ.pow_of_coprime (i.val + 1) (by fin_cases i <;> decide)
  have hxy := he i
  dsimp only at hxy
  have ha : (V.mk x y 0 0).atRoot (ζ^(i.val+1)) =
      (x : ℂ) + ζ^(i.val+1) * y := by simp [V.atRoot, mul_comm]
  rw [ha, hxy, ← ofCoeffs_at, split_coeffs, plus_at, scale_at]
  simp only [Int.cast_ofNat, lift_at hw, plus_at, scale_at, prod_at hw,
    factor_at hw, zpow_natCast, power_at hw]
  ring

private theorem transfer {x y z : ℤ} {ε k : ℕ} {v t : V}
    (hs : IsSolution 5 x y z ε 3) (he : V.mk x y 0 0 = v.plus (t.scale 9))
    (ht : 9 ∣ v.c → 9 ∣ v.d → (3 ∣ v.a ∧ 3 ∣ v.b) ∨ rows ε k v.a v.b) :
    rows ε k x y := by
  simp only [V.plus, V.scale, V.mk.injEq] at he
  rcases ht (by omega) (by omega) with h | h
  · have hu := (Int.isCoprime_iff_gcd_eq_one.mpr hs.hcop).isUnit_of_dvd'
      (x := 3) (by omega) (by omega)
    norm_num [Int.isUnit_iff] at hu
  · have hx : x % 9 = v.a % 9 := by omega
    have hy : y % 9 = v.b % 9 := by omega
    simpa only [rows, point, hx, hy] using h

end FiveCubeFilter

open FiveCubeFilter

theorem cube_filter_exact {x y z : ℤ} {ε k : ℕ} {a : Fin 4 → ℤ}
    (hs : IsSolution 5 x y z ε 3) (hk : k < 3)
    (rep : ∃ ζ : ℂ, IsPrimitiveRoot ζ 5 ∧ ∀ i : Fin 4, let w := ζ ^ (i.val + 1)
      (x : ℂ) + w * y = (1 - w) ^ ε * (1 + w) ^ k * Section11.evalBeta a w ^ 3) :
    rows ε k x y := by
  obtain ⟨t, he⟩ := lift9 rep
  have hε := hs.hε
  exact transfer hs he (table ⟨ε, by omega⟩ ⟨k, hk⟩
    (rem3 (a 0)) (rem3 (a 1)) (rem3 (a 2)) (rem3 (a 3)))

theorem cube_filter {x y z : ℤ} {ε k : ℕ} {a : Fin 4 → ℤ}
    (hs : IsSolution 5 x y z ε 3) (hk : k < 3)
    (rep : ∃ ζ : ℂ, IsPrimitiveRoot ζ 5 ∧ ∀ i : Fin 4, let w := ζ ^ (i.val + 1)
      (x : ℂ) + w * y = (1 - w) ^ ε * (1 + w) ^ k * Section11.evalBeta a w ^ 3) :
    (ε = 0 ∧ k = 0 ∧ (9 ∣ x ∨ 9 ∣ y)) ∨
    (ε = 0 ∧ k = 1 ∧ (9 ∣ x - y ∨ 9 ∣ x + y)) ∨
    (ε = 1 ∧ k = 0 ∧ (9 ∣ x - y ∨ 9 ∣ x + y)) ∨
    (ε = 1 ∧ k = 2 ∧ (9 ∣ x ∨ 9 ∣ y)) := by
  rcases cube_filter_exact hs hk rep with ⟨he, h, hp⟩ | ⟨he, h, hp⟩ |
    ⟨he, h, hp⟩ | ⟨he, h, hp⟩
  · exact Or.inl ⟨he, h, by unfold point at hp; omega⟩
  · exact Or.inr (Or.inl ⟨he, h, by unfold point at hp; omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨he, h, by unfold point at hp; omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨he, h, by unfold point at hp; omega⟩))

end CyclotomicForms.Section6
