import CyclotomicForms.Section6.NinthDescent

/-!
# The ninth-power rows modulo 27

For β = b + 3t, the binomial expansion of β⁹ gives b⁹ modulo 27.
The kernel checks both twists, the nine exponents and all 3^4
residue vectors in the integral power basis.
-/
namespace CyclotomicForms.Section6
open Section11.Residue
namespace Ninth

def allowed (ε : ℕ) (k x y : ℤ) : Prop :=
  (ε = 0 ∧ k = 0 ∧ (27 ∣ x ∨ 27 ∣ y)) ∨
  (ε = 0 ∧ k = 1 ∧ 27 ∣ x-y) ∨
  (ε = 0 ∧ k = 4 ∧ 27 ∣ x+y) ∨
  (ε = 1 ∧ k = 0 ∧ 27 ∣ x+y) ∨
  (ε = 1 ∧ k = -4 ∧ (27 ∣ x ∨ 27 ∣ y)) ∨
  (ε = 1 ∧ k = -3 ∧ 27 ∣ x-y)

instance (ε : ℕ) (k x y : ℤ) : Decidable (allowed ε k x y) := by
  unfold allowed
  infer_instance

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem table : ∀ (ε : Fin 2) (j : Fin 9) (a b c d : Fin 3),
    let k := (j.val : ℤ)-4
    let u : V := ⟨a,b,c,d⟩
    let v := (V.factor ε.val k).prod (u.power 9)
    27 ∣ v.c → 27 ∣ v.d → (3 ∣ v.a ∧ 3 ∣ v.b) ∨ allowed ε.val k v.a v.b := by
  decide +kernel

private def term (b t : V) (i j : ℕ) (n : ℤ) : V :=
  ((b.power i).prod (t.power j)).scale n

private def correction (b t : V) : V :=
  (term b t 8 1 1).plus <|
  (term b t 7 2 12).plus <|
  (term b t 6 3 84).plus <|
  (term b t 5 4 378).plus <|
  (term b t 4 5 1134).plus <|
  (term b t 3 6 2268).plus <|
  (term b t 2 7 2916).plus <|
  (term b t 1 8 2187).plus (term b t 0 9 729)

private theorem lift_at {w : ℂ} (hw : IsPrimitiveRoot w 5) (b t : V) :
    (b.atRoot w + 3*t.atRoot w)^9 =
    (b.power 9).atRoot w + 27*(correction b t).atRoot w := by
  simp only [correction, term, plus_at, scale_at, prod_at hw, power_at hw]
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

private theorem lift27 {x y k : ℤ} {ε : ℕ} {a : Fin 4 → ℤ}
    (h : V.mk x y 0 0 = (V.factor ε k).prod ((ofCoeffs a).power 9)) :
    ∃ t : V, V.mk x y 0 0 =
      ((V.factor ε k).prod ((residues a).power 9)).plus (t.scale 27) := by
  have hζ := Complex.isPrimitiveRoot_exp 5 (by decide)
  refine ⟨(V.factor ε k).prod (correction (residues a) (quotient a)), ext_at hζ ?_⟩
  intro i
  have hw := hζ.pow_of_coprime (i.val + 1) (by fin_cases i <;> decide)
  rw [h, prod_at hw, power_at hw, split_coeffs, plus_at, scale_at, Int.cast_ofNat,
    lift_at hw, plus_at, scale_at, prod_at hw, prod_at hw, Int.cast_ofNat]
  ring

private theorem of_coordinates {x y z k : ℤ} {ε : ℕ} {v : Fin 4 → ℤ}
    (hs : IsSolution 5 x y z ε 9) (hl : -4 ≤ k) (hu : k ≤ 4)
    (hf : V.mk x y 0 0 = (V.factor ε k).prod ((ofCoeffs v).power 9)) :
    allowed ε k x y := by
  obtain ⟨t,he⟩ := lift27 hf
  let r := (V.factor ε k).prod ((residues v).power 9)
  change V.mk x y 0 0 = r.plus (t.scale 27) at he
  simp only [V.plus, V.scale, V.mk.injEq] at he
  have hε := hs.hε
  let j : Fin 9 := ⟨(k+4).toNat, by omega⟩
  have hj : (j.val : ℤ)-4 = k := by unfold j; dsimp; omega
  have ht : 27 ∣ r.c → 27 ∣ r.d → (3 ∣ r.a ∧ 3 ∣ r.b) ∨ allowed ε k r.a r.b := by
    have h := table ⟨ε,by omega⟩ j (rem3 (v 0)) (rem3 (v 1)) (rem3 (v 2)) (rem3 (v 3))
    dsimp only at h
    rw [hj] at h
    exact h
  rcases ht (by omega) (by omega) with h|h
  · have hn := (Int.isCoprime_iff_gcd_eq_one.mpr hs.hcop).isUnit_of_dvd'
      (x := 3) (by omega) (by omega)
    norm_num [Int.isUnit_iff] at hn
  · have hx : 27 ∣ x ↔ 27 ∣ r.a := by omega
    have hy : 27 ∣ y ↔ 27 ∣ r.b := by omega
    have hsub : 27 ∣ x-y ↔ 27 ∣ r.a-r.b := by omega
    have hadd : 27 ∣ x+y ↔ 27 ∣ r.a+r.b := by omega
    simpa only [allowed, hx, hy, hsub, hadd] using h

end Ninth

theorem ninth_rows {x y z k : ℤ} {ε : ℕ} {v : Fin 4 → ℤ}
    (hs : IsSolution 5 x y z ε 9) (hl : -4 ≤ k) (hu : k ≤ 4)
    (hf : NinthFactor x y k ε v) : Ninth.allowed ε k x y :=
  Ninth.of_coordinates hs hl hu (ninth_coordinates hf)

end CyclotomicForms.Section6
