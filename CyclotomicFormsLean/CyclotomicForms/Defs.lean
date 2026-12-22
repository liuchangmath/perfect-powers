import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Core definitions for *Perfect Powers in Homogeneous Prime Cyclotomic Forms*

This file locks the shared mathematical definitions and statement interfaces used across all
sections of the Lean 4 formalization:

* `F p x y`: the homogeneous prime cyclotomic form `∑_{j=0}^{p-1} (-1)^j x^{p-1-j} y^j`.
* `IsSolution p x y z ε n`: equation `(1)` of the paper.
* `IsTrivialSolution`: the trivial diagonal solutions `x = y = ±1, ε = 0, z^n = 1`.
* `EisensteinInt` and `IsEisensteinParam`: Theorem 1.1(1) (`p = 3`).
* `E0`, `E1`, `E0_P`, `E0_T`, `E1_T`, and `IsExceptionalSquare`: Theorem 1.1(3) (`p = 5, n = 2, ε = 0`).
* `ratHeight` and `logRatHeight`: multiplicative and logarithmic Weil height on `ℚ`.
-/

namespace CyclotomicForms

open scoped BigOperators

/-- The homogeneous prime cyclotomic form
`F_p(x, y) = ∑_{j=0}^{p-1} (-1)^j x^{p-1-j} y^j`. -/
def F (p : ℕ) (x y : ℤ) : ℤ :=
  ∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * x ^ (p - 1 - j) * y ^ j

@[simp]
lemma F_three (x y : ℤ) : F 3 x y = x ^ 2 - x * y + y ^ 2 := by
  simp [F, Finset.sum_range_succ]
  ring

@[simp]
lemma F_five (x y : ℤ) :
    F 5 x y = x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 := by
  simp [F, Finset.sum_range_succ]
  ring

/-- A solution to equation `(1)`: `F_p(x, y) = p^ε z^n` with `p` an odd prime,
`gcd(x, y) = 1`, `xy(x + y) ≠ 0`, `ε ∈ {0, 1}`, and `n > 1`. -/
structure IsSolution (p : ℕ) (x y z : ℤ) (ε n : ℕ) : Prop where
  hp : p.Prime
  hodd : Odd p
  hcop : Int.gcd x y = 1
  hdom : x * y * (x + y) ≠ 0
  hε : ε = 0 ∨ ε = 1
  hn : 1 < n
  heq : F p x y = (p : ℤ) ^ ε * z ^ n

lemma IsSolution.x_ne_zero {p : ℕ} {x y z : ℤ} {ε n : ℕ}
    (h : IsSolution p x y z ε n) : x ≠ 0 := by
  intro hx; exact h.hdom (by simp [hx])

lemma IsSolution.y_ne_zero {p : ℕ} {x y z : ℤ} {ε n : ℕ}
    (h : IsSolution p x y z ε n) : y ≠ 0 := by
  intro hy; exact h.hdom (by simp [hy])

lemma IsSolution.add_ne_zero {p : ℕ} {x y z : ℤ} {ε n : ℕ}
    (h : IsSolution p x y z ε n) : x + y ≠ 0 := by
  intro hxy; exact h.hdom (by simp [hxy])

/-- The trivial solutions for `p ≥ 5`: `ε = 0`, `x = y = ±1`, and `z^n = 1`. -/
def IsTrivialSolution (x y z : ℤ) (ε n : ℕ) : Prop :=
  ε = 0 ∧ ((x = 1 ∧ y = 1) ∨ (x = -1 ∧ y = -1)) ∧ z ^ n = 1

/-! ### Eisenstein integers `ℤ[ω]` (`ω² + ω + 1 = 0`) for Theorem 1.1(1) -/

/-- Eisenstein integers `re + im * ω` where `ω^2 + ω + 1 = 0`. -/
@[ext]
structure EisensteinInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

namespace EisensteinInt

def zero : EisensteinInt := ⟨0, 0⟩
def one : EisensteinInt := ⟨1, 0⟩
def omega : EisensteinInt := ⟨0, 1⟩
def pi : EisensteinInt := ⟨1, -1⟩

def add (α β : EisensteinInt) : EisensteinInt :=
  ⟨α.re + β.re, α.im + β.im⟩

def neg (α : EisensteinInt) : EisensteinInt :=
  ⟨-α.re, -α.im⟩

def sub (α β : EisensteinInt) : EisensteinInt :=
  ⟨α.re - β.re, α.im - β.im⟩

/-- Multiplication using `ω^2 = -1 - ω`:
`(a + b ω)(c + d ω) = (ac - bd) + (ad + bc - bd) ω`. -/
def mul (α β : EisensteinInt) : EisensteinInt :=
  ⟨α.re * β.re - α.im * β.im, α.re * β.im + α.im * β.re - α.im * β.im⟩

instance : Zero EisensteinInt := ⟨zero⟩
instance : One EisensteinInt := ⟨one⟩
instance : Add EisensteinInt := ⟨add⟩
instance : Neg EisensteinInt := ⟨neg⟩
instance : Sub EisensteinInt := ⟨sub⟩
instance : Mul EisensteinInt := ⟨mul⟩

@[simp] lemma zero_re : (0 : EisensteinInt).re = 0 := rfl
@[simp] lemma zero_im : (0 : EisensteinInt).im = 0 := rfl
@[simp] lemma one_re : (1 : EisensteinInt).re = 1 := rfl
@[simp] lemma one_im : (1 : EisensteinInt).im = 0 := rfl
@[simp] lemma omega_re : omega.re = 0 := rfl
@[simp] lemma omega_im : omega.im = 1 := rfl
@[simp] lemma pi_re : pi.re = 1 := rfl
@[simp] lemma pi_im : pi.im = -1 := rfl
@[simp] lemma add_re (α β : EisensteinInt) : (α + β).re = α.re + β.re := rfl
@[simp] lemma add_im (α β : EisensteinInt) : (α + β).im = α.im + β.im := rfl
@[simp] lemma neg_re (α : EisensteinInt) : (-α).re = -α.re := rfl
@[simp] lemma neg_im (α : EisensteinInt) : (-α).im = -α.im := rfl
@[simp] lemma sub_re (α β : EisensteinInt) : (α - β).re = α.re - β.re := rfl
@[simp] lemma sub_im (α β : EisensteinInt) : (α - β).im = α.im - β.im := rfl
@[simp] lemma mul_re (α β : EisensteinInt) : (α * β).re = α.re * β.re - α.im * β.im := rfl
@[simp] lemma mul_im (α β : EisensteinInt) :
    (α * β).im = α.re * β.im + α.im * β.re - α.im * β.im := rfl

instance : CommRing EisensteinInt where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Complex conjugation on `ℤ[ω]`: `conj(a + b ω) = (a - b) - b ω`. -/
def conj (α : EisensteinInt) : EisensteinInt :=
  ⟨α.re - α.im, -α.im⟩

/-- Algebraic norm `N(a + b ω) = a^2 - a b + b^2`. -/
def norm (α : EisensteinInt) : ℤ :=
  α.re ^ 2 - α.re * α.im + α.im ^ 2

lemma omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  ext <;> simp [pow_two]

lemma pi_eq_one_sub_omega : pi = 1 - omega := by
  ext <;> simp

lemma mul_conj (α : EisensteinInt) : α * conj α = ⟨norm α, 0⟩ := by
  ext <;> simp [conj, norm] <;> ring

lemma norm_mul (α β : EisensteinInt) : norm (α * β) = norm α * norm β := by
  simp [norm]; ring

lemma norm_nonneg (α : EisensteinInt) : 0 ≤ norm α := by
  have h : 4 * norm α = (2 * α.re - α.im) ^ 2 + 3 * α.im ^ 2 := by
    simp [norm]; ring
  nlinarith [sq_nonneg (2 * α.re - α.im), sq_nonneg α.im]

/-- The six Eisenstein units `{±1, ±ω, ±ω²}`. -/
def IsUnit6 (η : EisensteinInt) : Prop :=
  η = 1 ∨ η = -1 ∨ η = omega ∨ η = -omega ∨ η = omega ^ 2 ∨ η = -(omega ^ 2)

end EisensteinInt

/-- Theorem 1.1(1): Eisenstein parametrization of all solutions for `p = 3`. -/
def IsEisensteinParam (x y z : ℤ) (ε n : ℕ) : Prop :=
  x * y * (x + y) ≠ 0 ∧
  (Odd n → 0 < z) ∧
  ∃ (η : EisensteinInt) (a b : ℤ),
    EisensteinInt.IsUnit6 η ∧
    Int.gcd a b = 1 ∧
    ¬ ((3 : ℤ) ∣ a + b) ∧
    EisensteinInt.mk x y = η * EisensteinInt.pi ^ ε * (EisensteinInt.mk a b) ^ n ∧
    |z| = a ^ 2 - a * b + b ^ 2

/-! ### Elliptic curves `E₀` and `E₁` for Theorem 1.1(3) and Section 7 -/

/-- The rank-one elliptic curve `E₀ : V² = U³ - 5U² + 5U`. -/
def E0 : WeierstrassCurve.Affine ℚ :=
  { a₁ := 0, a₂ := -5, a₃ := 0, a₄ := 5, a₆ := 0 }

/-- The rank-zero elliptic curve `E₁ : V² = U³ - 25U² + 125U`. -/
def E1 : WeierstrassCurve.Affine ℚ :=
  { a₁ := 0, a₂ := -25, a₃ := 0, a₄ := 125, a₆ := 0 }

lemma E0_equation_iff (U V : ℚ) :
    E0.Equation U V ↔ V ^ 2 = U ^ 3 - 5 * U ^ 2 + 5 * U := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [E0]
  constructor <;> intro h <;> linarith

lemma E1_equation_iff (U V : ℚ) :
    E1.Equation U V ↔ V ^ 2 = U ^ 3 - 25 * U ^ 2 + 125 * U := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [E1]
  constructor <;> intro h <;> linarith

lemma E0_Δ_ne_zero : E0.Δ ≠ 0 := by
  simp [E0, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

lemma E1_Δ_ne_zero : E1.Δ ≠ 0 := by
  simp [E1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

lemma E0_nonsingular_iff (U V : ℚ) :
    E0.Nonsingular U V ↔ V ^ 2 = U ^ 3 - 5 * U ^ 2 + 5 * U := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero E0_Δ_ne_zero,
    E0_equation_iff]

lemma E1_nonsingular_iff (U V : ℚ) :
    E1.Nonsingular U V ↔ V ^ 2 = U ^ 3 - 25 * U ^ 2 + 125 * U := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero E1_Δ_ne_zero,
    E1_equation_iff]

lemma E0_P_ns : E0.Nonsingular 5 5 := by
  rw [E0_nonsingular_iff]; norm_num

lemma E0_T_ns : E0.Nonsingular 0 0 := by
  rw [E0_nonsingular_iff]; norm_num

lemma E1_T_ns : E1.Nonsingular 0 0 := by
  rw [E1_nonsingular_iff]; norm_num

/-- The generator `P = (5, 5)` of `E₀(ℚ)`. -/
def E0_P : E0.Point :=
  WeierstrassCurve.Affine.Point.some 5 5 E0_P_ns

/-- The 2-torsion point `T = (0, 0)` of `E₀(ℚ)`. -/
def E0_T : E0.Point :=
  WeierstrassCurve.Affine.Point.some 0 0 E0_T_ns

/-- The 2-torsion point `T = (0, 0)` of `E₁(ℚ)`. -/
def E1_T : E1.Point :=
  WeierstrassCurve.Affine.Point.some 0 0 E1_T_ns

/-- Equivalence of solutions `(x, y, z)` under interchange of `x, y`, simultaneous sign
change of `x, y`, and sign change of `z`. -/
def SameOrbit (x y z x' y' z' : ℤ) : Prop :=
  ((x = x' ∧ y = y') ∨ (x = y' ∧ y = x') ∨
   (x = -x' ∧ y = -y') ∨ (x = -y' ∧ y = -x')) ∧
  (z = z' ∨ z = -z')

/-- The explicit map from an affine point `(U, V)` on `E₀` with `V ≠ 0` to `(x, y, z)`
in Theorem 1.1(3). -/
def QuinticSquareOfPoint (U V : ℚ) (x y z : ℤ) : Prop :=
  V ≠ 0 ∧
  let r : ℚ := U / V
  let a : ℤ := r.num
  let b : ℤ := (r.den : ℤ)
  let g : ℤ := (Int.gcd (b + a) (b - a) : ℤ)
  x = (b + a) / g ∧
  y = (b - a) / g ∧
  (|z| : ℚ) = ((x + y : ℚ) ^ 2 / 4) * |(2 * U - 5) * r ^ 2 - 1|

/-- Theorem 1.1(3): the exceptional family of nontrivial solutions at `(p, n, ε) = (5, 2, 0)`. -/
def IsExceptionalSquare (x y z : ℤ) : Prop :=
  ∃ (m : ℕ) (U V : ℚ) (hns : E0.Nonsingular U V) (x' y' z' : ℤ),
    2 ≤ m ∧
    m • E0_P = WeierstrassCurve.Affine.Point.some U V hns ∧
    QuinticSquareOfPoint U V x' y' z' ∧
    SameOrbit x y z x' y' z'

/-! ### Multiplicative and logarithmic height on `ℚ` (Section 7.2–7.3) -/

/-- Multiplicative Weil height `H(a / b) = max(|a|, b)` for `q = a / b` in lowest terms. -/
def ratHeight (q : ℚ) : ℕ :=
  max q.num.natAbs q.den

/-- Logarithmic height `h(q) = log H(q)`. -/
noncomputable def logRatHeight (q : ℚ) : ℝ :=
  Real.log (ratHeight q : ℝ)

lemma ratHeight_pos (q : ℚ) : 0 < ratHeight q := by
  unfold ratHeight
  exact lt_of_lt_of_le q.den_pos (le_max_right _ _)

end CyclotomicForms
