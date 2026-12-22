import CyclotomicForms.Section11.Mod49

/-!
# §11. A finite arithmetic criterion for seventh powers

Work in the integral power basis. Five residues of each coefficient
determine a centered lift modulo 37842. Only lifts in the strict box
are relevant. The local tests and final expansion use integer operations.

The theorem at the end is conditional on `CRTBox.Verified`. No assertion
that the finite enumeration has been carried out is made here.
-/

namespace CyclotomicForms.Section11
open Residue
namespace CRTBox

/-- The five independent residues of one coefficient. -/
structure Digits where
  r7 : Fin 7
  r2 : Fin 2
  r3 : Fin 3
  r17 : Fin 17
  r53 : Fin 53
  deriving DecidableEq, Fintype

abbrev Grid := Fin 4 → Digits

def digits (x : ℤ) : Digits :=
  ⟨⟨(x % 7).toNat, by omega⟩, ⟨(x % 2).toNat, by omega⟩,
   ⟨(x % 3).toNat, by omega⟩, ⟨(x % 17).toNat, by omega⟩,
   ⟨(x % 53).toNat, by omega⟩⟩

def combine (r : Digits) : ℤ :=
  21624 * r.r7.val + 18921 * r.r2.val + 25228 * r.r3.val +
    35616 * r.r17.val + 12138 * r.r53.val

def center (r : Digits) : ℤ := (combine r + 18921) % 37842 - 18921

theorem center_digits {x : ℤ} (hx : |x| < 18500) : center (digits x) = x := by
  have hm : combine (digits x) ≡ x [ZMOD 37842] := by
    simp only [combine, digits, Int.modEq_iff_dvd]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ x % 7),
      Int.toNat_of_nonneg (by omega : 0 ≤ x % 2),
      Int.toNat_of_nonneg (by omega : 0 ≤ x % 3),
      Int.toNat_of_nonneg (by omega : 0 ≤ x % 17),
      Int.toNat_of_nonneg (by omega : 0 ≤ x % 53)]
    refine ⟨-3*x + 4*(x/7) + x/2 + 2*(x/3) + 16*(x/17) + 17*(x/53), ?_⟩
    linear_combination -21624 * Int.emod_add_mul_ediv x 7 - 18921 * Int.emod_add_mul_ediv x 2 -
      25228 * Int.emod_add_mul_ediv x 3 - 35616 * Int.emod_add_mul_ediv x 17 -
      12138 * Int.emod_add_mul_ediv x 53
  rw [abs_lt] at hx
  have he := hm.add (Int.ModEq.refl 18921)
  unfold Int.ModEq at he
  unfold center
  rw [he, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem digits_center (r : Digits) : digits (center r) = r := by
  have he : center r = combine r - 37842 * ((combine r + 18921) / 37842) := by
    unfold center
    omega
  generalize (combine r + 18921) / 37842 = q at he
  rw [he]
  cases r with
  | mk a b c d e =>
    simp only [digits, combine, Digits.mk.injEq, Fin.ext_iff]
    omega

def encode (a : Fin 4 → ℤ) : Grid := fun j => digits (a j)
def reconstruct (g : Grid) : Fin 4 → ℤ := fun j => center (g j)
def InBox (a : Fin 4 → ℤ) : Prop := ∀ j, |a j| < 18500

theorem reconstruct_encode {a : Fin 4 → ℤ} (ha : InBox a) :
    reconstruct (encode a) = a := funext fun j => center_digits (ha j)

theorem encode_reconstruct (g : Grid) : encode (reconstruct g) = g :=
  funext fun j => digits_center (g j)

/-- Every accepted CRT tuple has exactly one lift with coefficients
between -18499 and 18499. A rejected tuple has none. -/
theorem box_lift_iff (g : Grid) :
    (∃! a : Fin 4 → ℤ, InBox a ∧ encode a = g) ↔ InBox (reconstruct g) := by
  constructor
  · rintro ⟨a, ⟨ha, rfl⟩, _⟩
    rwa [reconstruct_encode ha]
  · intro h
    refine ⟨reconstruct g, ⟨h, encode_reconstruct g⟩, ?_⟩
    rintro a ⟨ha, rfl⟩
    exact (reconstruct_encode ha).symm

/-- The four power-basis coefficients of D times the seventh power.
Negative unit exponents are handled by the integral inverse of 1+ζ. -/
def value (ε : ℕ) (k : ℤ) (a : Fin 4 → ℤ) : V :=
  (V.factor ε k).prod (ofCoeffs a).seven

theorem coordinates {x y k : ℤ} {ε : ℕ} {a : Fin 4 → ℤ}
    (hf : SeventhFactor x y k ε a) : value ε k a = V.mk x y 0 0 := by
  obtain ⟨ζ, hζ, he⟩ := hf
  apply ext_at hζ
  intro i
  have hw := hζ.pow_of_coprime (i.val + 1) (by fin_cases i <;> decide)
  rw [value, prod_at hw, factor_at hw, seven_at hw, ofCoeffs_at]
  have hi := he i
  dsimp only at hi
  rw [← hi]
  simp [V.atRoot, mul_comm]

private def Same (p : ℤ) (u v : V) : Prop :=
  u.a ≡ v.a [ZMOD p] ∧ u.b ≡ v.b [ZMOD p] ∧
    u.c ≡ v.c [ZMOD p] ∧ u.d ≡ v.d [ZMOD p]

private theorem Same.prod {p : ℤ} {u v u' v' : V} (hu : Same p u u') (hv : Same p v v') :
    Same p (u.prod v) (u'.prod v') := by
  obtain ⟨a, b, c, d⟩ := hu
  obtain ⟨e, f, g, h⟩ := hv
  simp only [V.prod, Same]
  have m := ((b.mul h).add (c.mul g)).add (d.mul f)
  exact ⟨(((a.mul e).add (c.mul h)).add (d.mul g)).sub m,
    (((a.mul f).add (b.mul e)).add (d.mul h)).sub m,
    (((a.mul g).add (b.mul f)).add (c.mul e)).sub m,
    ((((a.mul h).add (b.mul g)).add (c.mul f)).add (d.mul e)).sub m⟩

private theorem same_value {p : ℤ} (ε : ℕ) (k : ℤ) {a b : Fin 4 → ℤ}
    (hab : ∀ j, b j ≡ a j [ZMOD p]) : Same p (value ε k b) (value ε k a) := by
  have h : Same p (ofCoeffs b) (ofCoeffs a) := ⟨hab 0, hab 1, hab 2, hab 3⟩
  have h3 := (h.prod h).prod h
  have hd : Same p (V.factor ε k) (V.factor ε k) := by unfold Same; exact ⟨rfl,rfl,rfl,rfl⟩
  exact hd.prod ((h3.prod h3).prod h)

/-- Necessary conditions at a single prime, including primitivity. -/
def localTest (p : ℤ) (v : V) : Prop :=
  p ∣ v.c ∧ p ∣ v.d ∧ ¬ (p ∣ v.a ∧ p ∣ v.b)

private instance (p : ℤ) (v : V) : Decidable (localTest p v) := by
  unfold localTest
  infer_instance

private theorem primitive {x y p : ℤ} (hg : Int.gcd x y = 1) (hp : 1 < p) :
    ¬ (p ∣ x ∧ p ∣ y) := by
  rintro ⟨hx, hy⟩
  have hu := (Int.isCoprime_iff_gcd_eq_one.mpr hg).isUnit_of_dvd' hx hy
  rw [Int.isUnit_iff] at hu
  omega

private theorem local_of_eq {x y k p : ℤ} {ε : ℕ} {a b : Fin 4 → ℤ}
    (he : value ε k a = V.mk x y 0 0) (hg : Int.gcd x y = 1)
    (hp : 1 < p) (hb : ∀ j, b j ≡ a j [ZMOD p]) : localTest p (value ε k b) := by
  have hs := same_value ε k hb
  rw [he] at hs
  rcases hs with ⟨ha, hb', hc, hd⟩
  exact ⟨hc.dvd_iff.mpr (dvd_zero p), hd.dvd_iff.mpr (dvd_zero p),
    fun h => primitive hg hp ⟨ha.dvd_iff.mp h.1, hb'.dvd_iff.mp h.2⟩⟩

/-- The 7-component of the input already determines the output modulo 49. -/
def sevenTest (ε : ℕ) (k : ℤ) (v : V) : Prop :=
  49 ∣ v.c ∧ 49 ∣ v.d ∧ ¬ (7 ∣ v.a ∧ 7 ∣ v.b) ∧ allowed ε k v.a v.b

private instance (ε : ℕ) (k : ℤ) (v : V) : Decidable (sevenTest ε k v) := by
  unfold sevenTest
  infer_instance

/-- Each term depends on just one column of residues. -/
def primary (ε : ℕ) (k : ℤ) (g : Grid) : Prop :=
  sevenTest ε k (value ε k (fun j => (g j).r7.val)) ∧
  localTest 2 (value ε k (fun j => (g j).r2.val)) ∧
  localTest 3 (value ε k (fun j => (g j).r3.val)) ∧
  localTest 17 (value ε k (fun j => (g j).r17.val)) ∧
  localTest 53 (value ε k (fun j => (g j).r53.val))

private instance (ε : ℕ) (k : ℤ) (g : Grid) : Decidable (primary ε k g) := by
  unfold primary
  infer_instance

/-- Test the full product modulo 5 without dividing by 1-ζ.
The same direct test works for the other four primes. -/
def auxiliary (ε : ℕ) (k : ℤ) (a : Fin 4 → ℤ) : Prop :=
  ∀ p ∈ ([5, 11, 19, 23, 31] : List ℤ), localTest p (value ε k (fun j => a j % p))

private instance (ε : ℕ) (k : ℤ) (a : Fin 4 → ℤ) : Decidable (auxiliary ε k a) := by
  unfold auxiliary
  infer_instance

/-- The remaining exact arithmetic test. A primitive linear value must
lie on an axis, the anti-diagonal or the diagonal. -/
def harmless (v : V) : Prop :=
  v.c = 0 → v.d = 0 → Int.gcd v.a v.b = 1 →
    v.a = 0 ∨ v.b = 0 ∨ v.a + v.b = 0 ∨ v.a = v.b

private instance (v : V) : Decidable (harmless v) := by
  unfold harmless
  infer_instance

def row : Fin 6 → ℕ × ℤ := ![(0,0), (0,1), (0,3), (1,0), (1,-3), (1,-2)]

private instance (a : Fin 4 → ℤ) : Decidable (InBox a) := by
  unfold InBox
  infer_instance

/-- One decidable test, with no solution, base z, or field as a parameter. -/
def check (i : Fin 6) (g : Grid) : Bool :=
  let a := reconstruct g
  let ε := (row i).1
  let k := (row i).2
  decide (primary ε k g → 0 ≤ a 0 → InBox a → auxiliary ε k a →
    harmless (value ε k a))

/-- Outstanding finite computation. -/
def Verified : Prop := ∀ (i : Fin 6) (g : Grid), check i g = true

variable {x y z k : ℤ} {ε : ℕ} {a : Fin 4 → ℤ}

theorem row_index (h : allowed ε k x y) : ∃ i, row i = (ε, k) := by
  rcases h with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ |
    ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

theorem primary_encode (hs : IsSolution 5 x y z ε 7) (hl : -3 ≤ k) (hu : k ≤ 3)
    (hf : SeventhFactor x y k ε a) : primary ε k (encode a) := by
  have he := coordinates hf
  refine ⟨?_, local_of_eq he hs.hcop (by decide) ?_, local_of_eq he hs.hcop (by decide) ?_,
    local_of_eq he hs.hcop (by decide) ?_, local_of_eq he hs.hcop (by decide) ?_⟩
  · let v := (V.factor ε k).prod (residues a).seven
    change sevenTest ε k v
    obtain ⟨t, h⟩ := lift49 hf
    change V.mk x y 0 0 = v.plus (t.scale 49) at h
    simp only [V.plus, V.scale, V.mk.injEq] at h
    have hn : ¬ (7 ∣ v.a ∧ 7 ∣ v.b) := by
      intro h7
      exact primitive hs.hcop (by decide : (1 : ℤ) < 7) (by omega)
    have ht : 49 ∣ v.c → 49 ∣ v.d →
        (7 ∣ v.a ∧ 7 ∣ v.b) ∨ allowed ε k v.a v.b :=
      test_all hs.hε hl hu (rem7 (a 0)) (rem7 (a 1)) (rem7 (a 2)) (rem7 (a 3))
    exact ⟨by omega, by omega, hn, (ht (by omega) (by omega)).resolve_left hn⟩
  all_goals
    intro j
    simp only [encode, digits]
    rw [Int.toNat_of_nonneg (by omega)]
    exact Int.mod_modEq _ _

theorem auxiliary_of_eq (he : value ε k a = V.mk x y 0 0) (hg : Int.gcd x y = 1) :
    auxiliary ε k a := by
  intro p hp
  apply local_of_eq he hg
  · simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  · exact fun _ => Int.mod_modEq _ _

theorem Verified.diagonal (hv : Verified) (hs : IsSolution 5 x y z ε 7)
    (hl : -3 ≤ k) (hu : k ≤ 3) (hf : SeventhFactor x y k ε a)
    (ha : 0 ≤ a 0) (hb : InBox a) : x = y := by
  obtain ⟨i, hi⟩ := row_index (seventh_filter hs hl hu hf)
  have he := coordinates hf
  have h := hv i (encode a)
  simp only [check, hi, reconstruct_encode hb, decide_eq_true_eq] at h
  have ht := h (primary_encode hs hl hu hf) ha hb (auxiliary_of_eq he hs.hcop)
  rw [he] at ht
  rcases ht rfl rfl hs.hcop with hx | hy | hd | heq
  · exact (hs.x_ne_zero hx).elim
  · exact (hs.y_ne_zero hy).elim
  · exact (hs.hdom (by rw [show x + y = 0 from hd, mul_zero])).elim
  · exact heq

private theorem sign_flip (hf : SeventhFactor x y k ε a) :
    SeventhFactor (-x) (-y) k ε (-a) := by
  obtain ⟨ζ,hζ,he⟩ := hf
  refine ⟨ζ,hζ,?_⟩
  intro i
  have hn (w : ℂ) : evalBeta (-a) w = -evalBeta a w := by
    simp [evalBeta, Finset.sum_neg_distrib]
  have hi := he i
  dsimp only at hi ⊢
  rw [Int.cast_neg, Int.cast_neg, hn, (by decide : Odd 7).neg_pow]
  linear_combination -hi

theorem Verified.diagonal_of_box (hv : Verified) (hs : IsSolution 5 x y z ε 7)
    (hl : -3 ≤ k) (hu : k ≤ 3) (hf : SeventhFactor x y k ε a)
    (hb : InBox a) : x = y := by
  rcases le_total 0 (a 0) with ha | ha
  · exact hv.diagonal hs hl hu hf ha hb
  · have h := hv.diagonal hs.neg_neg hl hu (sign_flip hf)
      (by simpa only [Pi.neg_apply, neg_nonneg] using ha)
      (fun j => by simpa only [Pi.neg_apply, abs_neg] using hb j)
    exact neg_injective h

end CRTBox

/-- The only premise external to the solution is a finite arithmetic
enumeration. Descent, the six residue classes, the coefficient bound
and the lifting from the five residue columns are proved in Lean. -/
theorem seventh_of_crt (h : CRTBox.Verified) {x y z : ℤ} {ε : ℕ}
    (hs : IsSolution 5 x y z ε 7) : IsTrivialSolution x y z ε 7 := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨k, a, hl, hu, hf, _, hb⟩ := seventh_candidates hs hn
  exact hn (congrArg abs (h.diagonal_of_box hs hl hu hf hb))

end CyclotomicForms.Section11
