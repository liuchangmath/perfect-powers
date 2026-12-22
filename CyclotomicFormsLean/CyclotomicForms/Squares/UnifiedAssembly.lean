import CyclotomicForms.Squares.UnifiedKummer
import CyclotomicForms.Squares.UnifiedInput
import CyclotomicForms.Squares.SevenSquareInput
import CyclotomicForms.Section12.Nine

/-!
# Conditional assembly of the nine square cases

The strong induction, the elliptic curve operations and the conversions to
and from the original equation are proved here or in the imported files.
The abstract inputs Extract and Arithmetic are instantiated in the global
and local modules. Section12.Classification applies the resulting proofs to
the complete list of nine triples.
-/
namespace CyclotomicForms.SquareDescent
open SevenSquareHalf UnifiedInput WeierstrassCurve.Affine

variable {K ι : Type*} [Field K] [DecidableEq K] [CharZero K]
variable {a b t s : K} {p ε : ℕ} {m n z : ℤ}

def Candidate (a b : K) : (E a b).Point → Prop
  | .zero => False
  | .some x _ _ => ∃ r : ℚ, x = (r:K) ∨ x = a*b*(r:K)

/-- Two real cyclotomic factors suffice. -/
structure Extract (p ε : ℕ) (a b t s : K) : Prop where
  hat : a*(2+t) = 2-t
  hbs : b*(2+s) = 2-s
  ht : IsSquare (2+t)
  hs : IsSquare (2+s)
  hp : IsSquare (a*b)
  factors : ∀ {m n z : ℤ}, IsSolution p m n z ε 2 → m ≠ n →
    Sq (Q t m n / (2-t)^ε) ∧ Sq (Q s m n / (2-s)^ε)

/-- These are precisely the local statements used by this proof route.
The `cover` hypothesis keeps the third alternative for split places. -/
structure Arithmetic (ι : Type*) (a b : K) where
  ha : a ≠ 0
  hb : b ≠ 0
  hab : a ≠ b
  yP : K
  nonsing : (E a b).Nonsingular 1 yP
  R : (E a b).Point
  half : (2:ℕ) • R = Point.some 1 yP nonsing
  irrational : ∀ r : ℚ, a*b*(r:K) ≠ 1
  base : ι
  depth : ι → (E a b).Point → ℕ
  safe : ι → (E a b).Point → Prop
  cover : ∀ S, TorsionClass S ∨ TorsionClass (S-R) ∨
    ∃ i, depth i ((2:ℕ) • S) = 1 ∧ safe i ((2:ℕ) • S)
  four : ∀ i S, (4:ℕ) • S ≠ 0 → 0 < depth i ((4:ℕ) • S)
  double : ∀ i V, 0 < depth i V →
    depth i ((2:ℕ) • V) = depth i V + 1 ∧ (safe i V → safe i ((2:ℕ) • V))
  pivot : 0 < depth base ((2:ℕ) • Point.some 1 yP nonsing) ∧
    safe base ((2:ℕ) • Point.some 1 yP nonsing)
  shift : ∀ V, 2 ≤ depth base V →
    0 < depth base ((2:ℕ) • Point.some 1 yP nonsing + V) ∧
      safe base ((2:ℕ) • Point.some 1 yP nonsing + V)
  away : ∀ i X, 0 < depth i X → safe i X → ¬ Candidate a b X
  near : ∀ i U V, U = Point.some 1 yP nonsing ∨ U = -Point.some 1 yP nonsing →
    2 ≤ depth i V → safe i V → ¬ Candidate a b (U + V)

namespace Arithmetic

variable (H : Arithmetic ι a b)

def localData : LocalData (E a b).Point ι (Point.some 1 H.yP H.nonsing) where
  base := H.base
  depth := H.depth
  safe := H.safe
  half := ⟨H.R,H.half⟩
  split := split_of_classes (by norm_num) H.ha H.hb H.hab H.half H.depth H.safe H.cover
  four := H.four
  double := H.double
  pivot := H.pivot
  shift := H.shift

include H in
theorem abscissa {x : K} (hx : InTwice a b x) (hr : ∃ r : ℚ, x = (r:K) ∨ x = a*b*(r:K)) :
    x = 1 := by
  obtain ⟨y,_,h,S,hS⟩ := hx
  have hn : (2:ℕ) • S ≠ 0 := by rw [hS]; exact Point.some_ne_zero h
  have hb' : Candidate a b ((2:ℕ) • S) := by rw [hS]; exact hr
  have hp := H.localData.only_pivots (Candidate a b) H.away H.near S hn hb'
  rw [hS,Point.neg_some] at hp
  exact hp.elim (fun e => (Point.some.inj e).1) (fun e => (Point.some.inj e).1)

include H in
theorem trivial (D : Extract p ε a b t s) (h : IsSolution p m n z ε 2) :
    IsTrivialSolution m n z ε 2 := by
  by_cases he : m = n
  · exact h.trivial_of_abs_eq (congrArg abs he)
  obtain ⟨h1,h2⟩ := D.factors h he
  rcases h.hε with rfl|rfl
  · simp only [pow_zero,div_one] at h1 h2
    have hi := untwisted_int H.ha H.hb H.hab D.hat D.hbs h.add_ne_zero he D.ht D.hs h1 h2
    have ht := H.abscissa hi ⟨_,.inl rfl⟩
    have heq : X (m:ℚ) n = 1 := by exact_mod_cast ht
    have hz := (SevenSquareInput.X_eq_one_iff he).mp heq
    exact (h.hdom (by rw [hz,zero_mul])).elim
  · simp only [pow_one] at h1 h2
    have hi := twisted_int H.ha H.hb H.hab D.hat D.hbs h.add_ne_zero he D.hp h1 h2
    exact (H.irrational _ (H.abscissa hi ⟨_,.inr rfl⟩)).elim

end Arithmetic

def Ready (p ε : ℕ) : Prop :=
  ∃ (K ι : Type) (_ : Field K) (_ : DecidableEq K) (_ : CharZero K) (a b t s : K),
    Extract p ε a b t s ∧ Nonempty (Arithmetic ι a b)

theorem trivial_of_ready (hr : Ready p ε) (h : IsSolution p m n z ε 2) :
    IsTrivialSolution m n z ε 2 := by
  obtain ⟨K,ι,i,j,k,a,b,t,s,D,⟨H⟩⟩ := hr
  exact H.trivial D h

/-- The last assembly step, specialized by the theorem ready_nine. -/
theorem classification_of_arithmetic
    (h : ∀ p ε, ((p,2),ε) ∈ nineTriples → Ready p ε) : ClassificationTheorem := by
  apply classification_iff_nine_triples.mpr
  intro p n ε x y z hm hs
  have hn : n = 2 := by
    rw [nineTriples_exact] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hm
    tauto
  subst n
  exact trivial_of_ready (h p ε hm) hs

end CyclotomicForms.SquareDescent
