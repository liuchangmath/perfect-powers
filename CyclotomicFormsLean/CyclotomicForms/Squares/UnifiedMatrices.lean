module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic

/-!
# The ten binary unit tables in §1 of UNIFIED.md

A natural number encodes a row with column zero in its low bit. The
certificate verifies a matrix right inverse over ZMod 2 and independently
checks the inverse operation on packed masks. This file concerns the given
tables. Identification with signs and local residues of number-field units
is a separate mathematical step.
-/

@[expose] public section
namespace CyclotomicForms.UnifiedMatrices

def S7  := [7,1,2]
def C7  := [1,4,7]
def S11 := [31,3,6,13,10]
def C11 := [1,18,20,12,26]
def S13 := [63,3,14,25,18,21]
def C13 := [1,46,49,34,29,56]
def S17 := [255,7,28,49,102,109,90,85]
def C17 := [1,176,203,126,128,54,157,233]
def S19 := [511,7,60,113,102,201,146,181,170]
def C19 := [1,302,332,411,336,481,115,221,440]

/-- Sum the rows indicated by the successive low bits of the mask. -/
def rowSum : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::xs, m => (if m%2 = 1 then x else 0) ^^^ rowSum xs (m/2)

def entry (A : List ℕ) (i j : ℕ) : ZMod 2 :=
  if (A[i]?.getD 0)/2^j%2 = 1 then 1 else 0

def matrix (d : ℕ) (A : List ℕ) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  Matrix.of fun i j => entry A i.val j.val

structure FullRank (d : ℕ) (A : List ℕ) : Prop where
  length : A.length = d
  bounded : ∀ r ∈ A, r < 2^d
  rank : (matrix d A).rank = d
  injective : Function.Injective (fun m : Fin (2^d) => rowSum A m.val)
  nonzero : ∀ m : ℕ, m < 2^d → m ≠ 0 → rowSum A m ≠ 0

private def dot (A B : List ℕ) (i j : ℕ) : ℕ → ZMod 2
  | 0 => 0
  | k+1 => dot A B i j k + entry A i k * entry B k j

private theorem dot_eq (A B : List ℕ) (i j n : ℕ) :
    dot A B i j n = ∑ k ∈ Finset.range n, entry A i k * entry B k j := by
  induction n with
  | zero => simp [dot]
  | succ n ih => rw [dot,ih,Finset.sum_range_succ]

private def certificate (d : ℕ) (A B : List ℕ) : Bool :=
  A.length == d && A.all (fun r => decide (r < 2^d)) &&
  (List.range d).all (fun i => (List.range d).all (fun j =>
    decide (dot A B i j d = if i = j then 1 else 0))) &&
  (List.range (2^d)).all (fun m => rowSum B (rowSum A m) == m)

private theorem rowSum_zero (A : List ℕ) : rowSum A 0 = 0 := by
  induction A with
  | nil => rfl
  | cons x xs ih => simp [rowSum,ih]

private theorem certified (d : ℕ) (A B : List ℕ) (h : certificate d A B = true) :
    FullRank d A := by
  simp only [certificate,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,hb⟩,hmat⟩,hinv⟩ := h
  have hid : matrix d A * matrix d B = 1 := by
    ext i j
    have hij := hmat i.val i.isLt j.val j.isLt
    rw [dot_eq,← Fin.sum_univ_eq_sum_range] at hij
    simpa only [Matrix.mul_apply,matrix,Matrix.of_apply,Matrix.one_apply,Fin.val_inj] using hij
  refine ⟨hl,hb,?_,?_,?_⟩
  · have hlower := Matrix.rank_mul_le_left (matrix d A) (matrix d B)
    rw [hid,Matrix.rank_one,Fintype.card_fin] at hlower
    exact le_antisymm (by simpa using Matrix.rank_le_card_width (matrix d A)) hlower
  · intro m n hmn
    apply Fin.ext
    exact (hinv m.val m.isLt).symm.trans ((congrArg (rowSum B) hmn).trans (hinv n.val n.isLt))
  · intro m hm hn hz
    have hh := hinv m hm
    rw [hz,rowSum_zero] at hh
    exact hn hh.symm

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem S7_full : FullRank 3 S7 :=
  certified 3 S7 [2,4,7] (by decide +kernel)

theorem C7_full : FullRank 3 C7 :=
  certified 3 C7 [1,7,2] (by decide +kernel)

theorem S11_full : FullRank 5 S11 :=
  certified 5 S11 [28,30,26,14,23] (by decide +kernel)

theorem C11_full : FullRank 5 C11 :=
  certified 5 C11 [1,28,26,18,30] (by decide +kernel)

theorem S13_full : FullRank 6 S13 :=
  certified 6 S13 [46,44,50,26,60,23] (by decide +kernel)

theorem C13_full : FullRank 6 C13 :=
  certified 6 C13 [1,22,47,37,27,30] (by decide +kernel)

theorem S17_full : FullRank 8 S17 :=
  certified 8 S17 [106,152,240,194,54,84,44,143] (by decide +kernel)

theorem C17_full : FullRank 8 C17 :=
  certified 8 C17 [1,61,15,245,171,185,221,16] (by decide +kernel)

theorem S19_full : FullRank 9 S19 :=
  certified 9 S19 [116,306,324,408,26,194,164,360,143] (by decide +kernel)

theorem C19_full : FullRank 9 C19 :=
  certified 9 C19 [1,229,58,105,71,492,271,410,344] (by decide +kernel)

theorem all_full : FullRank 3 S7 ∧ FullRank 3 C7 ∧ FullRank 5 S11 ∧ FullRank 5 C11 ∧
    FullRank 6 S13 ∧ FullRank 6 C13 ∧ FullRank 8 S17 ∧ FullRank 8 C17 ∧
    FullRank 9 S19 ∧ FullRank 9 C19 :=
  ⟨S7_full,C7_full,S11_full,C11_full,S13_full,C13_full,S17_full,C17_full,S19_full,C19_full⟩

end CyclotomicForms.UnifiedMatrices
