import CyclotomicForms.Section11.SevenResidues

/-! Mixed-radix indexing of the CRT sums for the local residue lists. -/
namespace CyclotomicForms.Section11.SevenNorm

def indexSum : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (p,w)::l, i =>
    w * (((residues p)[i % (residues p).length]?).getD 0) + indexSum l (i / (residues p).length)

def choices : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,_)::l => (residues p).length * choices l

def weightSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_,w)::l => w + weightSum l

end CyclotomicForms.Section11.SevenNorm

