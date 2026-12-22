import CyclotomicForms.Section8.CubeSplitDefs

/-! Cubic characters. The affine list covers all finite slopes, and the point
at infinity fails at every prime in the corresponding list. -/
namespace CyclotomicForms.Section8.CubeSplit

set_option maxRecDepth 32000 in
set_option maxHeartbeats 48000000 in
private theorem table (m : Mode) :
    ∀ p ∈ splitPrimes m, passes m p 0 1 = false ∧
      ∀ t ∈ List.range p, passes m p 1 t = true → t ∈ residues m p := by
  cases m <;> decide +kernel

theorem finite {m : Mode} {p t : ℕ} (hp : p ∈ splitPrimes m)
    (ht : t < p) (h : passes m p 1 t = true) : t ∈ residues m p :=
  (table m p hp).2 t (List.mem_range.mpr ht) h

theorem infinity {m : Mode} {p : ℕ} (hp : p ∈ splitPrimes m) :
    passes m p 0 1 = false :=
  (table m p hp).1

end CyclotomicForms.Section8.CubeSplit
