import CyclotomicForms.Section8.FourthDefs

/-! The three pair tests exclude the point a=0; in the affine chart a=1
the permitted values of b occur in the stated local slope tables. -/
namespace CyclotomicForms.Section8.Fourth

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem table {ε : ℕ} (he : ε = 0 ∨ ε = 1) :
    ∀ p ∈ primes ε, passes ε p 0 1 = false ∧
      ∀ t ∈ List.range p, passes ε p 1 t = true → t ∈ residues ε p := by
  rcases he with rfl|rfl <;> decide +kernel

theorem finite {ε p t : ℕ} (he : ε = 0 ∨ ε = 1) (hp : p ∈ primes ε)
    (ht : t < p) (h : passes ε p 1 t = true) : t ∈ residues ε p :=
  (table he p hp).2 t (List.mem_range.mpr ht) h

theorem infinity {ε p : ℕ} (he : ε = 0 ∨ ε = 1) (hp : p ∈ primes ε) :
    passes ε p 0 1 = false :=
  (table he p hp).1

end CyclotomicForms.Section8.Fourth
