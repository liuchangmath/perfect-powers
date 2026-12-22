import CyclotomicForms.Section3.SquareChecks

/-!
# Section 3.2. Exact square checks for p = 37 and 41 ≤ p < 157

Each declaration checks a complete interval, including its last integer
below the strict upper bound. The proof terms are checked by the kernel.
-/

namespace CyclotomicForms.Section3.SquareCheck

def indices : List ℕ := [41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151]

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem checked_37 : run 37 2 182 = true := by decide +kernel

private theorem checked_41 : run 41 2 55 = true := by decide +kernel
private theorem checked_43 : run 43 2 55 = true := by decide +kernel
private theorem checked_47 : run 47 2 55 = true := by decide +kernel
private theorem checked_53 : run 53 2 55 = true := by decide +kernel
private theorem checked_59 : run 59 2 55 = true := by decide +kernel
private theorem checked_61 : run 61 2 55 = true := by decide +kernel
private theorem checked_67 : run 67 2 55 = true := by decide +kernel
private theorem checked_71 : run 71 2 55 = true := by decide +kernel
private theorem checked_73 : run 73 2 55 = true := by decide +kernel
private theorem checked_79 : run 79 2 55 = true := by decide +kernel
private theorem checked_83 : run 83 2 55 = true := by decide +kernel
private theorem checked_89 : run 89 2 55 = true := by decide +kernel
private theorem checked_97 : run 97 2 55 = true := by decide +kernel
private theorem checked_101 : run 101 2 55 = true := by decide +kernel
private theorem checked_103 : run 103 2 55 = true := by decide +kernel
private theorem checked_107 : run 107 2 55 = true := by decide +kernel
private theorem checked_109 : run 109 2 55 = true := by decide +kernel
private theorem checked_113 : run 113 2 55 = true := by decide +kernel
private theorem checked_127 : run 127 2 55 = true := by decide +kernel
private theorem checked_131 : run 131 2 55 = true := by decide +kernel
private theorem checked_137 : run 137 2 55 = true := by decide +kernel
private theorem checked_139 : run 139 2 55 = true := by decide +kernel
private theorem checked_149 : run 149 2 55 = true := by decide +kernel
private theorem checked_151 : run 151 2 55 = true := by decide +kernel

theorem checked_large {p : ℕ} (h : p ∈ indices) : run p 2 55 = true := by
  have hc : indices.all (fun a => run a 2 55) = true := by
    simp only [indices, List.all_cons, List.all_nil, Bool.and_true,
      checked_41, checked_43, checked_47, checked_53, checked_59, checked_61, checked_67, checked_71, checked_73, checked_79, checked_83, checked_89, checked_97, checked_101, checked_103, checked_107, checked_109, checked_113, checked_127, checked_131, checked_137, checked_139, checked_149, checked_151]
  exact List.all_eq_true.mp hc p h

end CyclotomicForms.Section3.SquareCheck
