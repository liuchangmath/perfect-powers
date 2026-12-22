import CyclotomicForms.Section11.SevenInertTable

/-! Each of these primes is −1 modulo 45.  The two quadratic factor tests
are imposed simultaneously on the finite slopes. -/
namespace CyclotomicForms.Section6.NinthInert
open Section11.SevenInert (power)

def primes : List ℕ := [179,449,719,1259,1439,809,359,269]

def slopes : ℕ → List ℕ
  | 179 => [0, 1, 76, 106, 178]
  | 449 => [0, 1, 167, 285, 448]
  | 719 => [0, 1, 18, 40, 171, 219, 251, 275, 331, 391, 534, 545, 718]
  | 1259 => [0, 1, 37, 193, 220, 491, 530, 578, 597, 620, 698, 736, 1159, 1225, 1258]
  | 1439 => [0, 1, 61, 73, 138, 171, 362, 463, 490, 519, 640, 702, 740, 765, 777, 933, 993, 1088, 1207, 1398, 1438]
  | 809 => [0, 1, 34, 119, 144, 158, 199, 240, 280, 309, 344, 443, 468, 509, 538, 606, 622, 681, 767, 783, 808]
  | 359 => [0, 1, 105, 106, 107, 127, 147, 255, 358]
  | 269 => [0, 1, 34, 73, 78, 164, 169, 182, 199, 224, 228, 263, 268]
  | _ => []

def traces : ℕ → ℕ × ℕ
  | 179 => (74, 104)
  | 449 => (165, 283)
  | 719 => (329, 389)
  | 1259 => (35, 1223)
  | 1439 => (700, 738)
  | 809 => (342, 466)
  | 359 => (105, 253)
  | 269 => (71, 197)
  | _ => (0,0)

theorem parameters {p : ℕ} (hp : p ∈ primes) :
    p.Prime ∧ p+1 = 9*((p+1)/9) ∧ (p+1)/9 < 2^8 ∧ 10 ∣ (p+1)/9 ∧
      ((traces p).1^2 + (traces p).1) % p = 1 ∧
      ((traces p).2^2 + (traces p).2) % p = 1 ∧ 5 < p := by
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by decide⟩

def test (p t s : ℕ) : Bool := (power p t (s,1) 8 ((p+1)/9)).2 % p == 0

def checks (p : ℕ) : Bool :=
  Section3.Packed.allBelow p fun s ↦
    !(test p (traces p).1 s && test p (traces p).2 s) || (slopes p).contains s

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem checked : primes.all checks = true := by decide +kernel

end CyclotomicForms.Section6.NinthInert
