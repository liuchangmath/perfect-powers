import CyclotomicForms.Section11.SevenSplitDefs

/-! # The inert quadratic factors of Φ₅ for the two axis classes -/

namespace CyclotomicForms.Section11.SevenInert

def primes : List ℕ := [139,349,419,2029]

/-- All finite surviving x/y. The point y = 0 modulo ℓ is treated separately. -/
def slopes (ℓ : ℕ) : List ℕ :=
  match ℓ with
  | 139 => [0,1,65,77,138]
  | 349 => [0,1,73,145,153,202,207,330,348]
  | 419 => [0,1,22,77,90,115,206,234,284,299,368,400,418]
  | 2029 => [0,1,20,62,224,332,352,360,376,486,541,637,709,780,809,843,994,1098,1116,
      1189,1343,1404,1743,1819,1831,1943,1974,2014,2028]
  | _ => []

def traces (ℓ : ℕ) : ℕ × ℕ :=
  match ℓ with
  | 139 => (75,63)
  | 349 => (205,143)
  | 419 => (20,398)
  | 2029 => (1187,841)
  | _ => (0,0)

theorem parameters {ℓ : ℕ} (hp : ℓ ∈ primes) :
    ℓ.Prime ∧ ℓ + 1 = 7 * ((ℓ+1)/7) ∧ 10 ∣ (ℓ+1)/7 ∧
      ((traces ℓ).1^2 + (traces ℓ).1) % ℓ = 1 ∧
      ((traces ℓ).2^2 + (traces ℓ).2) % ℓ = 1 ∧ 2 < ℓ := by
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> exact ⟨by norm_num,by decide⟩

end CyclotomicForms.Section11.SevenInert
