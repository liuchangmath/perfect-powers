import CyclotomicForms.Squares.GlobalReady
import CyclotomicForms.Squares.FieldRamified
import CyclotomicForms.Squares.Units7
import CyclotomicForms.Squares.Units11
import CyclotomicForms.Squares.Units13
import CyclotomicForms.Squares.Units17
import CyclotomicForms.Squares.Units19

/-! Assemble the unit tests and inert cases. The principal ideal ring
instances are supplied by the small-norm ideal computation. -/
namespace CyclotomicForms.SquareDescent
open NumberField SquareField Squares.Units

set_option maxHeartbeats 1600000

section
local notation "T" => (t 7 (by decide))
local notation "R" => 𝓞 (K 7)
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem tests7 : Tests (4*(alpha7 T)^2-1) where
  pos := (coeff7 T (relation7 T rfl)).positive
  sign _ h := positive_7 h
  four _ h := mod_four_square_7 (by simpa only [SquareAt,show (2:R)^2=4 by norm_num] using h)

theorem inert7 [IsPrincipalIdealRing (𝓞 (K 7))] : ∀ ε, Ready 7 ε :=
  (coeff7 T (relation7 T rfl)).inert tests7 (prime_pi 7 (by decide))
    (Dyadic.inert7 (degree 7 (by decide)) (relation7 T rfl))

end

section
local notation "T" => (t 11 (by decide))
local notation "R" => 𝓞 (K 11)
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem tests11 : Tests (4*(alpha11 T)^2-1) where
  pos := (coeff11 T (relation11 T rfl)).positive
  sign _ h := positive_11 h
  four _ h := mod_four_square_11 (by simpa only [SquareAt,show (2:R)^2=4 by norm_num] using h)

theorem inert11 [IsPrincipalIdealRing (𝓞 (K 11))] : ∀ ε, Ready 11 ε :=
  (coeff11 T (relation11 T rfl)).inert tests11 (prime_pi 11 (by decide))
    (Dyadic.inert11 (degree 11 (by decide)) (relation11 T rfl))

end

section
local notation "T" => (t 13 (by decide))
local notation "R" => 𝓞 (K 13)
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem tests13 : Tests (4*(alpha13 T)^2-1) where
  pos := (coeff13 T (relation13 T rfl)).positive
  sign _ h := positive_13 h
  four _ h := mod_four_square_13 (by simpa only [SquareAt,show (2:R)^2=4 by norm_num] using h)

theorem inert13 [IsPrincipalIdealRing (𝓞 (K 13))] : ∀ ε, Ready 13 ε :=
  (coeff13 T (relation13 T rfl)).inert tests13 (prime_pi 13 (by decide))
    (Dyadic.inert13 (degree 13 (by decide)) (relation13 T rfl))

end

section
local notation "T" => (t 17 (by decide))
local notation "R" => 𝓞 (K 17)
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem tests17 : Tests (4*(alpha17 T)^2-1) where
  pos := (coeff17 T (relation17 T rfl)).positive
  sign _ h := positive_17 h
  four _ h := mod_four_square_17 (by simpa only [SquareAt,show (2:R)^2=4 by norm_num] using h)

end

section
local notation "T" => (t 19 (by decide))
local notation "R" => 𝓞 (K 19)
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

theorem tests19 : Tests (4*(alpha19 T)^2-1) where
  pos := (coeff19 T (relation19 T rfl)).positive
  sign _ h := positive_19 h
  four _ h := mod_four_square_19 (by simpa only [SquareAt,show (2:R)^2=4 by norm_num] using h)

theorem inert19 [IsPrincipalIdealRing (𝓞 (K 19))] : ∀ ε, Ready 19 ε :=
  (coeff19 T (relation19 T rfl)).inert tests19 (prime_pi 19 (by decide))
    (Dyadic.inert19 (degree 19 (by decide)) (relation19 T rfl))

end

end CyclotomicForms.SquareDescent
