import CyclotomicForms.Section11.SevenInertAlgebra

/-! Frobenius on the two quadratic factors of the fifth cyclotomic polynomial. -/

namespace CyclotomicForms.Section11.SevenInert

open QuadraticAlgebra

variable {ℓ t m : ℕ} [Fact ℓ.Prime]

abbrev Q (ℓ t : ℕ) := QuadraticAlgebra (ZMod ℓ) (-1) t

local instance (p t : ℕ) [Fact p.Prime] : CharP (Q p t) p :=
  CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) (Q p t)) p (Fact.out : p.Prime).ne_zero

local notation "S" => Q ℓ t
local notation "w" => (QuadraticAlgebra.omega : Q ℓ t)
local notation "ι" => algebraMap (ZMod ℓ) (Q ℓ t)

/-- The two values of t solve t²+t=1. -/
private theorem omega_data (ht : (t^2 + t) % ℓ = 1) :
    1 + w + w^2 + w^3 + w^4 = 0 ∧ w^5 = 1 ∧ w^4 = (t:S) - w := by
  have h₀ : (t : ZMod ℓ)^2 + t = 1 := by
    have ht' := congrArg (fun n : ℕ ↦ (n : ZMod ℓ)) ht
    simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using ht'
  have h₁ : (t:S)^2 + t = 1 := by
    simpa only [map_add, map_pow, map_natCast, map_one] using congrArg ι h₀
  have h₂ : w^2 - (t:S)*w + 1 = 0 := by
    rw [sq, omega_mul_omega_eq_algebraMap, map_neg, map_one, map_natCast]
    ring
  have hf : 1 + w + w^2 + w^3 + w^4 = 0 := by
    linear_combination (w^2 + (1+(t:S))*w + 1) * h₂ + w^2 * h₁
  have h₅ : w^5 = 1 := by linear_combination (w-1) * hf
  exact ⟨hf,h₅, by linear_combination w^4 * h₂ + ((t:S)-w) * h₅⟩

private theorem frob_map (x : ZMod ℓ) : frobenius S ℓ (ι x) = ι x := by
  rw [frobenius_def, ← map_pow, ZMod.pow_card]

private theorem im_zero (ht : (t^2+t)%ℓ = 1) (hp : ℓ+1 = 7*m)
    (hm : 10 ∣ m) (hn : 2 < ℓ) {z : S} (hz : frobenius S ℓ z = z) : z.im = 0 := by
  obtain ⟨_,h5,h4⟩ := omega_data ht
  have hw : frobenius S ℓ w = (t:S) - w := by
    obtain ⟨d,rfl⟩ := hm
    rw [← h4, frobenius_def]
    calc
      w^ℓ = w^(5*(14*d-1)+4) := congrArg (fun n : ℕ ↦ w^n) (by omega)
      _ = _ := by rw [pow_add,pow_mul,h5,one_pow,one_mul]
  have hrep : ι z.re + ι z.im * w = z := by ext <;> simp
  have he : ι z.re + ι z.im * ((t:S) - w) = z := by
    have eq := congrArg (frobenius S ℓ) hrep
    rwa [map_add, map_mul, frob_map, frob_map, hw, hz] at eq
  have hi := congrArg QuadraticAlgebra.im he
  simp at hi
  have ht' : (2 : ZMod ℓ) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ) : ZMod ℓ) ≠ 0 from
      mt (ZMod.natCast_eq_zero_iff _ _).mp fun h ↦ hn.not_ge (Nat.le_of_dvd (by decide) h))
  apply (mul_eq_zero.mp _).resolve_left ht'
  linear_combination -hi

theorem necessary {x y k : ℤ} {ε : ℕ} {a : Fin 4 → ℤ}
    (ht : (t^2+t)%ℓ = 1) (hp : ℓ+1 = 7*m) (hm : 10 ∣ m) (hn : 2 < ℓ)
    (axis : SevenSplit.axis ε k) (hf : SeventhFactor x y k ε a)
    (hy : (y : ZMod ℓ) ≠ 0) (s : ℕ) (hs : (x : ZMod ℓ) = y*s) :
    (((s:S) + w)^m).im = 0 := by
  obtain ⟨h,h5,_⟩ := omega_data ht
  have hz := fixed_power h h5 hp hm axis hf
  have hx : (x : S) = y*s := by
    simpa only [map_intCast, map_natCast, map_mul] using congrArg ι hs
  have hy' : IsUnit (y:S) := by simpa only [map_intCast] using (isUnit_iff_ne_zero.mpr hy).map ι
  rw [hx, ← mul_add, mul_pow, map_mul, map_pow, map_intCast] at hz
  exact im_zero ht hp hm hn ((hy'.pow m).mul_right_inj.mp hz)

end CyclotomicForms.Section11.SevenInert
