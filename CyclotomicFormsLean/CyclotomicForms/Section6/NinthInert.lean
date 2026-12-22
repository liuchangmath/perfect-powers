import CyclotomicForms.Section6.NinthInertAlgebra
import CyclotomicForms.Section6.NinthInertDefs
import CyclotomicForms.Section11.SevenInertQuad

namespace CyclotomicForms.Section6.NinthInert
open QuadraticAlgebra
open Section11.SevenInert (Q mul power)

section Algebra

variable {ℓ t m : ℕ} [Fact ℓ.Prime]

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

private theorem im_zero (ht : (t^2+t)%ℓ = 1) (hp : ℓ+1 = 9*m)
    (hm : 10 ∣ m) (hn : 2 < ℓ) {z : S} (hz : frobenius S ℓ z = z) : z.im = 0 := by
  obtain ⟨_,h5,h4⟩ := omega_data ht
  have hw : frobenius S ℓ w = (t:S) - w := by
    obtain ⟨d,rfl⟩ := hm
    rw [← h4, frobenius_def]
    calc
      w^ℓ = w^(5*(18*d-1)+4) := congrArg (fun n : ℕ ↦ w^n) (by omega)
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
    (ht : (t^2+t)%ℓ = 1) (hp : ℓ+1 = 9*m) (hm : 10 ∣ m) (hn : 2 < ℓ)
    (hf : NinthFactor x y k ε a)
    (hy : (y : ZMod ℓ) ≠ 0) (s : ℕ) (hs : (x : ZMod ℓ) = y*s) :
    (((s:S) + w)^m).im = 0 := by
  obtain ⟨h,h5,_⟩ := omega_data ht
  have hz := fixed_power h h5 hp hm hf
  have hx : (x : S) = y*s := by
    simpa only [map_intCast, map_natCast, map_mul] using congrArg ι hs
  have hy' : IsUnit (y:S) := by simpa only [map_intCast] using (isUnit_iff_ne_zero.mpr hy).map ι
  rw [hx, ← mul_add, mul_pow, map_mul, map_pow, map_intCast] at hz
  exact im_zero ht hp hm hn ((hy'.pow m).mul_right_inj.mp hz)

end Algebra

variable {p t : ℕ} [Fact p.Prime]

private def lift (p t : ℕ) (v : ℕ × ℕ) : Q p t := ⟨v.1,v.2⟩

private theorem lift_mul (v w : ℕ × ℕ) :
    lift p t (mul p t v w) = lift p t v * lift p t w := by
  have hm := Nat.mod_lt (v.2*w.2) (NeZero.pos p)
  have hle : v.2*w.2 % p ≤ v.1*w.1+p := by omega
  ext <;> simp only [lift, mul, ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, ZMod.natCast_self]
  ring

private theorem lift_power (v : ℕ × ℕ) (n m : ℕ) (hm : m < 2^n) :
    lift p t (power p t v n m) = (lift p t v)^m := by
  induction n generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    rw [this,power,pow_zero]
    ext <;> simp [lift]
  | succ n ih =>
    rw [pow_succ] at hm
    have hhalf : m/2 < 2^n := by omega
    rw [power]
    split
    · rw [lift_mul,ih _ hhalf,← pow_add, show m/2+m/2=m by omega]
    · rw [lift_mul,lift_mul,ih _ hhalf,←pow_add,←pow_succ,show m/2+m/2+1=m by omega]

private theorem test_true {s : ℕ} (h : (((s : Q p t) + QuadraticAlgebra.omega)^((p+1)/9)).im = 0)
    (hm : (p+1)/9 < 2^8) : test p t s = true := by
  have he : lift p t (s,1) = (s : Q p t) + QuadraticAlgebra.omega := by
    ext <;> simp [lift]
  rw [← he, ← lift_power _ _ _ hm] at h
  rw [test, beq_iff_eq]
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h)

theorem slope {ℓ ε : ℕ} {x y k : ℤ} {a : Fin 4 → ℤ} (hp : ℓ ∈ primes)
    (h : NinthFactor x y k ε a)
    (hy : ¬ (ℓ : ℤ) ∣ y) : ∃ s ∈ slopes ℓ, x ≡ (s : ℤ)*y [ZMOD (ℓ : ℤ)] := by
  obtain ⟨hprime,hp',hm',hm,ht,ht',hn5⟩ := parameters hp
  let : Fact ℓ.Prime := ⟨hprime⟩
  have hy' : (y : ZMod ℓ) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
  let s := ((x:ZMod ℓ)/y).val
  have hs : (x : ZMod ℓ) = y*s := by
    rw [show (s : ZMod ℓ) = (x : ZMod ℓ)/y from ZMod.natCast_zmod_val _,
      mul_div_cancel₀ _ hy']
  refine ⟨s,?_,?_⟩
  · have hn : 2 < ℓ := by omega
    have h₁ := test_true (necessary ht hp' hm hn h hy' s hs) hm'
    have h₂ := test_true (necessary ht' hp' hm hn h hy' s hs) hm'
    have hall := List.all_eq_true.mp checked ℓ hp
    unfold checks at hall
    have hv := Section3.Packed.at_index hall (show s < ℓ from ZMod.val_lt _)
    simpa only [h₁,h₂,Bool.and_self,Bool.not_true,Bool.false_or,List.contains_iff_mem] using hv
  · apply (ZMod.intCast_eq_intCast_iff _ _ ℓ).mp
    push_cast
    rw [hs,mul_comm]

end CyclotomicForms.Section6.NinthInert
