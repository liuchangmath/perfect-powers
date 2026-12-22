import CyclotomicForms.Section10.PureEven
import CyclotomicForms.Section10.PureInertDefs
import CyclotomicForms.Section11.SevenInertQuad

/-! Frobenius on the two quadratic factors of Φ₅ for the pure fifth-power case. -/

namespace CyclotomicForms.Section10.PureInert
open QuadraticAlgebra Section11.Residue
open Section11.SevenInert (eval_prod eval mul power)

section Algebra
variable {ℓ t m : ℕ} [Fact ℓ.Prime]

local instance (p t : ℕ) [Fact p.Prime] : CharP (Section11.SevenInert.Q p t) p :=
  CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) (Section11.SevenInert.Q p t)) p (Fact.out : p.Prime).ne_zero

local notation "S" => Section11.SevenInert.Q ℓ t
local notation "w" => (QuadraticAlgebra.omega : Section11.SevenInert.Q ℓ t)
local notation "ι" => algebraMap (ZMod ℓ) (Section11.SevenInert.Q ℓ t)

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

private theorem frob_omega (hp : ℓ+1 = 5*m) (h5 : w^5 = 1) :
    frobenius S ℓ w = w^4 := by
  have hw : frobenius S ℓ w * w = 1 := by
    rw [frobenius_def, ← pow_succ,hp,pow_mul,h5,one_pow]
  calc
    _ = frobenius S ℓ w * (w * w^4) := by rw [← pow_succ',h5,mul_one]
    _ = w^4 := by rw [← mul_assoc,hw,one_mul]

private theorem im_zero (ht : (t^2+t)%ℓ = 1) (hp : ℓ+1 = 5*m)
    (hn : 2 < ℓ) {z : S} (hz : frobenius S ℓ z = z) : z.im = 0 := by
  obtain ⟨_,h5,h4⟩ := omega_data ht
  have hw : frobenius S ℓ w = (t:S) - w := (frob_omega hp h5).trans h4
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

private theorem fixed {x y : ℤ} {v : Fin 4 → ℤ}
    (h : 1+w+w^2+w^3+w^4 = 0) (h5 : w^5 = 1) (hp : ℓ+1 = 5*m)
    (hf : FifthFactor x y 0 0 0 v) :
    frobenius S ℓ (((x : S) + y*w)^m) = ((x : S) + y*w)^m := by
  let f := frobenius S ℓ
  have hw : f w = w^4 := frob_omega hp h5
  have hw' : f (f w) = w := by
    rw [hw,map_pow,hw,←pow_mul,show 4*4=5*3+1 by rfl,pow_add,pow_mul,h5,one_pow,
      one_mul,pow_one]
  have hf' := congrArg (fun u ↦ eval u w) hf.pure_coordinates
  have hpref : FifthResidue.prefactor 0 0 0 = ⟨1,0,0,0⟩ := by rfl
  simp only [hpref,FifthResidue.fifth,eval_prod h h5] at hf'
  have hx : (x:S) + y*w = eval (ofCoeffs v) w ^ 5 := by
    rw [show (x:S) + y*w = eval ⟨x,y,0,0⟩ w by simp [eval],hf',
      show eval ⟨1,0,0,0⟩ w = 1 by simp [eval]]
    ring
  rw [hx,←pow_mul,←hp,pow_succ]
  let z := eval (ofCoeffs v) w
  have hff : f (f z) = z := by simp [z,eval,hw']
  change f (f z * z) = f z * z
  rw [map_mul,hff,mul_comm]

theorem necessary {x y : ℤ} {a : Fin 4 → ℤ}
    (ht : (t^2+t)%ℓ = 1) (hp : ℓ+1 = 5*m) (hn : 2 < ℓ)
    (hf : FifthFactor x y 0 0 0 a)
    (hy : (y : ZMod ℓ) ≠ 0) (s : ℕ) (hs : (x : ZMod ℓ) = y*s) :
    (((s:S) + w)^m).im = 0 := by
  obtain ⟨h,h5,_⟩ := omega_data ht
  have hz := fixed h h5 hp hf
  have hx : (x : S) = y*s := by
    simpa only [map_intCast, map_natCast, map_mul] using congrArg ι hs
  have hy' : IsUnit (y:S) := by simpa only [map_intCast] using (isUnit_iff_ne_zero.mpr hy).map ι
  rw [hx, ← mul_add, mul_pow, map_mul, map_pow, map_intCast] at hz
  exact im_zero ht hp hn ((hy'.pow m).mul_right_inj.mp hz)

end Algebra

variable {p t : ℕ} [Fact p.Prime]

private def lift (p t : ℕ) (v : ℕ × ℕ) : Section11.SevenInert.Q p t := ⟨v.1,v.2⟩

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

private theorem test_true {s : ℕ} (h : (((s : Section11.SevenInert.Q p t) + QuadraticAlgebra.omega)^((p+1)/5)).im = 0)
    (hm : (p+1)/5 < 2^7) : test p t s = true := by
  have he : lift p t (s,1) = (s : Section11.SevenInert.Q p t) + QuadraticAlgebra.omega := by
    ext <;> simp [lift]
  rw [← he, ← lift_power _ _ _ hm] at h
  rw [test, beq_iff_eq]
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h)

theorem slope {p : ℕ} {x y : ℤ} {v : Fin 4 → ℤ} (hp : p ∈ primes)
    (hf : FifthFactor x y 0 0 0 v)
    (hy : ¬ (p : ℤ) ∣ y) : ∃ s ∈ slopes p, x ≡ (s : ℤ)*y [ZMOD (p : ℤ)] := by
  obtain ⟨hprime,hp',hm',ht,ht',hn⟩ := parameters hp
  let : Fact p.Prime := ⟨hprime⟩
  have hy' : (y : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
  let s := ((x:ZMod p)/y).val
  have hs : (x : ZMod p) = y*s := by
    rw [show (s : ZMod p) = (x : ZMod p)/y from ZMod.natCast_zmod_val _,
      mul_div_cancel₀ _ hy']
  refine ⟨s,?_,?_⟩
  · have h₁ := test_true (necessary ht hp' hn hf hy' s hs) hm'
    have h₂ := test_true (necessary ht' hp' hn hf hy' s hs) hm'
    have hall := List.all_eq_true.mp checked p hp
    unfold checks at hall
    have hv := Section3.Packed.at_index hall (show s < p from ZMod.val_lt _)
    simpa only [h₁,h₂,Bool.and_self,Bool.not_true,Bool.false_or,List.contains_iff_mem] using hv
  · apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    push_cast
    rw [hs,mul_comm]

end CyclotomicForms.Section10.PureInert
