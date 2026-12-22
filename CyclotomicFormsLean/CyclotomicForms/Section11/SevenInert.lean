import CyclotomicForms.Section11.SevenInertTable
import CyclotomicForms.Section11.SevenInertQuad

/-! Finite projective slopes at the four primes inert over the real quadratic factors. -/

namespace CyclotomicForms.Section11.SevenInert
open QuadraticAlgebra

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

private theorem test_true {s : ℕ} (h : (((s : Q p t) + QuadraticAlgebra.omega)^((p+1)/7)).im = 0)
    (hm : (p+1)/7 < 2^9) : test p t s = true := by
  have he : lift p t (s,1) = (s : Q p t) + QuadraticAlgebra.omega := by
    ext <;> simp [lift]
  rw [← he, ← lift_power _ _ _ hm] at h
  rw [test, beq_iff_eq]
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h)

theorem slope {ℓ ε : ℕ} {x y k : ℤ} {a : Fin 4 → ℤ} (hp : ℓ ∈ primes)
    (haxis : SevenSplit.axis ε k) (h : SeventhFactor x y k ε a)
    (hy : ¬ (ℓ : ℤ) ∣ y) : ∃ s ∈ slopes ℓ, x ≡ (s : ℤ)*y [ZMOD (ℓ : ℤ)] := by
  obtain ⟨hprime,hp',hm,ht,ht',hn⟩ := parameters hp
  let : Fact ℓ.Prime := ⟨hprime⟩
  have hy' : (y : ZMod ℓ) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
  let s := ((x:ZMod ℓ)/y).val
  have hs : (x : ZMod ℓ) = y*s := by
    rw [show (s : ZMod ℓ) = (x : ZMod ℓ)/y from ZMod.natCast_zmod_val _,
      mul_div_cancel₀ _ hy']
  refine ⟨s,?_,?_⟩
  · have hm' : (ℓ+1)/7 < 2^9 := by simp [primes] at hp; omega
    have h₁ := test_true (necessary ht hp' hm hn haxis h hy' s hs) hm'
    have h₂ := test_true (necessary ht' hp' hm hn haxis h hy' s hs) hm'
    have hall := List.all_eq_true.mp checked ℓ hp
    unfold checks at hall
    have hv := Section3.Packed.at_index hall (show s < ℓ from ZMod.val_lt _)
    simpa only [h₁,h₂,Bool.and_self,Bool.not_true,Bool.false_or,List.contains_iff_mem] using hv
  · apply (ZMod.intCast_eq_intCast_iff _ _ ℓ).mp
    push_cast
    rw [hs,mul_comm]

end CyclotomicForms.Section11.SevenInert
