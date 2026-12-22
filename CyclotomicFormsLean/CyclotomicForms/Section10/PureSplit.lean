import CyclotomicForms.Section10.PureEven
import CyclotomicForms.Section3.Packed

/-! At split primes the nonzero components have the same fifth-power character. -/
namespace CyclotomicForms.Section10.PureSplit
open Section11.Residue FifthResidue Section3
def primes : List ℕ := [751, 271, 251, 101, 661, 421, 401]

def slopes : ℕ → List ℕ
  | 751 => [0]
  | 271 => []
  | 251 => [0]
  | 101 => [0]
  | 661 => [595]
  | 421 => [308]
  | 401 => [0, 274, 341]
  | _ => []

def roots : ℕ → List ℕ
  | 751 => [80, 392, 460, 569]
  | 271 => [10, 100, 187, 244]
  | 251 => [20, 113, 149, 219]
  | 101 => [36, 84, 87, 95]
  | 661 => [197, 247, 406, 471]
  | 421 => [252, 279, 354, 377]
  | 401 => [39, 72, 318, 372]
  | _ => []

def chi (ℓ x : ℕ) : ℕ := (x % ℓ)^((ℓ-1)/5) % ℓ

def passes (ℓ s : ℕ) : Bool :=
  (roots ℓ).all fun t => (roots ℓ).all fun u =>
    ((s+t)%ℓ == 0) || ((s+u)%ℓ == 0) || (chi ℓ (s+t) == chi ℓ (s+u))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checked : primes.all (fun p => Packed.allBelow p
    (fun s => !(passes p s) || decide (s ∈ slopes p))) = true := by decide +kernel

variable {ℓ : ℕ} {x y : ℤ} {a : Fin 4 → ℤ}
theorem prime_props (hp : ℓ ∈ primes) : ℓ.Prime ∧ 5 ∣ ℓ-1 := by
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem root_props {t : ℕ} (hp : ℓ ∈ primes) (ht : t ∈ roots ℓ) :
    ((t:ZMod ℓ)^5 = 1) ∧ (1+(t:ZMod ℓ)+(t:ZMod ℓ)^2+(t:ZMod ℓ)^3+(t:ZMod ℓ)^4 = 0) := by
  have h : primes.all (fun p => (roots p).all fun r =>
    r^5 % p == 1 % p && (1+r+r^2+r^3+r^4) % p == 0) = true := by decide +kernel
  have hr := List.all_eq_true.mp (List.all_eq_true.mp h ℓ hp) t ht
  simp only [Bool.and_eq_true, beq_iff_eq] at hr
  constructor
  · have := (ZMod.natCast_eq_natCast_iff' _ _ ℓ).mpr hr.1
    push_cast at this
    exact this
  · have := (ZMod.natCast_eq_natCast_iff' _ 0 ℓ).mpr hr.2
    push_cast at this
    exact this

private def ev (v : V) (w : ZMod ℓ) : ZMod ℓ := v.a + v.b*w + v.c*w^2 + v.d*w^3

private theorem ev_prod {t : ℕ} (hp : ℓ ∈ primes) (ht : t ∈ roots ℓ) (v w : V) :
    ev (v.prod w) (t : ZMod ℓ) = ev v (t : ZMod ℓ) * ev w (t : ZMod ℓ) := by
  have hr := root_props hp ht
  simp only [ev, V.prod]
  push_cast
  linear_combination
    - ((v.b:ZMod ℓ)*w.d+v.c*w.c+v.d*w.b) * hr.2 -
    ((v.c:ZMod ℓ)*w.d+v.d*w.c+v.d*w.d*(t:ZMod ℓ)) * hr.1


private theorem local_eq {t : ℕ} (hp : ℓ ∈ primes) (ht : t ∈ roots ℓ)
    (hf : FifthFactor x y 0 0 0 a) :
    (x : ZMod ℓ) + (t : ZMod ℓ)*y = (ev (ofCoeffs a) (t : ZMod ℓ))^5 := by
  have h := congrArg (fun v => ev v (t : ZMod ℓ)) hf.pure_coordinates
  have hd : ev (prefactor 0 0 0) (t : ZMod ℓ) = 1 := by
    change ev (V.mk 1 0 0 0) (t : ZMod ℓ) = 1
    simp [ev]
  have hxy : ev (V.mk x y 0 0) (t:ZMod ℓ) = x + (t:ZMod ℓ)*y := by simp [ev,mul_comm]
  change ev (V.mk x y 0 0) (t:ZMod ℓ) = ev _ (t:ZMod ℓ) at h
  simp only [hxy,fifth,ev_prod hp ht,hd] at h
  rw [h]
  ring

private theorem val_pow (ℓ t : ℕ) :
    chi ℓ t = ((t : ZMod ℓ) ^ ((ℓ-1)/5)).val := by
  unfold chi
  rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_mod]


theorem slope (hp : ℓ ∈ primes) (hf : FifthFactor x y 0 0 0 a) (hy : ¬ (ℓ:ℤ) ∣ y) :
    ∃ s ∈ slopes ℓ, x ≡ (s:ℤ)*y [ZMOD (ℓ:ℤ)] := by
  let : Fact ℓ.Prime := ⟨(prime_props hp).1⟩
  have hy' : (y:ZMod ℓ) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
  let s := ((x:ZMod ℓ)/y).val
  have hs : (x:ZMod ℓ) = y * (s:ZMod ℓ) := by
    rw [show (s:ZMod ℓ) = (x:ZMod ℓ)/y from ZMod.natCast_zmod_val _,mul_div_cancel₀ _ hy']
  let n := (ℓ-1)/5
  have he (t : ℕ) (ht : t ∈ roots ℓ) (hn : (s+t) % ℓ ≠ 0) :
      ((y:ZMod ℓ) * (↑(s+t) : ZMod ℓ))^n = 1 := by
    let b := ev (ofCoeffs a) (t : ZMod ℓ)
    have h : (y:ZMod ℓ) * (↑(s+t) : ZMod ℓ) = b^5 := by
      rw [Nat.cast_add, mul_add, ← hs, mul_comm _ (t:ZMod ℓ)]
      exact local_eq hp ht hf
    have hne : (↑(s+t) : ZMod ℓ) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff, ← Nat.modEq_zero_iff_dvd]
      exact hn
    have hb : b ≠ 0 := by
      intro hb
      exact mul_ne_zero hy' hne (by rw [h,hb];simp)
    rw [h,← pow_mul,show 5*n = ℓ-1 from Nat.mul_div_cancel' (prime_props hp).2,
      ZMod.pow_card_sub_one_eq_one hb]
  have ok : passes ℓ s = true := by
    apply List.all_eq_true.mpr
    intro t ht
    apply List.all_eq_true.mpr
    intro u hu
    by_cases ht0 : (s+t)%ℓ = 0
    · simp [ht0]
    by_cases hu0 : (s+u)%ℓ = 0
    · simp [hu0]
    simp only [Bool.or_eq_true, beq_iff_eq]
    right
    rw [val_pow,val_pow]
    apply congrArg ZMod.val
    apply mul_left_cancel₀ (pow_ne_zero n hy')
    rw [← mul_pow,← mul_pow,he t ht ht0,he u hu hu0]
  refine ⟨s,?_,?_⟩
  · have h := Packed.at_index (List.all_eq_true.mp checked ℓ hp) (show s < ℓ from ZMod.val_lt _)
    simpa [ok] using h
  apply (ZMod.intCast_eq_intCast_iff _ _ ℓ).mp
  push_cast
  rw [hs,mul_comm]

end CyclotomicForms.Section10.PureSplit
