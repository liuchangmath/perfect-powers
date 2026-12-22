import CyclotomicForms.Squares.LocalPlace
import Mathlib.RingTheory.Coprime.Lemmas

/-! Depth and leading coefficient of an affine point at a dyadic place. -/
namespace CyclotomicForms.SquareDescent
open SevenSquareHalf WeierstrassCurve.Affine
variable {K k : Type*} [Field K] [Field k] {a b x y : K} {v : Place K k}
  {r s : k} {n m : ℕ}

namespace Place
structure Leading (v : Place K k) (x : K) (n : ℕ) (r : k) : Prop where
  pos : 0 < n
  ne : r ≠ 0
  red : v.Red (((2:K)^n)^2*x) r

open Classical in
noncomputable def xdepth (v : Place K k) (x : K) : ℕ :=
  if h : ∃ n r, v.Leading x n r then h.choose else 0

noncomputable def depth (v : Place K k) {a b : K} : (E a b).Point → ℕ
  | .zero => 0
  | .some x _ _ => v.xdepth x

theorem xdepth_spec (h : 0 < v.xdepth x) : ∃ r, v.Leading x (v.xdepth x) r := by
  unfold xdepth at *
  split
  · exact Exists.choose_spec ‹_›
  · split at h <;> simp_all

variable [CharZero K]

theorem Leading.le (h : v.Leading x n r) (g : v.Leading x m s) : m ≤ n := by
  by_contra! hh
  have h0 := ((v.red_pow_two v.two (show 0 < m-n by omega)).pow 2).mul h.red
  rw [← mul_assoc,← mul_pow,← pow_add,Nat.sub_add_cancel hh.le] at h0
  exact g.ne (by simpa using g.red.unique h0)

theorem Leading.unique (h : v.Leading x n r) (g : v.Leading x m s) : n = m ∧ r = s := by
  have he := le_antisymm (g.le h) (h.le g)
  subst m
  exact ⟨rfl,h.red.unique g.red⟩

theorem Leading.depth_eq (h : v.Leading x n r) : v.xdepth x = n := by
  have he : ∃ m s, v.Leading x m s := ⟨n,r,h⟩
  unfold xdepth
  rw [dite_eq_left he]
  obtain ⟨s,hs⟩ := he.choose_spec
  exact (hs.unique h).1

theorem of_nonintegral_sq (h : x ∉ v.O) : ∃ n r, v.Leading (x^2) n r := by
  obtain ⟨n,r,hn,hr,he⟩ := denominator h
  exact ⟨n,r^2,hn,pow_ne_zero 2 hr,by simpa only [mul_pow] using he.pow 2⟩

theorem int_res (v : Place K k) (i : ℤ) : (i:k) = 0 ∨ (i:k) = 1 := by
  rcases (show i = 2 * (i/2) ∨ i = 2 * (i/2) + 1 by omega) with h|h
  · left
    simpa only [Int.cast_mul,Int.cast_ofNat,v.two_zero,zero_mul] using
      congrArg (fun u : ℤ ↦ (u:k)) h
  · right
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,v.two_zero,
      zero_mul,zero_add] using congrArg (fun u : ℤ ↦ (u:k)) h

theorem Red.rational {q : ℚ} (h : v.Red (q:K) r) (hr : r ≠ 0) : r = 1 := by
  have hq : (q:K)*((q.den:ℤ):K)=(q.num:K) := by
    simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast,Int.cast_natCast] using
      congrArg (fun u : ℚ ↦ (u:K)) q.mul_den_eq_num
  have hm := h.mul (v.intCast q.den)
  rw [hq] at hm
  have ht := hm.unique (v.intCast q.num)
  rcases v.int_res q.den with hz|hz
  · rw [hz,mul_zero] at ht
    obtain ⟨a,b,he⟩ := q.isCoprime_num_den.map (Int.castRingHom k)
    change a*(q.num:k)+b*((q.den:ℤ):k)=1 at he
    rw [hz,← ht,mul_zero,mul_zero,add_zero] at he
    exact (zero_ne_one he).elim
  rw [hz,mul_one] at ht
  rcases v.int_res q.num with h0|h1
  · exact (hr (ht.trans h0)).elim
  exact ht.trans h1
end Place

namespace LocalParams
def safe (L : LocalParams a b v) : (E a b).Point → Prop
  | .zero => False
  | .some x _ _ => ∃ n r, v.Leading x n r ∧ r ≠ 1 ∧ r ≠ L.A*L.B

variable [CharZero K] (L : LocalParams a b v)

private theorem red_neg_one (h : v.Red ((x+1)/4) r) : v.Red x 1 := by
  have he := (v.four.mul h).sub v.one
  rw [mul_div_cancel₀ _ (by norm_num : (4:K) ≠ 0),add_sub_cancel_right,zero_mul,
      zero_sub,v.neg_eq] at he
  exact he

include L
theorem ra : v.Red a 1 := red_neg_one L.hA
theorem rb : v.Red b 1 := red_neg_one L.hB
theorem rab : v.Red (a*b) 1 := by simpa using L.ra.mul L.rb
theorem ha : a ≠ 0 := L.ra.ne one_ne_zero
theorem hb : b ≠ 0 := L.rb.ne one_ne_zero
theorem hab : a ≠ b := by
  rintro rfl
  apply L.sum0
  rw [L.hA.unique L.hB,← two_mul,v.two_zero,zero_mul]

theorem rD : v.Red ((1-a*b)/4) (L.A+L.B) := by
  have h := (L.hA.add L.hB).sub ((v.four.mul L.hA).mul L.hB)
  rw [zero_mul,zero_mul,sub_zero] at h
  convert h using 1
  ring

theorem twisted {z : K} (h : v.Red ((z-1)/4) 0) (q : ℚ) : z ≠ a*b*(q:K) := by
  intro he
  have hh := (h.add L.rD).div L.rab one_ne_zero
  rw [zero_add,div_one,he,show (a*b*(q:K)-1)/4+(1-a*b)/4=a*b*(((q-1)/4:ℚ):K)
    by push_cast; ring,mul_div_cancel_left₀ _ (mul_ne_zero L.ha L.hb)] at hh
  exact L.sum1 (hh.rational L.sum0)

theorem irrational (q : ℚ) : a*b*(q:K) ≠ 1 :=
  (L.twisted (by simpa using v.zero : v.Red ((1-1)/4) 0) q).symm

theorem away (X : (E a b).Point) (_hd : 0 < v.depth X) (hs : L.safe X) :
    ¬ Candidate a b X := by
  cases X with
  | zero => exact hs.elim
  | some x y h =>
    obtain ⟨n,r,hr,h1,_⟩ := hs
    rintro ⟨q,hq|hq⟩
    · have hh := hr.red
      rw [hq] at hh
      apply h1
      refine Place.Red.rational (v := v) (q := ((2:ℚ)^n)^2*q) ?_ hr.ne
      push_cast
      exact hh
    · have hh := hr.red.div L.rab one_ne_zero
      rw [hq,div_one,show ((2:K)^n)^2*(a*b*(q:K))/(a*b)=((2:K)^n)^2*(q:K)
        by field_simp [L.ha,L.hb]] at hh
      apply h1
      refine Place.Red.rational (v := v) (q := ((2:ℚ)^n)^2*q) ?_ hr.ne
      push_cast
      exact hh
end LocalParams
end CyclotomicForms.SquareDescent
