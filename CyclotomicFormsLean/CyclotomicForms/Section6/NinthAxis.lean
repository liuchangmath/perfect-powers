import CyclotomicForms.Section6.NinthInert
import CyclotomicForms.Section6.NinthAxisTable
import CyclotomicForms.Section6.NinthTypes

/-! The same inert places impose the three sets of local restrictions.
For the negative row we replace b by −b before testing its slope. -/

namespace CyclotomicForms.Section6.NinthNorm

variable {p ε : ℕ} {x y z k a b C : ℤ} {w : Fin 4 → ℤ}
namespace Local

private def first (x y : ℤ) : Row → ℤ
  | .main => 2*x^2-x*y+2*y^2
  | .pos => 3*x^2-4*x*y+3*y^2
  | .neg => 5*(x^2+y^2)

private def second (x y : ℤ) : Row → ℤ
  | .main => x*y
  | .pos => -(x-y)^2
  | .neg => -(x+y)^2

private theorem coordinates [Fact p.Prime] (hf : NinthFactor x y k ε w)
    (hs : IsSolution 5 x y z ε 9) (hp : p ∈ NinthInert.primes) :
    ∃ s ∈ NinthInert.slopes p, ∃ t : ZMod p, t ≠ 0 ∧
      (((x:ZMod p) = t*s ∧ (y:ZMod p) = t) ∨ ((y:ZMod p) = t*s ∧ (x:ZMod p) = t)) := by
  by_cases hy : (p:ℤ) ∣ y
  · have hx : (x : ZMod p) ≠ 0 := by
      intro hx
      have h := Int.dvd_gcd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx) hy
      rw [hs.hcop] at h
      exact (NinthInert.parameters hp).1.not_dvd_one h
    have hy' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hy
    exact ⟨0,zero_mem hp,x,hx,.inr ⟨by simp [hy'],rfl⟩⟩
  · obtain ⟨s,hmem,he⟩ := NinthInert.slope hp hf hy
    have hy' : (y : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
    refine ⟨s,hmem,y,hy',.inl ⟨?_,rfl⟩⟩
    rw [(ZMod.intCast_eq_intCast_iff _ _ p).mpr he]
    push_cast
    exact mul_comm _ _

private theorem neg_cast [Fact p.Prime] (n : ℕ) :
    ((p - n % p : ℕ) : ZMod p) = -(n:ZMod p) := by
  rw [Nat.cast_sub (Nat.mod_lt _ (NeZero.pos p)).le,ZMod.natCast_self,
    ZMod.natCast_mod,zero_sub]

set_option maxHeartbeats 700000 in
private theorem homogeneity [Fact p.Prime] (row : Row) {s : ℕ} {t : ZMod p}
    (h : ((x:ZMod p) = t*s ∧ (y:ZMod p) = t) ∨ ((y:ZMod p) = t*s ∧ (x:ZMod p) = t)) :
    (first x y row : ZMod p) = t^2 * q s row ∧
      (second x y row : ZMod p) = t^2 * signed p s row := by
  have h0 : 2*s ≤ s^2+1 := by
    suffices 2*(s:ℤ) ≤ (s:ℤ)^2+1 by exact_mod_cast this
    linarith only [sq_nonneg ((s:ℤ)-1)]
  have h1 : 4*s ≤ 3*(s^2+1) := by omega
  have h2 : s ≤ 2*(s^2+1) := by omega
  cases row <;> rcases h with ⟨hx,hy⟩ | ⟨hy,hx⟩ <;>
    simp only [first,second,signed,q,neg_cast,Nat.cast_sub h0,Nat.cast_sub h1,Nat.cast_sub h2] <;>
    push_cast <;> rw [hx,hy] <;> constructor <;> ring

private theorem pass [Fact p.Prime] (row : Row) (hp : p ∈ NinthInert.primes)
    {s : ℕ} (hs : s ∈ NinthInert.slopes p)
    {e d : ZMod p} (he : e ≠ 0)
    (h₀ : d * (M₀ a b : ZMod p) = e * (q s row : ZMod p)) (h₁ : d * (M₁ a b : ZMod p) = e * signed p s row) :
    Pass row.useAxis a b p := by
  have hd : d ≠ 0 := by
    intro h
    exact (mul_ne_zero he (q_ne_zero row hp hs)) (by rw [← h₀,h,zero_mul])
  have ha : (a : ZMod p) ≠ 0 := by
    intro ha
    apply mul_ne_zero he (q_ne_zero row hp hs)
    rw [← h₀]
    simp [M₀, ha]
  have hca : IsCoprime a (p:ℤ) := by
    apply IsCoprime.symm
    exact (Nat.prime_iff_prime_int.mp (NinthInert.parameters hp).1).coprime_iff_not_dvd.mpr
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha)
  let r := ((b:ZMod p)/a).val
  have hb : (b : ZMod p) = a * (r:ZMod p) := by
    rw [show (r:ZMod p) = (b:ZMod p)/a from ZMod.natCast_zmod_val _, mul_div_cancel₀ _ ha]
  refine ⟨hca, r, mem_residues row hp (show r < p from ZMod.val_lt _) hs ?_, ?_⟩
  · have hu : (M₀ a b : ZMod p) = (a:ZMod p)^9 * (u r : ZMod p) := by
      unfold M₀ u
      push_cast
      rw [hb]
      ring
    have hv : (M₁ a b : ZMod p) = (a:ZMod p)^9 * (v r : ZMod p) := by
      unfold M₁ v
      push_cast
      rw [hb]
      ring
    apply mul_left_cancel₀ (pow_ne_zero 9 ha)
    rw [← mul_assoc,← mul_assoc,← hu,← hv]
    apply mul_left_cancel₀ hd
    rw [← mul_assoc,← mul_assoc,h₀,h₁]
    ring
  · apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    push_cast
    exact hb.symm

private theorem pass_row (row : Row) {d : ℤ} (hs : IsSolution 5 x y z ε 9)
    (hf : NinthFactor x y k ε w) (hc : C=1 ∨ C=625 ∨ C=3125)
    (he : d*M₀ a b = 256*C*first x y row ∧ d*M₁ a b = 256*C*second x y row)
    (p : ℕ) (hp : p ∈ NinthInert.primes) : Pass row.useAxis a b p := by
  obtain ⟨hpr,_,_,_,_,_,h5⟩ := NinthInert.parameters hp
  let : Fact p.Prime := ⟨hpr⟩
  have hsmall (i : ℕ) (hi : 0 < i) (hb : i ≤ 5) : (i : ZMod p) ≠ 0 := by
    exact mt (ZMod.natCast_eq_zero_iff i p).mp fun h ↦ (show i < p by omega).not_ge (Nat.le_of_dvd hi h)
  have ht : (2 : ZMod p) ≠ 0 := by exact_mod_cast hsmall 2 (by decide) (by decide)
  have hv : (5 : ZMod p) ≠ 0 := by exact_mod_cast hsmall 5 (by decide) (by decide)
  have h256 : (256 : ZMod p) ≠ 0 := by
    rw [show (256:ZMod p)=(2:ZMod p)^8 by norm_num]
    exact pow_ne_zero 8 ht
  have hC : (C : ZMod p) ≠ 0 := by
    rcases hc with rfl|rfl|rfl
    · simp
    · rw [show ((625:ℤ):ZMod p)=(5:ZMod p)^4 by norm_num]
      exact pow_ne_zero 4 hv
    · rw [show ((3125:ℤ):ZMod p)=(5:ZMod p)^5 by norm_num]
      exact pow_ne_zero 5 hv
  obtain ⟨s,hmem,t,ht',h⟩ := coordinates hf hs hp
  obtain ⟨h₀,h₁⟩ := homogeneity row h
  refine pass row hp hmem (d := (d:ZMod p))
    (mul_ne_zero (mul_ne_zero h256 hC) (pow_ne_zero 2 ht')) ?_ ?_
  · rw [← Int.cast_mul,he.1,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,h₀,← mul_assoc]
  · rw [← Int.cast_mul,he.2,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,h₁,← mul_assoc]

end Local

theorem pass_axis (hs : IsSolution 5 x y z ε 9) (hf : NinthFactor x y k ε w)
    (hc : C = 1 ∨ C = 625) (_hr : axis ε k)
    (he : M₀ a b = 256*C*(2*x^2-x*y+2*y^2) ∧ M₁ a b = 256*C*x*y)
    (p : ℕ) (hp : p ∈ [179,449,719,1259,1439,809,359,269]) : Pass true a b p := by
  apply Local.pass_row .main (d := 1) hs hf (hc.imp_right Or.inl) _ p hp
  rw [one_mul,one_mul,he.1,he.2,Local.first,Local.second,mul_assoc (256*C)]
  exact ⟨rfl,rfl⟩

theorem pass_plus (hs : IsSolution 5 x y z ε 9) (hf : NinthFactor x y k ε w)
    (hc : C = 1 ∨ C = 625) (_hr : plus ε k)
    (he : M₀ a b = 256*C*(3*x^2-4*x*y+3*y^2) ∧ M₁ a b = -256*C*(x-y)^2)
    (p : ℕ) (hp : p ∈ [179,449,719,1259,1439,809,359,269]) : Pass false a b p := by
  apply Local.pass_row .pos (d := 1) hs hf (hc.imp_right Or.inl) _ p hp
  rw [one_mul,one_mul,he.1,he.2,Local.first,Local.second]
  constructor <;> ring

theorem pass_minus (hs : IsSolution 5 x y z ε 9) (hf : NinthFactor x y k ε w)
    (hc : C = 1 ∨ C = 3125) (_hr : minus ε k)
    (he : M₀ a b = 256*C*(x^2+y^2) ∧ 5*M₁ a b = 256*C*(x+y)^2)
    (p : ℕ) (hp : p ∈ [179,449,719,1259,1439,809,359,269]) : Pass false a (-b) p := by
  apply Local.pass_row .neg (d := 5) hs hf (hc.imp_right Or.inr) _ p hp
  have h0 : M₀ a (-b) = M₀ a b := by unfold M₀; ring
  have h1 : M₁ a (-b) = -M₁ a b := by unfold M₁; ring
  rw [h0,h1,mul_neg,he.1,he.2,Local.first,Local.second]
  constructor <;> ring

end CyclotomicForms.Section6.NinthNorm
