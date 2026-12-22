import CyclotomicForms.Squares.UnitsRows
import CyclotomicForms.Squares.FieldOrbit
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The real signs of the circular units are obtained from a finite sine sum. -/
noncomputable section
namespace CyclotomicForms.Squares.Units
open NumberField Real SquareField

def dir {R : Type*} [CommRing R] (x : R) : ℕ → R
  | 0 => 1
  | 1 => x+1
  | k+2 => x*dir x (k+1)-dir x k

def gen {R : Type*} [CommRing R] (x : R) (k : ℕ) : R :=
  if k=0 then -1 else dir x k

theorem map_dir {R A : Type*} [CommRing R] [CommRing A] (f : R →+* A) (x : R) (k : ℕ) :
    f (dir x k)=dir (f x) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [dir]
  | one => simp [dir]
  | more k h₀ h₁ => rw [dir,dir,map_sub,map_mul,h₀,h₁]

theorem map_gen {R A : Type*} [CommRing R] [CommRing A] (f : R →+* A) (x : R) (k : ℕ) :
    f (gen x k)=gen (f x) k := by simp [gen,apply_ite f,map_dir]

private theorem sine_recur (x y : ℝ) :
    sin (y+2*x)=2*cos (2*x)*sin y-sin (y-2*x) := by
  rw [sin_add,sin_sub]
  ring

theorem dir_sin (x : ℝ) (k : ℕ) :
    dir (2*cos (2*x)) k * sin x=sin ((2*k+1)*x) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [dir]
  | one =>
    rw [dir,show (2*(↑(1:ℕ):ℝ)+1)*x=x+2*x by push_cast; ring,
      sine_recur,show x-2*x= -x by ring,sin_neg]
    ring
  | more k h₀ h₁ =>
    rw [dir,sub_mul,mul_assoc,h₁,h₀,
      show (2*(↑(k+2):ℝ)+1)*x=(2*(k+1)+1)*x+2*x by push_cast; ring,sine_recur,
      show (2*((k:ℝ)+1)+1)*x-2*x=(2*k+1)*x by ring]
    push_cast
    rfl

variable {p d : ℕ} [NeZero p]

private theorem mul_neg_iff_of_pos_right {a b : ℝ} (h : 0<b) : a*b<0 ↔ a<0 := by
  rw [← not_le,mul_nonneg_iff_of_pos_right h,not_le]

private theorem sine_sign (p n : ℕ) [NeZero p] (hn : n%p≠0) :
    sin (n*(π/p))<0 ↔ (n/p)%2=1 := by
  have hp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have hr : 0 < (n%p:ℕ)*(π/(p:ℝ)) := by
    have h := Nat.pos_of_ne_zero hn
    positivity
  have hl : (n%p:ℕ)*(π/(p:ℝ))<π := by
    rw [← mul_div_assoc,div_lt_iff₀ hp,mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.mod_lt n (NeZero.pos p)) pi_pos
  have he : (n:ℝ)*(π/p)=(n%p:ℕ)*(π/(p:ℝ))+(n/p:ℕ)*π := by
    have h : (n:ℝ)=(n%p:ℕ)+(p:ℝ)*(n/p:ℕ) := by
      exact_mod_cast (Nat.mod_add_div n p).symm
    rw [h,add_mul,mul_assoc (p:ℝ),mul_left_comm (p:ℝ),mul_div_cancel₀ _ hp.ne']
  rw [he,sin_add_nat_mul_pi]
  have hs := Real.sin_pos_of_pos_of_lt_pi hr hl
  rw [mul_neg_iff_of_pos_right hs]
  rcases Nat.even_or_odd (n/p) with he|ho
  · simp [he.neg_one_pow,Nat.even_iff.mp he]
  · simp [ho.neg_one_pow,Nat.odd_iff.mp ho]

private theorem embedding_exists (p : ℕ) [NeZero p] [Fact p.Prime] (hp : 2 < p)
    {j : ℕ} (hj : 0<j) (hj' : j<p) :
    ∃ f : 𝓞 (K p) →+* ℝ, f (t p hp)=2*cos (2*(j*(π/p))) := by
  let := SquareField.cyclo p
  let := cm p hp
  let ω : ℂ := Complex.exp (2*π*Complex.I/p)
  have hω : IsPrimitiveRoot ω p := by
    simpa [ω] using Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  let z : primitiveRoots p ℂ :=
    ⟨ω ^ j,(mem_primitiveRoots (NeZero.pos p)).mpr
      (hω.pow_of_coprime _ (coprime_of_lt p hj hj'))⟩
  let e := (primitive p).embeddingsEquivPrimitiveRoots ℂ
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos p))
  let f := (e.symm z).toRingHom
  have hf : f (root p)=ω^j := congrArg Subtype.val (e.apply_symm_apply z)
  let g := (IsTotallyReal.complexEmbedding_isReal
    (f.comp (algebraMap (K p) (L p)))).embedding
  refine ⟨g.comp (algebraMap (𝓞 (K p)) (K p)),?_⟩
  change (f (algebraMap (K p) (L p) (algebraMap (𝓞 (K p)) (K p) (t p hp)))).re=_
  rw [← IsScalarTower.algebraMap_apply,t_eq,← conjugate_root,map_add,
    IsCMField.complexEmbedding_complexConj,hf,Complex.add_re,Complex.conj_re,← two_mul]
  rw [show ω^j=Complex.exp (↑(2*(j*(π/p:ℝ)):ℝ)*Complex.I) by
    rw [show ω^j=Complex.exp (j*(2*π*Complex.I/p)) by rw [Complex.exp_nat_mul]]
    congr 1
    push_cast
    ring,Complex.exp_ofReal_mul_I_re]

variable [Fact p.Prime]

def evalReal (p d : ℕ) [NeZero p] [Fact p.Prime] (hp : 2<p) (hd : d<p) (i : Fin d) :
    𝓞 (K p) →+* ℝ :=
  (embedding_exists p hp (j:=d-i.val) (by omega) (by omega)).choose

theorem evalReal_t (hp : 2<p) (hd : d<p) (i : Fin d) :
    evalReal p d hp hd i (t p hp)=2*cos (2*((d-i.val:ℕ)*(π/p:ℝ))) :=
  (embedding_exists p hp (j:=d-i.val) (by omega) (by omega)).choose_spec

def signTest (p d k m : ℕ) : Prop :=
  ∀ i : Fin d, let n := (2*k+1)*(d-i.val)
    n%p≠0 ∧ (m.testBit i = true ↔ k=0 ∨ (n/p)%2=1)

instance (p d k m : ℕ) : Decidable (signTest p d k m) := by unfold signTest; infer_instance

theorem sign_gen (hp : 2<p) (hd : d<p) {k m : ℕ} (h : signTest p d k m) :
    Signs (evalReal p d hp hd) (gen (t p hp) k) m := by
  intro i
  obtain ⟨hn,he⟩ := h i
  rw [map_gen,evalReal_t,he,gen]
  by_cases hk : k=0
  · simp [hk]
  rw [ite_eq_right hk,or_iff_right hk]
  have hp' : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have hj : 0 < d-i.val := by omega
  have hlow : 0 < (d-i.val:ℕ)*(π/(p:ℝ)) := by positivity
  have hhigh : (d-i.val:ℕ)*(π/(p:ℝ)) < π := by
    rw [← mul_div_assoc,div_lt_iff₀ hp',mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (show d-i.val<p by omega)) pi_pos
  rw [← mul_neg_iff_of_pos_right (Real.sin_pos_of_pos_of_lt_pi hlow hhigh),dir_sin]
  have hh := sine_sign p ((2*k+1)*(d-i.val)) hn
  rw [← hh,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,mul_assoc]

end CyclotomicForms.Squares.Units
