import CyclotomicForms.Squares.FieldBasic
import Mathlib.NumberTheory.Cyclotomic.Gal

/-! # The real Galois automorphisms and Frobenius at 2 -/

noncomputable section
namespace CyclotomicForms.SquareField
open NumberField IsCyclotomicExtension Polynomial

variable (p : ℕ) [NeZero p]

attribute [local instance] cyclo

private def restrictReal (σ : L p ≃+* L p) : K p ≃+* K p where
  toFun x := ⟨σ x, fun τ ↦ x.property (τ.comp σ.toRingHom)⟩
  invFun x := ⟨σ.symm x, fun τ ↦ x.property (τ.comp σ.symm.toRingHom)⟩
  left_inv _ := Subtype.ext (σ.symm_apply_apply _)
  right_inv _ := Subtype.ext (σ.apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add σ _ _)
  map_mul' _ _ := Subtype.ext (map_mul σ _ _)

def aut (i : ℕ) (hi : i.Coprime p) : K p ≃+* K p :=
  restrictReal p (fromZetaAut ((primitive p).pow_of_coprime i hi)
    (cyclotomic.irreducible_rat (NeZero.pos p))).toRingEquiv

def σ (i : ℕ) (hi : i.Coprime p) : 𝓞 (K p) ≃+* 𝓞 (K p) :=
  RingOfIntegers.mapRingEquiv (aut p i hi)

theorem sigma_t (hp : 2 < p) (i : ℕ) (hi : i.Coprime p) :
    algebraMap (𝓞 (K p)) (L p) (σ p i hi (t p hp)) =
      root p ^ i + (root p)⁻¹ ^ i := by
  let g := fromZetaAut ((primitive p).pow_of_coprime i hi)
    (cyclotomic.irreducible_rat (NeZero.pos p))
  have h : g (root p) = root p ^ i :=
    fromZetaAut_spec ((primitive p).pow_of_coprime i hi)
      (cyclotomic.irreducible_rat (NeZero.pos p))
  change g (algebraMap (𝓞 (K p)) (L p) (t p hp)) = _
  rw [t_eq, map_add, map_inv₀, h, inv_pow]

theorem sigma_norm (i : ℕ) (hi : i.Coprime p) (x : 𝓞 (K p)) :
    Algebra.norm ℤ (σ p i hi x) = Algebra.norm ℤ x := by
  exact (Algebra.norm_eq_of_equiv_equiv (RingEquiv.refl ℤ) (σ p i hi)
    (by ext; simp) x).symm

def tracePoly {R : Type*} [CommRing R] (x : R) : ℕ → R
  | 0 => 2
  | 1 => x
  | n+2 => x * tracePoly x (n+1) - tracePoly x n

theorem trace_eval (hp : 2 < p) (i : ℕ) :
    algebraMap (𝓞 (K p)) (L p) (tracePoly (t p hp) i) = root p ^ i + (root p)⁻¹ ^ i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [tracePoly,one_add_one_eq_two,map_ofNat]
  | one => simpa [tracePoly] using t_eq p hp
  | more i h₁ h₂ =>
    rw [tracePoly, map_sub, map_mul, h₁, h₂, t_eq]
    linear_combination ((root p)^i + ((root p)⁻¹)^i) *
      mul_inv_cancel₀ ((primitive p).ne_zero (NeZero.ne _))

theorem sigma_trace (hp : 2 < p) (i : ℕ) (hi : i.Coprime p) :
    σ p i hi (t p hp) = tracePoly (t p hp) i :=
  injective p ((sigma_t p hp i hi).trans (trace_eval p hp i).symm)

omit [NeZero p] in
theorem coprime_of_lt [Fact p.Prime] {i : ℕ} (hi : 0 < i) (hi' : i < p) :
    i.Coprime p := by
  rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
  exact fun hd ↦ hi'.not_ge (Nat.le_of_dvd hi hd)

def φ [Fact p.Prime] (hp : 2 < p) : 𝓞 (K p) →+* 𝓞 (K p) :=
  (σ p 2 (coprime_of_lt p (by decide) hp)).toRingHom

theorem phi_t [Fact p.Prime] (hp : 2 < p) :
    φ p hp (t p hp) = (t p hp)^2 - 2 := by
  change σ p 2 _ (t p hp) = _
  rw [sigma_trace, tracePoly, tracePoly, tracePoly, sq]

theorem sigma_three [Fact p.Prime] (hp : 3 < p) :
    σ p 3 (coprime_of_lt p (by decide) hp) (t p (by omega)) =
      (t p (by omega))^3 - 3*(t p (by omega)) := by
  rw [sigma_trace]
  simp only [tracePoly]
  ring

end CyclotomicForms.SquareField
