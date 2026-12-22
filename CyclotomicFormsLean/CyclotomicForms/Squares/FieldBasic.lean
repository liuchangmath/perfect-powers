import CyclotomicForms.Section3.RealSize23

/-!
# The real cyclotomic field and its integral trace generator

The definition uses the maximal real subfield of the full cyclotomic
field. Its degree follows from the CM extension of degree two.
-/

noncomputable section
namespace CyclotomicForms.SquareField

open NumberField NumberField.IsCMField Polynomial

abbrev L (p : ℕ) [NeZero p] := CyclotomicField p ℚ
abbrev K (p : ℕ) [NeZero p] : Type := maximalRealSubfield (L p)

variable (p : ℕ) [NeZero p]

local instance cyclo : IsCyclotomicExtension {p} ℚ (L p) :=
  CyclotomicField.isCyclotomicExtension p ℚ

def root : L p := IsCyclotomicExtension.zeta p ℚ (L p)

theorem primitive : IsPrimitiveRoot (root p) p :=
  IsCyclotomicExtension.zeta_spec p ℚ (L p)

theorem totallyReal : IsTotallyReal (K p) := inferInstance

theorem cm (hp : 2 < p) : IsCMField (L p) :=
  IsCyclotomicExtension.Rat.isCMField (L p) (S := {p}) ⟨p, Set.mem_singleton _, hp⟩

theorem quadratic (hp : 2 < p) : Module.finrank (K p) (L p) = 2 := by
  let := cm p hp
  exact Algebra.IsQuadraticExtension.finrank_eq_two (K p) (L p)

theorem conjugate_root [IsCMField (L p)] :
    complexConj (L p) (root p) = (root p)⁻¹ := by
  let σ : L p →+* ℂ := Classical.choice inferInstance
  have hσ : IsPrimitiveRoot (σ (root p)) p := (primitive p).map_of_injective σ.injective
  apply σ.injective
  rw [complexEmbedding_complexConj, map_inv₀]
  apply mul_left_cancel₀ (hσ.ne_zero (NeZero.ne _))
  rw [Complex.mul_conj', hσ.norm'_eq_one (NeZero.ne _), Complex.ofReal_one, one_pow,
    mul_inv_cancel₀ (hσ.ne_zero (NeZero.ne _))]

private theorem exists_t (hp : 2 < p) :
    ∃ x : 𝓞 (K p), algebraMap (𝓞 (K p)) (L p) x = root p + (root p)⁻¹ := by
  let := cm p hp
  let z := (primitive p).toInteger
  let u := z + ringOfIntegersComplexConj (L p) z
  have hu : (u : L p) = root p + complexConj (L p) (root p) := rfl
  have h : complexConj (L p) (u : L p) = (u : L p) := by
    rw [hu, map_add, complexConj_apply_apply, add_comm]
  obtain ⟨x, hx⟩ := (IsCMField.RingOfIntegers.complexConj_eq_self_iff (L p) u).mp h
  exact ⟨x, hx.trans (hu.trans (by rw [conjugate_root]))⟩

def t (hp : 2 < p) : 𝓞 (K p) := (exists_t p hp).choose

theorem t_eq (hp : 2 < p) :
    algebraMap (𝓞 (K p)) (L p) (t p hp) = root p + (root p)⁻¹ :=
  (exists_t p hp).choose_spec

theorem injective : Function.Injective (algebraMap (𝓞 (K p)) (L p)) := by
  rw [IsScalarTower.algebraMap_eq (𝓞 (K p)) (K p) (L p)]
  exact (algebraMap (K p) (L p)).injective.comp RingOfIntegers.coe_injective

theorem degree [Fact p.Prime] (hp : 2 < p) : Module.finrank ℚ (K p) = (p-1)/2 := by
  have h := Module.finrank_mul_finrank ℚ (K p) (L p)
  rw [quadratic p hp, IsCyclotomicExtension.Rat.finrank p (L p),
    Nat.totient_prime (Fact.out : p.Prime)] at h
  omega

theorem root_ne_inv (hp : 2 < p) : root p ≠ (root p)⁻¹ := by
  intro h
  have h2 : root p ^ 2 = 1 := by
    rw [sq]
    exact (congrArg (root p * ·) h).trans (mul_inv_cancel₀ ((primitive p).ne_zero (NeZero.ne _)))
  exact hp.not_ge (Nat.le_of_dvd (by decide) (((primitive p).pow_eq_one_iff_dvd _).mp h2))

theorem root_quad (hp : 2 < p) :
    root p ^ 2 = algebraMap (𝓞 (K p)) (L p) (t p hp) * root p - 1 := by
  rw [t_eq, add_mul, inv_mul_cancel₀ ((primitive p).ne_zero (NeZero.ne _)), sq, add_sub_cancel_right]

private theorem coords (hp : 2 < p) (x : 𝓞 (L p)) :
    ∃ a b : Algebra.adjoin ℤ ({t p hp} : Set (𝓞 (K p))),
      (x : L p) = algebraMap (𝓞 (K p)) (L p) a.val +
        algebraMap (𝓞 (K p)) (L p) b.val * root p := by
  let R := Algebra.adjoin ℤ ({t p hp} : Set (𝓞 (K p)))
  let u : R := ⟨t p hp, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have htop := (primitive p).integralPowerBasis.adjoin_gen_eq_top
  rw [(primitive p).integralPowerBasis_gen] at htop
  have hx : x ∈ Algebra.adjoin ℤ ({(primitive p).toInteger} : Set (𝓞 (L p))) := by
    rw [htop]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff.mp hy]
    refine ⟨0, 1, ?_⟩
    simp
    rfl
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,ha⟩ := hx
    obtain ⟨c,d,hc⟩ := hy
    refine ⟨a+c,b+d,?_⟩
    simp [ha, hc]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,ha⟩ := hx
    obtain ⟨c,d,hc⟩ := hy
    refine ⟨a*c-b*d,b*c+a*d+u*b*d,?_⟩
    simp [ha,hc,u,R]
    linear_combination algebraMap (𝓞 (K p)) (L p) b.val *
      algebraMap (𝓞 (K p)) (L p) d.val * root_quad p hp

theorem adjoin (hp : 2 < p) :
    Algebra.adjoin ℤ ({t p hp} : Set (𝓞 (K p))) = ⊤ := by
  let := cm p hp
  let g := algebraMap (𝓞 (K p)) (L p)
  have hfix (x : 𝓞 (K p)) : complexConj (L p) (g x) = g x :=
    complexConj_apply_eq_self (L p) (x : K p)
  apply top_unique
  intro x _
  obtain ⟨a,b,he⟩ := coords p hp (algebraMap (𝓞 (K p)) (𝓞 (L p)) x)
  change g x = g a.val + g b.val * root p at he
  have hc := congrArg (complexConj (L p)) he
  rw [map_add, map_mul, hfix, hfix, hfix, conjugate_root] at hc
  have hb : g b.val * (root p - (root p)⁻¹) = 0 := by linear_combination hc - he
  have hz := (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr (root_ne_inv p hp))
  rw [hz,zero_mul,add_zero] at he
  exact (injective p he).symm ▸ a.property

theorem integers (hp : 2 < p) (x : 𝓞 (K p)) : ∃ f : ℤ[X], x = aeval (t p hp) f := by
  have h := adjoin p hp
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  have hx : x ∈ (aeval (R := ℤ) (t p hp)).range := by rw [h]; trivial
  obtain ⟨f,hf⟩ := hx
  exact ⟨f,hf.symm⟩

def pb (hp : 2 < p) : PowerBasis ℤ (𝓞 (K p)) :=
  PowerBasis.ofAdjoinEqTop' (Algebra.IsIntegral.isIntegral _) (adjoin p hp)

theorem pb_gen (hp : 2 < p) : (pb p hp).gen = t p hp :=
  PowerBasis.ofAdjoinEqTop'_gen _ _

theorem minpoly_degree [Fact p.Prime] (hp : 2 < p) :
    (minpoly ℤ (t p hp)).natDegree = (p-1)/2 := by
  rw [← pb_gen p hp, PowerBasis.natDegree_minpoly, ← PowerBasis.finrank,
    RingOfIntegers.rank, degree p hp]

end CyclotomicForms.SquareField

