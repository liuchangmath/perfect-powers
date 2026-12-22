import CyclotomicForms.Section8.AtRoots
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# §6. Units modulo cubes at p = 7

Dirichlet's fundamental system supplies nine representatives, since
the unit rank is two and the torsion has order fourteen. Evaluations
at 21 and 21² modulo 43 distinguish the nine products of the two
cyclotomic units. Hence they realize all classes modulo cubes.
-/

namespace CyclotomicForms.Section6

open NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K] {ξ : K}

namespace SevenUnit

theorem rank_two (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K] :
    NumberField.Units.rank K = 2 := by
  rw [NumberField.Units.rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero K (by decide : 2 < 7),
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 7 K,
    Nat.totient_prime (by decide : Nat.Prime 7)]

abbrev Index (K : Type*) [Field K] [NumberField K] := Fin (NumberField.Units.rank K) → Fin 3

noncomputable def reprUnit (K : Type*) [Field K] [NumberField K] (r : Index K) : (𝓞 K)ˣ :=
  ∏ i, (NumberField.Units.fundSystem K i) ^ (r i).val

theorem representative (u : (𝓞 K)ˣ) :
    ∃ (r : Index K) (v : (𝓞 K)ˣ), u = reprUnit K r * v^3 := by
  obtain ⟨⟨ζ,e⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  have hζ : (ζ.val)^14 = 1 := by
    have h := NumberField.Units.pow_torsionOrder_eq_one K ζ.property
    rwa [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 7),
      ite_eq_right (by decide : ¬ Even 7)] at h
  let r : Index K := fun i => ⟨(e i % 3).toNat, by omega⟩
  let t (i : Fin (NumberField.Units.rank K)) := e i / 3
  let F := NumberField.Units.fundSystem K
  have he (i : Fin (NumberField.Units.rank K)) :
      F i ^ e i = F i ^ (r i).val * (F i ^ t i)^3 := by
    rw [← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_add]
    congr 1
    dsimp [r,t]
    omega
  have hh : (ζ.val^5)^3 = ζ.val := by
    rw [← pow_mul,show 5*3 = 14+1 by rfl,pow_succ,hζ,one_mul]
  refine ⟨r,ζ.val^5 * ∏ i, F i ^ t i,?_⟩
  change u = ζ.val * ∏ i, F i ^ e i at hu
  rw [hu,mul_pow,hh]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_pow]
  unfold reprUnit
  dsimp only [F]
  ac_rfl

theorem explicit_units {R : Type*} [CommRing R] [IsDomain R] {w : R}
    (hw : IsPrimitiveRoot w 7) :
    ∃ U V : Rˣ, (U : R) = 1+w ∧ (V : R) = 1+w+w^2 := by
  have hg := hw.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ] at hg
  have hU : (1+w) * (-(w+w^3+w^5)) = 1 := by linear_combination -hg
  have hV : (1+w+w^2) * (-(w+w^4)) = 1 := by linear_combination -hg
  exact ⟨⟨_,_,hU,(mul_comm _ _).trans hU⟩,⟨_,_,hV,(mul_comm _ _).trans hV⟩,rfl,rfl⟩

private theorem root_21 : IsPrimitiveRoot (21 : ZMod 43) 7 := by
  refine (IsPrimitiveRoot.iff (by decide)).mpr ⟨by decide,?_⟩
  intro i hi hl
  interval_cases i <;> decide

abbrev Exponents := Fin 3 × Fin 3

private def residue (r : Exponents) (t : ZMod 43) :=
  ((1+t)^r.1.val * (1+t+t^2)^r.2.val)^14

private theorem distinguish : ∀ r s : Exponents, residue r 21 = residue s 21 →
    residue r (21^2) = residue s (21^2) → r = s := by
  decide +kernel

omit [NumberField K] [IsCyclotomicExtension {7} ℚ K] in
private theorem kill_cube (f : 𝓞 K →+* ZMod 43) {u v w : (𝓞 K)ˣ} (h : u = v*w^3) :
    (f (u : 𝓞 K))^14 = (f (v : 𝓞 K))^14 := by
  have : Fact (Nat.Prime 43) := ⟨by decide⟩
  have hw : f (w : 𝓞 K) ≠ 0 := (w.isUnit.map f).ne_zero
  rw [h,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,mul_pow,
    ← pow_mul,show 3*14 = 43-1 by rfl,ZMod.pow_card_sub_one_eq_one hw,mul_one]

private theorem cover (hξ : IsPrimitiveRoot ξ 7) (U V : (𝓞 K)ˣ)
    (hU : (U : 𝓞 K) = 1+hξ.toInteger)
    (hV : (V : 𝓞 K) = 1+hξ.toInteger+hξ.toInteger^2) (u : (𝓞 K)ˣ) :
    ∃ (r : Exponents) (v : (𝓞 K)ˣ), u = (U^r.1.val * V^r.2.val) * v^3 := by
  let W (r : Exponents) := U^r.1.val * V^r.2.val
  choose ι g hg using fun r : Exponents => representative (W r)
  have evaluate (r : Exponents) (f : 𝓞 K →+* ZMod 43) :
      residue r (f hξ.toInteger) = (f (reprUnit K (ι r) : 𝓞 K))^14 := by
    rw [← kill_cube f (hg r)]
    simp only [W,Units.val_mul,Units.val_pow_eq_pow_val,hU,hV,map_mul,map_pow,map_one,map_add,
      residue]
  have hinj : Function.Injective ι := by
    intro r s he
    have : Fact (Nat.Prime 43) := ⟨by decide⟩
    have h (t : ZMod 43) (ht : IsPrimitiveRoot t 7) : residue r t = residue s t := by
      obtain ⟨f,hf⟩ := exists_split_evaluation hξ (by decide : 7 ∣ 43 - 1) ht
      rw [← hf,evaluate,evaluate,he]
    exact distinguish r s (h _ root_21) (h _ (root_21.pow_of_coprime 2 (by decide)))
  have hbij : Function.Bijective ι := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,?_⟩
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,rank_two K]
    rfl
  obtain ⟨i,v,hv⟩ := representative u
  obtain ⟨r,hr⟩ := hbij.surjective i
  refine ⟨r,v / g r,?_⟩
  change u = W r * (v/g r)^3
  rw [hv,hg,hr,div_pow]
  rw [mul_assoc,mul_comm ((g r)^3),div_mul_cancel]

end SevenUnit

theorem seven_cube_units (hξ : IsPrimitiveRoot ξ 7) (u : (𝓞 K)ˣ) :
    ∃ (a b : ℕ) (γ : 𝓞 K), a < 3 ∧ b < 3 ∧
      (u : 𝓞 K) = (1+hξ.toInteger)^a * (1+hξ.toInteger+hξ.toInteger^2)^b * γ^3 := by
  obtain ⟨U,V,hU,hV⟩ := SevenUnit.explicit_units hξ.toInteger_isPrimitiveRoot
  obtain ⟨r,v,hv⟩ := SevenUnit.cover hξ U V hU hV u
  refine ⟨r.1.val,r.2.val,v,r.1.isLt,r.2.isLt,?_⟩
  simp only [hv,Units.val_mul,Units.val_pow_eq_pow_val,hU,hV]

end CyclotomicForms.Section6
