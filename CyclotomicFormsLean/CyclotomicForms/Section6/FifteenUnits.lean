import CyclotomicForms.Section6.SevenUnit
import CyclotomicForms.Section6.FifteenData

/-! The 81 classes of units modulo cubes in the fifteenth cyclotomic field.
Four reductions at 31 distinguish all representatives, including torsion. -/

namespace CyclotomicForms.Section6.FifteenUnits
open NumberField FifteenData

abbrev Exp := Fin 3 × Fin 3 × Fin 3 × Fin 3

def value {R : Type*} [CommRing R] (r : Exp) (x w : R) : R :=
  expr x w r.1.val r.2.1.val r.2.2.1.val * (x+x^4)^r.2.2.2.val

private def res (r : Exp) (y : ZMod 31) := (value r (y^3) (y^5))^10

set_option maxHeartbeats 1200000 in
private theorem distinct : ∀ r s : Exp, res r point0 = res s point0 →
    res r point1 = res s point1 → res r point2 = res s point2 →
    res r point3 = res s point3 → r = s := by decide +kernel

private theorem points : IsPrimitiveRoot point0 15 ∧ IsPrimitiveRoot point1 15 ∧
    IsPrimitiveRoot point2 15 ∧ IsPrimitiveRoot point3 15 := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply (IsPrimitiveRoot.iff (by decide)).mpr <;>
    refine ⟨by decide,?_⟩ <;> intro i hi hl <;> interval_cases i <;> decide

variable {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {15} ℚ L]

private theorem rank_three (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {15} ℚ L] : NumberField.Units.rank L = 3 := by
  rw [NumberField.Units.rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero L (by decide : 2 < 15),
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 15 L]
  decide +kernel

abbrev Index (L : Type*) [Field L] [NumberField L] := Fin 3 × SevenUnit.Index L

noncomputable def reprUnit (W : (𝓞 L)ˣ) (r : Index L) :=
  W ^ r.1.val * SevenUnit.reprUnit L r.2

theorem representative (W : (𝓞 L)ˣ) (hw : IsPrimitiveRoot (W : 𝓞 L) 3) (u : (𝓞 L)ˣ) :
    ∃ (r : Index L) (v : (𝓞 L)ˣ), u = reprUnit W r * v^3 := by
  obtain ⟨⟨ζ,e⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod L u
  have hζ : (ζ.val^10)^3 = 1 := by
    rw [← pow_mul,show 10*3 = NumberField.Units.torsionOrder L by
      rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 15)]
      decide]
    exact NumberField.Units.pow_torsionOrder_eq_one L ζ.property
  obtain ⟨a,ha,heq⟩ := hw.eq_pow_of_pow_eq_one (ξ := (↑(ζ.val^10) : 𝓞 L))
    (by rw [← Units.val_pow_eq_pow_val,hζ,Units.val_one])
  have hh : ζ.val = W^a * ((ζ.val⁻¹)^3)^3 := by
    rw [show W^a = ζ.val^10 from Units.ext (by rw [Units.val_pow_eq_pow_val,heq]),
      ← pow_mul,inv_pow,show 10 = 3*3+1 by decide,pow_succ',mul_assoc,mul_inv_cancel,mul_one]
  let r : SevenUnit.Index L := fun i ↦ ⟨(e i % 3).toNat, by omega⟩
  let t (i : Fin (NumberField.Units.rank L)) := e i / 3
  let F := NumberField.Units.fundSystem L
  have he (i : Fin (NumberField.Units.rank L)) :
      F i ^ e i = F i ^ (r i).val * (F i ^ t i)^3 := by
    rw [← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_add]
    congr 1
    dsimp [r,t]
    omega
  refine ⟨(⟨a,ha⟩,r),(ζ.val⁻¹)^3 * ∏ i, F i ^ t i,?_⟩
  change u = ζ.val * ∏ i, F i ^ e i at hu
  rw [hu,mul_pow]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_pow]
  conv => lhs; lhs; rw [hh]
  unfold reprUnit SevenUnit.reprUnit
  dsimp only [F]
  rw [mul_mul_mul_comm]

private theorem uaux {R : Type*} [CommRing R] [IsDomain R] {x w : R}
    (hx : IsPrimitiveRoot x 5) (hw : w^2+w+1 = 0) : IsUnit (1-x*w) := by
  have hg := hx.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ] at hg
  have he : (1-x*w) * ((1-x*w^2)*(1+x^3)) = 1 := by
    linear_combination (x^2*(w-1)-x)*(1+x^3)*hw + hg + hx.pow_eq_one
  exact IsUnit.of_mul_eq_one _ he

private theorem vaux {R : Type*} [CommRing R] [IsDomain R] {x : R}
    (hx : IsPrimitiveRoot x 5) : IsUnit (x+x^4) := by
  have hg := hx.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ] at hg
  have he : (x+x^4) * (1+x+x^4) = 1 := by
    linear_combination hg + (2+x^3)*hx.pow_eq_one
  exact IsUnit.of_mul_eq_one _ he

omit [NumberField L] [IsCyclotomicExtension {15} ℚ L] in
private theorem kill_cube (g : 𝓞 L →+* ZMod 31) {u v w : (𝓞 L)ˣ} (h : u = v*w^3) :
    (g (u : 𝓞 L))^10 = (g (v : 𝓞 L))^10 := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hw : g (w : 𝓞 L) ≠ 0 := (w.isUnit.map g).ne_zero
  rw [h,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,mul_pow,
    ← pow_mul,show 3*10 = 31-1 by rfl,ZMod.pow_card_sub_one_eq_one hw,mul_one]

set_option maxHeartbeats 800000 in
theorem cover {y : L} (hy : IsPrimitiveRoot y 15) (u : (𝓞 L)ˣ) :
    ∃ (r : Exp) (v : (𝓞 L)ˣ), (u : 𝓞 L) =
      value r (hy.toInteger^3) (hy.toInteger^5) * (v : 𝓞 L)^3 := by
  let x := hy.toInteger^3
  let w := hy.toInteger^5
  have hx : IsPrimitiveRoot x 5 := hy.toInteger_isPrimitiveRoot.pow (by decide) (by decide)
  have hw : IsPrimitiveRoot w 3 := hy.toInteger_isPrimitiveRoot.pow (by decide) (by decide)
  have hw' : w^2+w+1 = 0 := by
    have hg := hw.geom_sum_eq_zero (by decide)
    norm_num [Finset.sum_range_succ] at hg
    linear_combination hg
  obtain ⟨W,hW⟩ := hw.isUnit (by decide)
  have hwW : IsPrimitiveRoot (W : 𝓞 L) 3 := hW.symm ▸ hw
  have hval (r : Exp) : IsUnit (value r x w) :=
    ((((hw.isUnit (by decide)).pow _).mul ((uaux hx hw').pow _)).mul
      ((uaux (hx.pow_of_coprime 2 (by decide)) hw').pow _)).mul ((vaux hx).pow _)
  let U (r : Exp) := (hval r).unit
  choose ι g hg using fun r : Exp ↦ representative W hwW (U r)
  have evaluate (r : Exp) (f : 𝓞 L →+* ZMod 31) :
      res r (f hy.toInteger) = (f (reprUnit W (ι r) : 𝓞 L))^10 := by
    rw [← kill_cube f (hg r),show (U r : 𝓞 L) = value r x w from rfl]
    simp only [x,w,res,value,expr,map_mul,map_pow,map_one,map_sub,map_add]
  have hinj : Function.Injective ι := by
    intro r s he
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    have h (t : ZMod 31) (ht : IsPrimitiveRoot t 15) : res r t = res s t := by
      obtain ⟨f,hf⟩ := exists_split_evaluation hy (by decide : 15 ∣ 31 - 1) ht
      rw [← hf,evaluate,evaluate,he]
    exact distinct r s (h _ points.1) (h _ points.2.1) (h _ points.2.2.1) (h _ points.2.2.2)
  have hbij : Function.Bijective ι := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,?_⟩
    simp only [Exp,Index,SevenUnit.Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      rank_three L]
    rfl
  obtain ⟨i,v,hv⟩ := representative W hwW u
  obtain ⟨r,hr⟩ := hbij.surjective i
  refine ⟨r,v / g r,?_⟩
  have he : u = U r * (v/g r)^3 := by
    rw [hv,hg,hr,div_pow,mul_assoc,mul_comm ((g r)^3),div_mul_cancel]
  rw [he,Units.val_mul,Units.val_pow_eq_pow_val]
  rfl

end CyclotomicForms.Section6.FifteenUnits
