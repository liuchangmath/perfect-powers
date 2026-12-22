import CyclotomicForms.Section6.SevenUnit
import CyclotomicForms.Section6.TwentyOneData

/-! The 729 classes of units modulo cubes in the twenty-first cyclotomic field.
Six reductions at 43 distinguish all representatives, including torsion. -/

namespace CyclotomicForms.Section6.TwentyOneUnits
open NumberField TwentyOneData

def value {R : Type*} [CommRing R] (r : Exp) (x w : R) : R :=
  expr x w r.1.val r.2.1.val r.2.2.1.val r.2.2.2.1.val *
    (x+x^6)^r.2.2.2.2.1.val * (1+x+x^6)^r.2.2.2.2.2.val

private def res (r : Exp) (y : ZMod 43) := (value r (y^3) (y^7))^14

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private theorem decode_res : ∀ r : Exp, decode (res r point0) (res r point1) (res r point2)
    (res r point3) (res r point4) (res r point5) = r := by decide +kernel

private theorem points : IsPrimitiveRoot point0 21 ∧ IsPrimitiveRoot point1 21 ∧
    IsPrimitiveRoot point2 21 ∧ IsPrimitiveRoot point3 21 ∧ IsPrimitiveRoot point4 21 ∧
    IsPrimitiveRoot point5 21 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply (IsPrimitiveRoot.iff (by decide)).mpr <;>
    refine ⟨by decide,?_⟩ <;> intro i hi hl <;> interval_cases i <;> decide

variable {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {21} ℚ L]

private theorem rank_five (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {21} ℚ L] : NumberField.Units.rank L = 5 := by
  rw [NumberField.Units.rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero L (by decide : 2 < 21),
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 21 L]
  decide +kernel

abbrev Index (L : Type*) [Field L] [NumberField L] := Fin 3 × SevenUnit.Index L

noncomputable def reprUnit (W : (𝓞 L)ˣ) (r : Index L) :=
  W ^ r.1.val * SevenUnit.reprUnit L r.2

theorem representative (W : (𝓞 L)ˣ) (hw : IsPrimitiveRoot (W : 𝓞 L) 3) (u : (𝓞 L)ˣ) :
    ∃ (r : Index L) (v : (𝓞 L)ˣ), u = reprUnit W r * v^3 := by
  obtain ⟨⟨ζ,e⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod L u
  have hζ : (ζ.val^28)^3 = 1 := by
    rw [← pow_mul,show 28*3 = NumberField.Units.torsionOrder L * 2 by
      rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 21)]
      decide,pow_mul,NumberField.Units.pow_torsionOrder_eq_one L ζ.property,one_pow]
  obtain ⟨a,ha,heq⟩ := hw.eq_pow_of_pow_eq_one (ξ := (↑(ζ.val^28) : 𝓞 L))
    (by rw [← Units.val_pow_eq_pow_val,hζ,Units.val_one])
  have hh : ζ.val = W^a * ((ζ.val⁻¹)^9)^3 := by
    rw [show W^a = ζ.val^28 from Units.ext (by rw [Units.val_pow_eq_pow_val,heq]),
      ← pow_mul,inv_pow,show 28 = 9*3+1 by decide,pow_succ',mul_assoc,mul_inv_cancel,mul_one]
  let r : SevenUnit.Index L := fun i ↦ ⟨(e i % 3).toNat, by omega⟩
  let t (i : Fin (NumberField.Units.rank L)) := e i / 3
  let F := NumberField.Units.fundSystem L
  have he (i : Fin (NumberField.Units.rank L)) :
      F i ^ e i = F i ^ (r i).val * (F i ^ t i)^3 := by
    rw [← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_add]
    congr 1
    dsimp [r,t]
    omega
  refine ⟨(⟨a,ha⟩,r),(ζ.val⁻¹)^9 * ∏ i, F i ^ t i,?_⟩
  change u = ζ.val * ∏ i, F i ^ e i at hu
  rw [hu,mul_pow]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_pow]
  conv => lhs; lhs; rw [hh]
  unfold reprUnit SevenUnit.reprUnit
  dsimp only [F]
  rw [mul_mul_mul_comm]

theorem uaux {R : Type*} [CommRing R] [IsDomain R] {x w : R}
    (hx : IsPrimitiveRoot x 7) (hw : w^2+w+1 = 0) : IsUnit (1-x*w) := by
  obtain ⟨_,V,_,hV⟩ := SevenUnit.explicit_units hx
  have h : (1-x*w)*(1-x*w^2) = 1+x+x^2 := by
    linear_combination (x^2*(w-1)-x)*hw
  rw [← hV] at h
  exact (IsUnit.mul_iff.mp (h.symm ▸ V.isUnit : IsUnit ((1-x*w)*(1-x*w^2)))).1

theorem vaux {R : Type*} [CommRing R] [IsDomain R] {x : R}
    (hx : IsPrimitiveRoot x 7) : IsUnit (x+x^6) ∧ IsUnit (1+x+x^6) := by
  obtain ⟨_,V,_,hV⟩ := SevenUnit.explicit_units hx
  obtain ⟨U,_,hU,_⟩ := SevenUnit.explicit_units (hx.pow_of_coprime 2 (by decide))
  have hh := (hx.isUnit (by decide)).pow 6
  have h1 : x+x^6 = x^6*(U:R) := by
    rw [hU]
    linear_combination -x*hx.pow_eq_one
  have h2 : 1+x+x^6 = x^6*(V:R) := by
    rw [hV]
    linear_combination -(1+x)*hx.pow_eq_one
  rw [h1,h2]
  exact ⟨hh.mul U.isUnit,hh.mul V.isUnit⟩

omit [NumberField L] [IsCyclotomicExtension {21} ℚ L] in
private theorem kill_cube (g : 𝓞 L →+* ZMod 43) {u v w : (𝓞 L)ˣ} (h : u = v*w^3) :
    (g (u : 𝓞 L))^14 = (g (v : 𝓞 L))^14 := by
  have : Fact (Nat.Prime 43) := ⟨by decide⟩
  have hw : g (w : 𝓞 L) ≠ 0 := (w.isUnit.map g).ne_zero
  rw [h,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,mul_pow,
    ← pow_mul,show 3*14 = 43-1 by rfl,ZMod.pow_card_sub_one_eq_one hw,mul_one]

set_option maxHeartbeats 800000 in
theorem cover {y : L} (hy : IsPrimitiveRoot y 21) (u : (𝓞 L)ˣ) :
    ∃ (r : Exp) (v : (𝓞 L)ˣ), (u : 𝓞 L) =
      value r (hy.toInteger^3) (hy.toInteger^7) * (v : 𝓞 L)^3 := by
  let x := hy.toInteger^3
  let w := hy.toInteger^7
  have hx : IsPrimitiveRoot x 7 := hy.toInteger_isPrimitiveRoot.pow (by decide) (by decide)
  have hw : IsPrimitiveRoot w 3 := hy.toInteger_isPrimitiveRoot.pow (by decide) (by decide)
  have hw' : w^2+w+1 = 0 := by
    have hg := hw.geom_sum_eq_zero (by decide)
    norm_num [Finset.sum_range_succ] at hg
    linear_combination hg
  obtain ⟨W,hW⟩ := hw.isUnit (by decide)
  have hwW : IsPrimitiveRoot (W : 𝓞 L) 3 := hW.symm ▸ hw
  have hval (r : Exp) : IsUnit (value r x w) :=
    ((((((hw.isUnit (by decide)).pow _).mul ((uaux hx hw').pow _)).mul
      ((uaux (hx.pow_of_coprime 2 (by decide)) hw').pow _)).mul
      ((uaux (hx.pow_of_coprime 3 (by decide)) hw').pow _)).mul
      ((vaux hx).1.pow _)).mul ((vaux hx).2.pow _)
  let U (r : Exp) := (hval r).unit
  choose ι g hg using fun r : Exp ↦ representative W hwW (U r)
  have evaluate (r : Exp) (f : 𝓞 L →+* ZMod 43) :
      res r (f hy.toInteger) = (f (reprUnit W (ι r) : 𝓞 L))^14 := by
    rw [← kill_cube f (hg r),show (U r : 𝓞 L) = value r x w from rfl]
    simp only [x,w,res,value,expr,map_mul,map_pow,map_one,map_sub,map_add]
  have hinj : Function.Injective ι := by
    intro r s he
    have : Fact (Nat.Prime 43) := ⟨by decide⟩
    have h (t : ZMod 43) (ht : IsPrimitiveRoot t 21) : res r t = res s t := by
      obtain ⟨f,hf⟩ := exists_split_evaluation hy (by decide : 21 ∣ 43 - 1) ht
      rw [← hf,evaluate,evaluate,he]
    calc
      r = _ := (decode_res r).symm
      _ = s := by rw [h _ points.1,h _ points.2.1,h _ points.2.2.1,h _ points.2.2.2.1,
        h _ points.2.2.2.2.1,h _ points.2.2.2.2.2,decode_res]
  have hbij : Function.Bijective ι := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,?_⟩
    simp only [Exp,Index,SevenUnit.Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      rank_five L]
    rfl
  obtain ⟨i,v,hv⟩ := representative W hwW u
  obtain ⟨r,hr⟩ := hbij.surjective i
  refine ⟨r,v / g r,?_⟩
  have he : u = U r * (v/g r)^3 := by
    rw [hv,hg,hr,div_pow,mul_assoc,mul_comm ((g r)^3),div_mul_cancel]
  rw [he,Units.val_mul,Units.val_pow_eq_pow_val]
  rfl

end CyclotomicForms.Section6.TwentyOneUnits
