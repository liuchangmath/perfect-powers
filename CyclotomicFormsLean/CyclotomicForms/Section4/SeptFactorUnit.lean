import CyclotomicForms.Section6.SevenUnit

/-!
# Square classes of units in the seventh cyclotomic field

The rank is two, and the torsion has order fourteen. Thus eight representatives
suffice. Three evaluations at primes over 43 distinguish the eight products of
the sign and two conjugates of the real unit ζ + ζ⁻¹.
-/

namespace CyclotomicForms.Sept
open NumberField Section6

namespace UnitSquare
variable {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {7} ℚ L] {ξ : L}

abbrev Index (L : Type*) [Field L] [NumberField L] :=
  Fin 2 × (Fin (NumberField.Units.rank L) → Fin 2)

noncomputable def reprUnit (L : Type*) [Field L] [NumberField L] (r : Index L) : (𝓞 L)ˣ :=
  (-1)^r.1.val * ∏ i, (NumberField.Units.fundSystem L i) ^ (r.2 i).val

theorem representative (u : (𝓞 L)ˣ) :
    ∃ (r : Index L) (v : (𝓞 L)ˣ), u = reprUnit L r * v^2 := by
  obtain ⟨⟨ζ,e⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod L u
  have hζ : (ζ.val)^14 = 1 := by
    have h := NumberField.Units.pow_torsionOrder_eq_one L ζ.property
    rwa [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 7),
      ite_eq_right (by decide : ¬ Even 7)] at h
  have hz : ∃ i : Fin 2, (-1 : (𝓞 L)ˣ)^i.val = ζ.val ^ 7 := by
    have h : ((ζ.val : 𝓞 L)^7)^2 = 1 := by
      rw [← pow_mul,show 7*2 = 14 by decide,← Units.val_pow_eq_pow_val,hζ,Units.val_one]
    rcases sq_eq_one_iff.mp h with h | h
    · exact ⟨0,Units.ext (by simpa using h.symm)⟩
    · exact ⟨1,Units.ext (by simpa using h.symm)⟩
  obtain ⟨a,ha⟩ := hz
  let r (i : Fin (NumberField.Units.rank L)) : Fin 2 := ⟨(e i % 2).toNat, by omega⟩
  let d (i : Fin (NumberField.Units.rank L)) := e i / 2
  let F := NumberField.Units.fundSystem L
  have he (i : Fin (NumberField.Units.rank L)) :
      F i ^ e i = F i ^ (r i).val * (F i ^ d i)^2 := by
    rw [← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_add]
    congr 1
    dsimp [r,d]
    omega
  have hh : ζ.val^7 * (ζ.val^4)^2 = ζ.val := by
    rw [← pow_mul,← pow_add,show 7+4*2 = 14+1 by rfl,pow_succ,hζ,one_mul]
  refine ⟨(a,r),ζ.val^4 * ∏ i, F i ^ d i,?_⟩
  change u = ζ.val * ∏ i, F i ^ e i at hu
  rw [hu,mul_pow]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_pow]
  simp only [reprUnit,ha,F]
  rw [mul_mul_mul_comm (ζ.val^7),hh]

private theorem root_21 : IsPrimitiveRoot (21 : ZMod 43) 7 := by
  refine (IsPrimitiveRoot.iff (by decide)).mpr ⟨by decide,?_⟩
  intro i hi hl
  interval_cases i <;> decide

abbrev Exponents := Fin 2 × Fin 2 × Fin 2

private def residue (r : Exponents) (w : ZMod 43) :=
  let t := w+w^6
  ((-1)^r.1.val * t^r.2.1.val * (t^2-2)^r.2.2.val)^21

private theorem distinguish : ∀ r s : Exponents, residue r 21 = residue s 21 →
    residue r (21^2) = residue s (21^2) →
    residue r (21^4) = residue s (21^4) → r = s := by
  decide +kernel

omit [NumberField L] [IsCyclotomicExtension {7} ℚ L] in
private theorem kill_square (f : 𝓞 L →+* ZMod 43) {u v w : (𝓞 L)ˣ} (h : u = v*w^2) :
    (f (u : 𝓞 L))^21 = (f (v : 𝓞 L))^21 := by
  have : Fact (Nat.Prime 43) := ⟨by decide⟩
  have hw : f (w : 𝓞 L) ≠ 0 := (w.isUnit.map f).ne_zero
  rw [h,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,mul_pow,
    ← pow_mul,show 2*21 = 43-1 by rfl,ZMod.pow_card_sub_one_eq_one hw,mul_one]

private theorem cover (hξ : IsPrimitiveRoot ξ 7) (U V : (𝓞 L)ˣ)
    (hU : (U : 𝓞 L) = hξ.toInteger+hξ.toInteger^6)
    (hV : (V : 𝓞 L) = (hξ.toInteger+hξ.toInteger^6)^2-2) (u : (𝓞 L)ˣ) :
    ∃ (r : Exponents) (v : (𝓞 L)ˣ), u = ((-1)^r.1.val * U^r.2.1.val * V^r.2.2.val) * v^2 := by
  let W (r : Exponents) := (-1)^r.1.val * U^r.2.1.val * V^r.2.2.val
  choose ι g hg using fun r : Exponents => representative (W r)
  have evaluate (r : Exponents) (f : 𝓞 L →+* ZMod 43) :
      residue r (f hξ.toInteger) = (f (reprUnit L (ι r) : 𝓞 L))^21 := by
    rw [← kill_square f (hg r)]
    simp [W,hU,hV,residue,map_ofNat]
  have hinj : Function.Injective ι := by
    intro r s he
    have : Fact (Nat.Prime 43) := ⟨by decide⟩
    have h (t : ZMod 43) (ht : IsPrimitiveRoot t 7) : residue r t = residue s t := by
      obtain ⟨f,hf⟩ := exists_split_evaluation hξ (by decide : 7 ∣ 43 - 1) ht
      rw [← hf,evaluate,evaluate,he]
    exact distinguish r s (h _ root_21) (h _ (root_21.pow_of_coprime 2 (by decide)))
      (h _ (root_21.pow_of_coprime 4 (by decide)))
  have hbij : Function.Bijective ι := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,?_⟩
    simp only [Exponents,Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      SevenUnit.rank_two L]
    rfl
  obtain ⟨i,v,hv⟩ := representative u
  obtain ⟨r,hr⟩ := hbij.surjective i
  refine ⟨r,v / g r,?_⟩
  change u = W r * (v/g r)^2
  rw [hv,hg,hr,div_pow]
  rw [mul_assoc,mul_comm ((g r)^2),div_mul_cancel]

theorem real_unit {R : Type*} [CommRing R] [IsDomain R] {w : R}
    (hw : IsPrimitiveRoot w 7) : IsUnit (w+w^6) := by
  obtain ⟨U,_,hU,_⟩ := SevenUnit.explicit_units (hw.pow_of_coprime 2 (by decide))
  have h : w+w^6 = w^6 * (U:R) := by
    rw [hU,mul_add,mul_one,← pow_add,show 6+2 = 7+1 by rfl,pow_succ w 7,hw.pow_eq_one,one_mul,add_comm]
  rw [h]
  exact ((hw.isUnit (by decide)).pow _).mul U.isUnit

theorem square_units (hξ : IsPrimitiveRoot ξ 7) (u : (𝓞 L)ˣ) :
    ∃ (i j k : ℕ) (v : 𝓞 L), i < 2 ∧ j < 2 ∧ k < 2 ∧
      (u : 𝓞 L) = (-1)^i * (hξ.toInteger+hξ.toInteger^6)^j *
        ((hξ.toInteger+hξ.toInteger^6)^2-2)^k * v^2 := by
  have hw := hξ.toInteger_isPrimitiveRoot
  obtain ⟨U,hU⟩ := real_unit hw
  obtain ⟨V,hV⟩ := real_unit (hw.pow_of_coprime 2 (by decide))
  have hV' : (V:𝓞 L) = (hξ.toInteger+hξ.toInteger^6)^2-2 := by
    rw [hV]
    linear_combination -2 * hw.pow_eq_one
  obtain ⟨r,v,hv⟩ := cover hξ U V hU hV' u
  refine ⟨r.1.val,r.2.1.val,r.2.2.val,v,r.1.isLt,r.2.1.isLt,r.2.2.isLt,?_⟩
  simp [hv,hU,hV']

end UnitSquare
end CyclotomicForms.Sept
