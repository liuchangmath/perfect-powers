import CyclotomicForms.Section10.PureDefs
import CyclotomicForms.Section5.Constants

/-!
# §10. Finite places for the signed fifth-power cover

At a positive order of v² − u² the two signs of v/u make one short
and one long contact. Positive orders of u² or v² are large enough to
absorb the unit derivative loss. The remaining costs are at 2 and 5.
-/

namespace CyclotomicForms.Section10
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Section2 Section3 Section9 Real Finset
open scoped Classical
noncomputable section

namespace PureFlags
variable {ℓ : Nat.Primes} {u v r : PadicAlgCl ℓ.val} {a b c d e D g : ℝ}

private def flag (a : ℝ) (s : Bool) : ℝ :=
  Shape.score (5/2) (Shape.square.weightLog s) a (4*a/5)

private theorem flag_total (ha : 5 ≤ a) :
    2 * (0.5679*a) ≤ flag a true + flag a false := by
  have hs : (1.54919 : ℝ) ≤ √(5 / 2 * (1 - 1 / (5 : ℝ) ^ 2)) :=
    (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hh := mul_le_mul Section5.rhoSquare_lower hs (by norm_num)
    (by linarith only [Section5.rhoSquare_lower])
  unfold Section5.rhoSquare at hh
  have hl : exp (-(log 2 / 2) / 2) = (2 : ℝ)^(-(1/4:ℝ)) := by
    rw [rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  have he : √(5/2) * √(4*a/5 * (2*a-4*a/5)) = √(5/2 * (1 - 1 / (5:ℝ)^2)) * a := by
    rw [← sqrt_mul (by norm_num),
      show 5/2 * (4*a/5 * (2*a-4*a/5)) = 5/2 * (1 - 1 / (5:ℝ)^2) * a^2 by ring,
      sqrt_mul (by norm_num),sqrt_sq (by linarith only [ha])]
  unfold flag Shape.score
  rw [show Shape.square.weightLog true = 0 from rfl,
    show Shape.square.weightLog false = log 2 / 2 from rfl, hl,
    neg_zero, zero_div, exp_zero, one_mul, he,
    mul_assoc ((2:ℝ)^(-(1/4:ℝ))) (√(5/2)),he]
  rw [show (5:ℝ)/2-1 = 3/2 by norm_num]
  linarith only [mul_le_mul_of_nonneg_right hh (by linarith only [ha] : 0 ≤ a),ha]

private theorem contact (s : Bool) (h2 : ℓ.val ≠ 2) (ha : 5 ≤ a)
    (h : JExact (r - Shape.ε s) a (a-1)) : Shape.square.Local ℓ (5/2) r (flag a s) := by
  have hd : Shape.square.depth ℓ.val s a = a := by
    cases s <;> simp [Shape.depth,Shape.vf,Shape.vd,Shape.wild,Shape.n,h2]
  have hv : Shape.square.vf ℓ.val s = 0 := by
    cases s <;> simp [Shape.vf,Shape.vd,Shape.wild,Shape.n,h2]
  apply Shape.Local.active s a (4*a/5) (m := a)
  · exact h.bound
  · simp [Shape.vd,Shape.wild,Shape.n,h2]; linarith only [ha]
  · rw [hd]
  · rw [hd]; linarith only [ha]
  · linarith only [ha]
  · linarith only [ha]
  · rw [hv,mul_zero,zero_add]
    exact le_rfl

private theorem pad_value (hu : VExact ℓ.val u a) : padVal u = a := by
  have hl : (1 : ℝ) < ℓ.val := by exact_mod_cast ℓ.property.one_lt
  unfold padVal
  rw [show ‖u‖ = (ℓ.val : ℝ)^(-a) from hu, log_rpow (by linarith only [hl])]
  field_simp [(log_pos hl).ne']

def Pair (u v : PadicAlgCl ℓ.val) (g : ℝ) : Prop :=
  ∃ f : Bool → ℝ, (∀ s : Bool, let x := if s then v else -v
    Shape.square.Local ℓ (5/2) (x/u) (f s) ∧ Shape.square.padMin x u = 0) ∧
    2*g ≤ ∑ s, f s

private theorem pair_mk (hu : VExact ℓ.val u b) (hv : VExact ℓ.val v c) (hmin : min c b = 0)
    (hd : Shape.square.Local ℓ (5/2) (v/u) d)
    (he : Shape.square.Local ℓ (5/2) (-v/u) e) (hg : 2*g ≤ d+e) :
    Pair u v g := by
  refine ⟨fun s => if s then d else e, ?_, ?_⟩
  · intro s
    cases s
    · refine ⟨he, ?_⟩
      change Shape.square.padMin (-v) u = 0
      rw [Shape.padMin,pad_value hv.neg,pad_value hu,hmin,mul_zero]
    · refine ⟨hd, ?_⟩
      change Shape.square.padMin v u = 0
      rw [Shape.padMin,pad_value hv,pad_value hu,hmin,mul_zero]
  · rw [Fintype.sum_bool]
    exact hg

private theorem inactive (hu : JExact u b (b-D)) (hv : JExact v c (c-D))
    (hmin : min c b = 0) (hD : 0 ≤ D)
    (hg : g ≤ min (-twoOrder ℓ) (-D + |c-b|/2)) : Pair u v g := by
  have hl : g ≤ min (-Shape.square.vd ℓ.val)
      (Shape.square.vd ℓ.val - Shape.square.wild ℓ.val - D + |c-b| / Shape.square.n) := by
    simp only [Shape.vd,Shape.wild,Shape.n,twoOrder,sub_self,zero_sub,Nat.cast_ofNat] at hg ⊢
    exact hg
  exact pair_mk hu.val hv.val hmin (Shape.Local.inactive (hv.div_loss hu) hD hl)
    (Shape.Local.inactive (hv.neg.div_loss hu) hD hl) (by linarith)

private theorem at_units (hu : atOrder (u^2) 0) (hv : atOrder (v^2) 0) :
    Pair u v (0-twoOrder ℓ-cost ℓ) := by
  have unit {x : PadicAlgCl ℓ.val} (h : atOrder (x^2) 0) :
      JExact x 0 (0-(cost ℓ + twoOrder ℓ)) := by
    have he : JExact (x^2) 0 (0-cost ℓ) := by simpa [atOrder] using h
    simpa only [zero_div,← sub_add_eq_sub_sub] using root_jet he
  apply inactive (unit hu) (unit hv) (min_self _)
  · unfold cost twoOrder; split_ifs <;> norm_num
  · unfold cost twoOrder; split_ifs <;> norm_num

private theorem root_tame (h2 : ℓ.val ≠ 2) (h5 : ℓ.val ≠ 5)
    (hu : atOrder (u^2) b) : JExact u (b/2) (b/2-1) := by
  have h : JExact (u^2) b (b-1) := by
    unfold atOrder cost at hu
    by_cases hb : b = 0
    · subst b
      simp [h5] at hu
      exact hu.mono (by norm_num)
    · rwa [ite_eq_right hb] at hu
  simpa only [twoOrder,ite_eq_right h2,sub_zero] using root_jet h

private theorem at_A (h2 : ℓ.val ≠ 2) (ha : 5 ≤ a)
    (hA : JExact (v^2-u^2) a (a-1)) (hu : JExact u 0 (0-1)) (hv : JExact v 0 (0-1)) :
    Pair u v (0.5679*a) := by
  have ht : VExact ℓ.val (2 : PadicAlgCl ℓ.val) 0 := by
    simpa [h2] using VExact.two (p := ℓ.val)
  have peel := hA.peel_sq hu ht (by linarith) (by linarith)
  simp only [sub_zero] at peel
  rcases peel with ⟨h,_⟩ | ⟨h,_⟩
  · refine pair_mk hu.val hv.val (min_self _) (contact true h2 ha ?_)
      (contact false h2 ha ?_) (flag_total ha)
    · rw [show (Shape.ε true : PadicAlgCl ℓ.val) = 1 from rfl, div_sub_one hu.val.ne]
      simpa only [sub_zero] using h.div_loss hu
    · rw [show (-v/u) - Shape.ε false = -((v-u)/u) by
        simp only [Shape.ε,Bool.false_eq_true,↓reduceIte,neg_div,← div_sub_one hu.val.ne]
        ring]
      simpa only [sub_zero] using (h.div_loss hu).neg
  · refine pair_mk hu.val hv.val (min_self _) (contact false h2 ha ?_)
      (contact true h2 ha ?_) (by rw [add_comm]; exact flag_total ha)
    · rw [show (Shape.ε false : PadicAlgCl ℓ.val) = -1 from rfl, sub_neg_eq_add, div_add_one hu.val.ne]
      simpa only [sub_zero] using h.div_loss hu
    · rw [show (-v/u) - Shape.ε true = -((v+u)/u) by
        simp only [Shape.ε,↓reduceIte,neg_div,← div_add_one hu.val.ne]
        ring]
      simpa only [sub_zero] using (h.div_loss hu).neg

private theorem all_cases
    (ha : a = 0 ∨ 5 ≤ a) (hb : b = 0 ∨ 5 ≤ b) (hc : c = 0 ∨ 5 ≤ c)
    (hone : (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0))
    (hwild : ℓ.val = 2 ∨ ℓ.val = 5 → a = 0 ∧ b = 0 ∧ c = 0)
    (hA : atOrder (v^2-u^2) a) (hB : atOrder (u^2) b) (hC : atOrder (v^2) c) :
    Pair u v (0.5679*a - twoOrder ℓ - cost ℓ) := by
  by_cases hall : a = 0 ∧ b = 0 ∧ c = 0
  · obtain ⟨rfl,rfl,rfl⟩ := hall
    rw [mul_zero]
    exact at_units hB hC
  have h2 : ℓ.val ≠ 2 := fun he => hall (hwild (.inl he))
  have h5 : ℓ.val ≠ 5 := fun he => hall (hwild (.inr he))
  have hu := root_tame h2 h5 hB
  have hv := root_tame h2 h5 hC
  simp only [twoOrder,cost,h2,h5,↓reduceIte,sub_zero]
  rcases hone with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hc' := hc.resolve_left (fun h => hall ⟨rfl,rfl,h⟩)
    rw [zero_div] at hu
    apply inactive hu hv (min_eq_right (by linarith only [hc'])) (by norm_num)
    simp [twoOrder,h2,abs_of_pos (by linarith : 0 < c/2)]
    linarith only [hc']
  · have hb' := hb.resolve_left (fun h => hall ⟨rfl,h,rfl⟩)
    rw [zero_div] at hv
    apply inactive hu hv (min_eq_left (by linarith only [hb'])) (by norm_num)
    rw [abs_sub_comm]
    simp [twoOrder,h2,abs_of_pos (by linarith : 0 < b/2)]
    linarith only [hb']
  · have ha' : a ≠ 0 := fun h => hall ⟨h,rfl,rfl⟩
    unfold atOrder at hA
    rw [ite_eq_right ha'] at hA
    rw [zero_div] at hu hv
    exact at_A h2 (ha.resolve_left ha') hA hu hv

variable {w : PadicAlgCl ℓ.val} {X y z : ℤ}

def place (w : PadicAlgCl ℓ.val) (j : Fin 4) (z : ℤ) (i : Fin 4) : ℝ :=
  0.5679 * slot w j 5 z (orb w i) - twoOrder ℓ - cost ℓ

theorem at_place (hs : IsSolution 5 X y z 0 5)
    (hw : IsPrimitiveRoot w 5) {j : Fin 4} (hj : FifthJets w j X y z 5 0) (i : Fin 4)
    (hu : u^2 = -(orb w i * (1+orb w i) *
      ((X:PadicAlgCl ℓ.val)+(y:PadicAlgCl ℓ.val)*orb w i^2)))
    (hv : v^2 = -orb w i * ((X:PadicAlgCl ℓ.val)+(y:PadicAlgCl ℓ.val)*orb w i^3)) :
    Pair u v (place w j z i) := by
  obtain ⟨hA,hB,hC⟩ := fifth_triple (u := u^2) (v := v^2) hw hj i (by simpa using hu)
    (by simpa using hv)
  refine all_cases ?_ ?_ ?_ (separated (orb_prim hw i) w j 5 z) ?_ hA hB hC
  · simpa using slot_big w (orb w i) j 5 z
  · simpa using slot_big w (orb w i ^ 2) j 5 z
  · simpa using slot_big w (orb w i ^ 3) j 5 z
  · intro h
    have h' : ℓ.val = 2 ∨ ℓ.val = 3 ∨ ℓ.val = 5 := by tauto
    simp [slot, small_slot_zero hs h']

theorem place_sum (hw : IsPrimitiveRoot w 5) (j : Fin 4) (z : ℤ) :
    ∑ i : Fin 4, place w j z i = 4 * pureGain z ℓ.val := by
  have h : ∃! i, orb w i = orb w j := ⟨j,rfl,fun _ h => orb_inj hw h⟩
  unfold place
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    slot_sum (r := orb w) h 5 z (f := fun x => x) rfl]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    pureGain,localOrder,cost,twoOrder]
  ring

end PureFlags

open PureFlags

theorem pure_local {X y z : ℤ} {w : Qbar} {u v : Fin 4 → Qbar}
    (hs : IsSolution 5 X y z 0 5) (hw : IsPrimitiveRoot w 5)
    (hu : ∀ i, let t := w^(i.val+1)
      (u i)^2 = -(t * (1+t) * ((X:Qbar)+y*t^2)))
    (hv : ∀ i, let t := w^(i.val+1)
      (v i)^2 = -t * ((X:Qbar)+y*t^3)) :
    AtFinite .square (5/2) (primes (pureGain z)) (fun _ => 0) (signedV v) (plainU u) := by
  intro p σ
  have hw' := hw.map_of_injective σ.injective
  obtain ⟨j,hj⟩ := jets_of_solution hs hw'
  have hp (i : Fin 4) : Pair (σ (u i)) (σ (v i)) (place (σ w) j z i) := by
    apply at_place hs hw' hj i
    · rw [← map_pow,hu]
      simp only [orb,map_neg,map_mul,map_add,map_intCast,map_pow,map_one]
    · rw [← map_pow,hv]
      simp only [orb,map_neg,map_mul,map_add,map_intCast,map_pow]
  unfold Pair at hp
  choose f hf hsum using hp
  have loc (i : Fin 4 × Bool) :
      Shape.square.Local p (5/2) (σ (signedV v i) / σ (plainU u i)) (f i.1 i.2) ∧
      Shape.square.padMin (σ (signedV v i)) (σ (plainU u i)) = 0 := by
    rcases i with ⟨i,s⟩
    simpa only [signedV,plainU,apply_ite σ,map_neg] using hf i s
  refine ⟨fun i => f i.1 i.2,fun i => ⟨(loc i).1,(loc i).2.le⟩,?_⟩
  simp only [fun i => (loc i).2,add_zero,Fintype.sum_prod_type,primes]
  have hh := sum_le_sum (s := univ) fun i _ => hsum i
  rw [← mul_sum,place_sum hw'] at hh
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  push_cast
  linarith only [hh]

end
end CyclotomicForms.Section10
