import CyclotomicForms.Section11.DescentRoots

/-!
# Short vectors of the fifth cyclotomic lattice

The sum of the four squared absolute values is the sum of the ten squared differences
of the coefficients of the five roots, with a zero coefficient at the last root.
-/

namespace CyclotomicForms.Section11

open scoped ComplexConjugate

variable {ζ : ℂ}

def fifthEnergy (a b c d : ℤ) : ℤ :=
  a^2 + b^2 + c^2 + d^2 + (a-b)^2 + (a-c)^2 + (a-d)^2 + (b-c)^2 + (b-d)^2 + (c-d)^2

private lemma eval_sq (hζ : IsPrimitiveRoot ζ 5) (a : Fin 4 → ℤ) :
    ((‖evalBeta a ζ‖ ^ 2 : ℝ) : ℂ) =
    ∑ i, ∑ j, ((a i : ℂ) * a j) * ζ ^ (i.val + 4 * j.val) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', evalBeta_conj, fifth_conj_one hζ]
  unfold evalBeta
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add, pow_mul]
  ring

theorem trace_energy (hζ : IsPrimitiveRoot ζ 5) (a : Fin 4 → ℤ) :
    (∑ i : Fin 4, ‖evalBeta a (ζ ^ (i.val + 1))‖ ^ 2) =
    (fifthEnergy (a 0) (a 1) (a 2) (a 3) : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  calc
    _ = ∑ i, ∑ j, ((a i : ℂ) * a j) *
        (if 5 ∣ i.val + 4 * j.val then 4 else -1) := by
      have hh (k : Fin 4) := eval_sq
        (hζ.pow_of_coprime (k.val+1) (by fin_cases k <;> decide)) a
      simp_rw [hh]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, root_trace hζ]
    _ = _ := by
      norm_num [Fin.sum_univ_four, fifthEnergy]
      ring

theorem pair_energy (hζ : IsPrimitiveRoot ζ 5) (a : Fin 4 → ℤ) :
    2 * (‖evalBeta a ζ‖ ^ 2 + ‖evalBeta a (ζ ^ 2)‖ ^ 2) =
    (fifthEnergy (a 0) (a 1) (a 2) (a 3) : ℝ) := by
  rw [← trace_energy hζ, Fin.sum_univ_four]
  norm_num
  rw [← fifth_conj_one hζ, ← fifth_conj_two hζ, ← evalBeta_conj, ← evalBeta_conj,
    Complex.norm_conj, Complex.norm_conj]
  ring

private lemma coord_small {a b c d : ℤ} (h : fifthEnergy a b c d < 6) :
    a ∈ Set.Icc (-1 : ℤ) 1 := by
  unfold fifthEnergy at h
  have h' : 5 * a^2 < 12 := by
    linarith only [h, sq_nonneg (a-2*b), sq_nonneg (a-2*c), sq_nonneg (a-2*d),
      sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]
  constructor <;> nlinarith

private lemma short_vectors {a b c d : ℤ} (h : fifthEnergy a b c d < 6) :
    (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ d = 0) ∨
    (a = 0 ∧ c = 0 ∧ d = 0) ∨ (b = 0 ∧ c = 0 ∧ d = 0) ∨
    (a = b ∧ b = c ∧ c = d) := by
  have ⟨ha,ha'⟩ := coord_small h
  have ⟨hb,hb'⟩ := coord_small (a := b) (b := a) (c := c) (d := d)
    (by unfold fifthEnergy at *; linarith only [h])
  have ⟨hc,hc'⟩ := coord_small (a := c) (b := b) (c := a) (d := d)
    (by unfold fifthEnergy at *; linarith only [h])
  have ⟨hd,hd'⟩ := coord_small (a := d) (b := b) (c := c) (d := a)
    (by unfold fifthEnergy at *; linarith only [h])
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    norm_num [fifthEnergy] at h <;> norm_num

/-- A nonzero algebraic integer of squared length less than six is a signed fifth root. -/
theorem short_fifth_root {R : Type*} [CommRing R] [IsDomain R]
    {w : R} (hw : IsPrimitiveRoot w 5) {a : Fin 4 → ℤ}
    {x : R} (hx : x = ∑ j, (a j : R) * w ^ j.val) (hn : x ≠ 0)
    (h : fifthEnergy (a 0) (a 1) (a 2) (a 3) < 6) :
    ∃ i : ℕ, x = w ^ i ∨ x = -(w ^ i) := by
  have hs (j : Fin 4) : a j ∈ Set.Icc (-1 : ℤ) 1 := by
    fin_cases j
    · exact coord_small h
    · exact coord_small (b := a 0) (c := a 2) (d := a 3)
        (by norm_num [fifthEnergy] at h ⊢; linarith only [h])
    · exact coord_small (b := a 1) (c := a 0) (d := a 3)
        (by norm_num [fifthEnergy] at h ⊢; linarith only [h])
    · exact coord_small (b := a 1) (c := a 2) (d := a 0)
        (by norm_num [fifthEnergy] at h ⊢; linarith only [h])
  have hc : ∃ (m : ℤ) (i : ℕ), m ∈ Set.Icc (-1 : ℤ) 1 ∧ x = (m : R) * w^i := by
    rw [Fin.sum_univ_four] at hx
    norm_num at hx
    rcases short_vectors h with ⟨ha,hb,hc⟩ | ⟨ha,hb,hd⟩ | ⟨ha,hc,hd⟩ |
      ⟨hb,hc,hd⟩ | ⟨hab,hbc,hcd⟩
    · exact ⟨_,3,hs 3,by simpa [ha,hb,hc] using hx⟩
    · exact ⟨_,2,hs 2,by simpa [ha,hb,hd] using hx⟩
    · exact ⟨_,1,hs 1,by simpa [ha,hc,hd] using hx⟩
    · exact ⟨_,0,hs 0,by simpa [hb,hc,hd] using hx⟩
    · have hg := hw.geom_sum_eq_zero (by decide)
      norm_num [Finset.sum_range_succ] at hg
      refine ⟨-a 3,4,?_,?_⟩
      · obtain ⟨hl,hu⟩ := hs 3
        constructor <;> omega
      rw [hx,hab,hbc,hcd,Int.cast_neg]
      linear_combination (a 3 : R) * hg
  obtain ⟨m,i,⟨hl,hu⟩,he⟩ := hc
  refine ⟨i, ?_⟩
  interval_cases m
  · right
    simpa using he
  · exact (hn (by simpa using he)).elim
  · left
    simpa using he

end CyclotomicForms.Section11
