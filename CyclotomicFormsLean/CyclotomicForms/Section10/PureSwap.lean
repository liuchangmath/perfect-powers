import CyclotomicForms.Section10.PureEven

/-! A swap reduces the second pure row to the first. In the first row
the fifth-power condition forces the second coordinate to vanish modulo 3. -/
namespace CyclotomicForms.Section10
open Section11 Section11.Residue FifthResidue
variable {x y a b : ℤ} {v : Fin 4 → ℤ}

theorem PureNorm.swapped (h : PureNorm x y a b) : PureNorm y x a b := by
  rwa [PureNorm, show A y x = A x y by unfold A; ring, show B y x = B x y by unfold B; ring]

private def reverseCoeffs (u : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![u 0 - u 1, -u 1, u 3 - u 1, u 2 - u 1]

private theorem inverse_eval {t w : ℂ} (ht : IsPrimitiveRoot t 5) (he : t*w = 1) :
    evalBeta (reverseCoeffs v) t = evalBeta v w := by
  have hw : w = t^4 := by
    apply mul_left_cancel₀ (ht.ne_zero (by decide))
    rw [he,← pow_succ',ht.pow_eq_one]
  have h2 : w^2 = t^3 := by rw [pow_two, hw, ← pow_add, show 4+4 = 5+3 by decide,
    pow_add,ht.pow_eq_one,one_mul]
  have h3 : w^3 = t^2 := by rw [pow_succ,h2,hw, ← pow_add, show 3+4 = 5+2 by decide,
    pow_add,ht.pow_eq_one,one_mul]
  rw [← ofCoeffs_at,← ofCoeffs_at]
  change ((v 0 - v 1 : ℤ):ℂ) + ((-v 1 : ℤ):ℂ)*t + ((v 3 - v 1 : ℤ):ℂ)*t^2 +
    ((v 2 - v 1 : ℤ):ℂ)*t^3 = (v 0:ℂ) + (v 1:ℂ)*w + (v 2:ℂ)*w^2 + (v 3:ℂ)*w^3
  rw [h3,h2,hw]
  push_cast
  linear_combination -(v 1:ℂ) * fifth_relation ht

theorem FifthFactor.pure_swap (hf : FifthFactor x y 1 0 0 v) :
    ∃ u, FifthFactor y x 0 0 0 u := by
  obtain ⟨ζ,hζ,he⟩ := hf
  refine ⟨reverseCoeffs v,ζ⁻¹,hζ.inv,?_⟩
  intro i
  have ht : IsPrimitiveRoot ((ζ⁻¹) ^ (i.val+1)) 5 :=
    hζ.inv.pow_of_coprime _ (by fin_cases i <;> decide)
  have hi : (ζ⁻¹)^(i.val+1) * ζ^(i.val+1) = 1 := by
    rw [← mul_pow,inv_mul_cancel₀ (hζ.ne_zero (by decide)),one_pow]
  have h := he i
  dsimp only [pow_zero,pow_one,one_mul,mul_one] at h ⊢
  rw [inverse_eval ht hi]
  linear_combination (ζ⁻¹)^(i.val+1)*h + (evalBeta v (ζ^(i.val+1)) ^ 5 - (y:ℂ))*hi

namespace PureThree
private def rel (x y : V) : Prop :=
  x.a ≡ y.a [ZMOD 3] ∧ x.b ≡ y.b [ZMOD 3] ∧ x.c ≡ y.c [ZMOD 3] ∧ x.d ≡ y.d [ZMOD 3]

private theorem prod {u u' w w' : V} (h : rel u u') (k : rel w w') :
    rel (u.prod w) (u'.prod w') := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨k₁,k₂,k₃,k₄⟩ := k
  simp only [rel,V.prod]
  repeat' first | assumption | constructor | apply Int.ModEq.sub | apply Int.ModEq.add |
    apply Int.ModEq.mul

private def rem (n : ℤ) : Fin 3 := ⟨(n%3).toNat,by omega⟩

private theorem reduction (n : ℤ) : n ≡ ((rem n).val : ℤ) [ZMOD 3] := by
  unfold rem Int.ModEq
  dsimp only
  omega


private theorem test : ∀ a b c d : Fin 3,
    let r := (prefactor 0 0 0).prod (fifth (V.mk a b c d))
    3 ∣ r.c → 3 ∣ r.d → 3 ∣ r.b := by decide +kernel

theorem dvd_y (hf : FifthFactor x y 0 0 0 v) : 3 ∣ y := by
  let w := V.mk (rem (v 0)) (rem (v 1)) (rem (v 2)) (rem (v 3))
  have h : rel (ofCoeffs v) w := ⟨reduction _, reduction _, reduction _, reduction _⟩
  have h2 := prod h h
  have h5 : rel (fifth (ofCoeffs v)) (fifth w) := prod (prod h2 h2) h
  have hp : rel (prefactor 0 0 0) (prefactor 0 0 0) := ⟨.refl _,.refl _,.refl _,.refl _⟩
  have hr := prod hp h5
  rw [← hf.pure_coordinates] at hr
  obtain ⟨_,hb,hc,hd⟩ := hr
  have hw := test (rem (v 0)) (rem (v 1)) (rem (v 2)) (rem (v 3))
    (Int.modEq_zero_iff_dvd.mp hc.symm) (Int.modEq_zero_iff_dvd.mp hd.symm)
  exact Int.modEq_zero_iff_dvd.mp (hb.trans (Int.modEq_zero_iff_dvd.mpr hw))

end PureThree
end CyclotomicForms.Section10
