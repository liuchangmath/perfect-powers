import CyclotomicForms.Squares.Units17
import CyclotomicForms.Squares.FieldDyadic

/-! The two primes above two and first-order square representatives at conductor 17. -/

noncomputable section
namespace CyclotomicForms.Squares.Units
open NumberField SquareField SquareDescent

section General
variable {R : Type*} [CommRing R] {x y q w e : R}

def Witness (q x e : R) : Prop :=
  ∃ l j : R, ¬q ∣ l ∧ q^2 ∣ x-l^2*(1+2*j) ∧ q ∣ j^2-e

theorem Witness.of_data {l j h : R} (hn : ¬IsUnit q) (hi : q ∣ h*l-1)
    (hx : q^2 ∣ x-l^2*(1+2*j)) (hj : q ∣ j^2-e) : Witness q x e := by
  refine ⟨l,j,?_,hx,hj⟩
  intro hd
  have hd' := dvd_sub (hd.mul_left h) hi
  rw [sub_sub_cancel] at hd'
  exact hn (isUnit_of_dvd_one hd')

theorem Witness.times_square (h : Witness q x e) (hu : IsUnit y) : Witness q (x*y^2) e := by
  obtain ⟨l,j,hl,hx,hj⟩ := h
  refine ⟨l*y,j,?_,?_,hj⟩
  · intro hd
    obtain ⟨v,hv⟩ := hu
    rw [← hv] at hd
    have hh := hd.mul_right (↑(v⁻¹) : R)
    apply hl
    simpa [mul_assoc] using hh
  · convert hx.mul_right (y^2) using 1
    ring

private theorem product_sq (h : SquareAt q x) (g : SquareAt q y) : SquareAt q (x*y) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨r,hr⟩ := g
  refine ⟨l*r,?_⟩
  convert dvd_add (hl.mul_right y) (hr.mul_left (l^2)) using 1
  ring

private theorem cancel_sq {z : R} (hz : IsUnit z) (h : SquareAt q (x*z))
    (g : SquareAt q (y*z)) : SquareAt q (x*y) := by
  obtain ⟨l,hl⟩ := product_sq h g
  have hc : IsCoprime q z := by
    obtain ⟨v,hv⟩ := hz
    exact ⟨0,↑(v⁻¹),by rw [← hv]; simp⟩
  apply SquareAt.fraction (n := l) hc
  convert hl using 1
  ring

end General

local notation "R" => 𝓞 (K 17)
local notation "T" => t 17 (by decide)
local instance p17 : Fact (Nat.Prime 17) := ⟨by decide⟩

def sample17 : Fin 8 → R →+* ℝ := evalReal 17 8 (by decide) (by decide)

theorem cop_dyadic : IsCoprime (qMinus T) (qPlus T) := by
  refine ⟨1,1-2*qMinus T,?_⟩
  have hs : qMinus T + qPlus T = 5 := by rw [qMinus]; ring
  linear_combination hs - 2*dyadic_product

theorem nonunit_of_norm {x : R} (h : (Algebra.norm ℤ x).natAbs=16) : ¬ IsUnit x := by
  intro hu
  have hi := hu.map (Algebra.norm ℤ)
  have he := Int.isUnit_iff_natAbs_eq.mp hi
  omega

theorem ref_unit_square {q w z : R} {u : Rˣ} (he : q*w=2) (hc : IsCoprime q w)
    (hz : IsUnit z) (r : Rˣ)
    (hq : SquareAt q (u:R)) (hw : SquareAt w ((u:R)*z))
    (hr : SquareAt q (r:R)) (hs : SquareAt w ((r:R)*z)) : IsSquare (u*r) := by
  have h := SquareAt.mul hc (product_sq hq hr) (cancel_sq hz hw hs)
  rw [he] at h
  apply mod_four_square_17
  simpa only [SquareAt,Units.val_mul,show (2:R)^2=4 by norm_num] using h

def Marked (x : R) (m : ℕ) : Prop := IsUnit x ∧ Signs sample17 x m

theorem Marked.mul {x y : R} {m n : ℕ} (hx : Marked x m) (hy : Marked y n) :
    Marked (x*y) (m ^^^ n) := ⟨hx.1.mul hy.1,hx.2.mul hy.2 hx.1 hy.1⟩

theorem Marked.replace {x : R} {m : ℕ} (h : Marked x m) {u : Rˣ} (hs : IsSquare (u*h.1.unit)) :
    Signs sample17 (u:R) m := by
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp hs
  intro i
  rw [← h.2 i]
  have he : (u:R)*x=(v:R)^2 := by
    simpa only [Units.val_mul,IsUnit.unit_spec,Units.val_pow_eq_pow_val] using
      congrArg (fun w : Rˣ ↦ (w:R)) hv
  have hp := sq_pos_of_ne_zero (v.isUnit.map (sample17 i)).ne_zero
  rw [← map_pow,← he,map_mul] at hp
  rcases mul_pos_iff.mp hp with g|g
  · exact iff_of_false g.1.not_gt g.2.not_gt
  · exact iff_of_true g.1 g.2

theorem Marked.transfer {x w q e : R} {m : ℕ} (h : Marked x m) {v : Rˣ}
    (hs : Signs sample17 (v:R) m) (hw : Witness q (w*x) e) : Witness q (w*(v:R)) e := by
  have hh : IsSquare (v/h.1.unit) := by
    apply rows_17.positive (degree 17 (by decide)) (adjoin 17 (by decide)) (phi_t 17 (by decide))
      UnifiedMatrices.S17_full
    intro i
    change 0 < sample17 i ((v/h.1.unit : Rˣ):R)
    rw [div_eq_mul_inv,Units.val_mul,map_mul]
    have he : sample17 i ((↑(h.1.unit⁻¹)):R)=(sample17 i x)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul,show (↑(h.1.unit⁻¹):R)*x=1 by
        conv_lhs => rhs; rw [← h.1.unit_spec]
        simp,map_one]
    rw [he,← div_eq_mul_inv]
    have hi := (hs i).trans (h.2 i).symm
    rcases lt_or_gt_of_ne (v.isUnit.map (sample17 i)).ne_zero with g|g
    · exact div_pos_of_neg_of_neg g (hi.mp g)
    · exact div_pos g (lt_of_le_of_ne (not_lt.mp (mt hi.mpr g.not_gt))
        (h.1.map (sample17 i)).ne_zero.symm)
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hh
  have he := ((eq_div_iff_mul_eq').mp hr.symm).symm
  have hx : (v:R)=x*(r:R)^2 := by
    rw [mul_comm x]

    simpa only [Units.val_mul,Units.val_pow_eq_pow_val,IsUnit.unit_spec] using
      congrArg (fun w : Rˣ ↦ (w:R)) he
  rw [hx,← mul_assoc]
  exact hw.times_square r.isUnit

end CyclotomicForms.Squares.Units
