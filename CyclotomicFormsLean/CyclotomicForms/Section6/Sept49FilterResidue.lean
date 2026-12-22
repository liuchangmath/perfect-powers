import CyclotomicForms.Section6.Sept49FilterAlign

/-! The character of 49 controls the product in a primitive triple.
On the real locus a second Frobenius difference restricts the residue
of the normalized product to one of two signs. -/

namespace CyclotomicForms.Section6.Sept49Filter
open NumberField SevenSymmetry
local notation "R" => 𝓞 K

theorem sum_char {x y z a b t c D Δ : R} (hw : D*Δ^3=49) (hp : x*y*z=D*c^3)
    (h3 : ¬ (3:R) ∣ c) (hx : Good x a) (hy : Good y b) (hz : Good z t) :
    ρ a+ρ b+ρ t = -1 := by
  have h49 : Good 49 800 := ⟨0,by rw [map_ofNat]; norm_num⟩
  have h49one : ρ (49:R) = 1 := by
    rw [map_ofNat]
    linear_combination 16*zero3
  have h800 : ρ (800:R) = -1 := by
    rw [map_ofNat]
    linear_combination 267*zero3
  have hh := (((hx.mul hy).mul hz).mul (good_cube Δ))
  have he : x*y*z*Δ^3=49*c^3 := by rw [hp,←hw]; ring
  rw [he,add_zero] at hh
  have hc := red_zero.not.mpr h3
  have hne : ρ ((49:R)*c^3) ≠ 0 := by
    rw [map_mul,h49one,map_pow,one_mul]
    exact pow_ne_zero _ hc
  have heq := hh.unique (h49.mul (good_cube c)) hne
  rw [map_add,map_add,add_zero,h800] at heq
  exact heq

theorem slope_char (i j k l : ℕ) :
    let G := ρ (char i j)-ρ (char k l)
    (G^3-G)^3=G^3-G := by
  have hslope (i j : ℕ) : ((ρ (char i j))^3-ρ (char i j))^3=(ρ (char i j))^3-ρ (char i j) := by
    rw [char_diff,cube_sub,cube_nat,cube_nat]
  have he : (ρ (char i j)-ρ (char k l))^3-(ρ (char i j)-ρ (char k l)) =
      ((ρ (char i j))^3-ρ (char i j))-((ρ (char k l))^3-ρ (char k l)) := by
    rw [cube_sub]
    ring
  dsimp only
  rw [he,cube_sub,hslope,hslope]

private theorem product_formula {P Z W G L : F} (hd : W≠0)
    (hm : P=Z^3-Z*W^2) (hp : P= -Z^3-G*W^3) (hk : W^27*Z=W*Z^27)
    (hl : L=G^3-G) (hf : L^3=L) : P= -L*W^3 := by
  have hmain : Z^3+Z*W^2=G*W^3 := by linear_combination hm - hp + Z^3*zero3
  have h9 : Z^9-Z*W^8=L*W^9 := by
    have h := congrArg (fun x : F ↦ x^3) hmain
    rw [cube_add] at h
    rw [hl]
    linear_combination h - W^6*hmain
  have h27 : Z^27-Z^3*W^24=L*W^27 := by
    have h := congrArg (fun x : F ↦ x^3) h9
    rw [cube_sub] at h
    linear_combination h + W^27*hf
  apply mul_right_cancel₀ (pow_ne_zero 25 hd)
  linear_combination W^25*hm - W*h27 - hk

theorem local_calc {X Y Z A B H : F} (hs : X+Y+Z=0) (hd : X-Y ≠0)
    (hc : A+B+H= -1) (hp : X*Y*Z=A*X^3+B*Y^3+H*Z^3)
    (hk : (X-Y)^27*Z=(X-Y)*Z^27) (hf : ((A-B)^3-(A-B))^3=(A-B)^3-(A-B))
    (hne : X*Y*Z≠0) : X*Y*Z=(X-Y)^3 ∨ X*Y*Z= -(X-Y)^3 := by
  let W := X-Y
  let G := A-B
  let L := G^3-G
  have hX : X=Z-W := by dsimp [W]; linear_combination -hs + X*zero3
  have hY : Y=Z+W := by dsimp [W]; linear_combination -hs + Y*zero3
  have hm : X*Y*Z=Z^3-Z*W^2 := by rw [hX,hY]; ring
  have hp' : X*Y*Z= -Z^3-G*W^3 := by
    rw [hp,hX,hY,cube_sub,cube_add]
    dsimp [G]
    linear_combination Z^3*hc
  have he : X*Y*Z= -L*W^3 := product_formula hd hm hp' hk rfl hf
  have hf' : L^3=L := hf
  have hsplit : L*(L-1)*(L+1)=0 := by linear_combination hf'
  rw [mul_eq_zero,mul_eq_zero] at hsplit
  rcases hsplit with (h|h)|h
  · exact (hne (by rw [he,h,neg_zero,zero_mul])).elim
  · right
    rw [he,sub_eq_zero.mp h,neg_one_mul]
  · left
    rw [he,eq_neg_of_add_eq_zero_left h,neg_neg,one_mul]

end CyclotomicForms.Section6.Sept49Filter
