import CyclotomicForms.Section6.FiveSymmetry

/-! In the fifth cyclotomic field, the four coefficients modulo three form
a field. Equality of two sums of cubes then equates the sums of the inputs
modulo three, and also their products when the common sum is nonzero. -/

namespace CyclotomicForms.Section6.FiveLocal
open NumberField FiveSymmetry Section11 Section11.Residue

local instance : IsCyclotomicExtension {5} ℚ K := CyclotomicField.isCyclotomicExtension 5 ℚ

private noncomputable abbrev w : 𝓞 K := primitive.toInteger

private noncomputable def ev (v : V) : 𝓞 K := v.a + v.b*w + v.c*w^2 + v.d*w^3

private theorem ev_mul (x y : V) : ev (x.prod y) = ev x * ev y := by
  have hw : IsPrimitiveRoot w 5 := primitive.toInteger_isPrimitiveRoot
  have h : 1+w+w^2+w^3+w^4 = 0 := by
    simpa [Finset.sum_range_succ] using hw.geom_sum_eq_zero (by decide)
  simp only [V.prod,ev]
  push_cast
  linear_combination
    - ((x.b:𝓞 K)*y.d+x.c*y.c+x.d*y.b) * h -
      ((x.c:𝓞 K)*y.d+x.d*y.c+x.d*y.d*w) * hw.pow_eq_one

private theorem ev_sum (v : V) : ev v = ∑ j : Fin 4, (v.coeffs j : 𝓞 K)*w^j.val := by
  simp [ev,V.coeffs,Fin.sum_univ_four]

private theorem represent (X : 𝓞 K) : ∃ v : V, X = ev v := by
  obtain ⟨a,ha⟩ := integral_coordinates primitive X
  refine ⟨ofCoeffs a,?_⟩
  rw [ha]
  simp [ev,ofCoeffs,Fin.sum_univ_four,w]

private theorem ev_inj {v u : V} (h : ev v = ev u) : v = u := by
  let σ : K →ₐ[ℚ] ℂ := IsSepClosed.lift
  have hζ : IsPrimitiveRoot (σ root) 5 := primitive.map_of_injective σ.injective
  obtain ⟨e,he⟩ := fifth_embeddings primitive hζ
  apply ext_at hζ
  intro i
  have ht : ∀ x : V, e i (ev x : K) = x.atRoot ((σ root)^(i.val+1)) := by
    intro x
    rw [coordinates_eval primitive (ev_sum x),he,← ofCoeffs_at]
    simp [ofCoeffs,V.coeffs]
  rw [← ht,← ht,h]

private theorem ev_dvd {v : V} (hd : (3:𝓞 K) ∣ ev v) :
    3 ∣ v.a ∧ 3 ∣ v.b ∧ 3 ∣ v.c ∧ 3 ∣ v.d := by
  obtain ⟨X,hX⟩ := hd
  obtain ⟨u,hu⟩ := represent X
  have he : ev v = ev (u.scale 3) := by rw [hX,hu]; simp [V.scale,ev]; ring
  rw [ev_inj he]
  simp [V.scale]

theorem not_dvd_pair (d : ℤ) :
    ¬ (3:𝓞 K) ∣ primitive.toInteger^2 + d*primitive.toInteger^3 := by
  intro hd
  have he : (3:𝓞 K) ∣ ev ⟨0,0,1,d⟩ := by simpa [ev,w] using hd
  exact (by decide : ¬ (3:ℤ) ∣ 1) (ev_dvd he).2.2.1

private def rem3 (n : ℤ) : Fin 3 := ⟨(n % 3).toNat, by omega⟩

private theorem reduce (X : 𝓞 K) : ∃ (a b c d : Fin 3) (Y : 𝓞 K),
    X = ev ⟨a,b,c,d⟩ + 3*Y := by
  obtain ⟨v,rfl⟩ := represent X
  let r : V := ⟨rem3 v.a,rem3 v.b,rem3 v.c,rem3 v.d⟩
  let q : V := ⟨v.a/3,v.b/3,v.c/3,v.d/3⟩
  have he : v = r.plus (q.scale 3) := by
    cases v
    simp only [r,q,V.plus,V.scale,rem3,V.mk.injEq]
    omega
  refine ⟨rem3 v.a,rem3 v.b,rem3 v.c,rem3 v.d,ev q,?_⟩
  change ev v = ev r + 3*ev q
  conv_lhs => rw [he]
  simp [V.plus,V.scale,ev]
  ring

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem no_zero_divisors : ∀ (a b c d e f g h : Fin 3),
    let v := (V.mk a b c d).prod (V.mk e f g h)
    3 ∣ v.a ∧ 3 ∣ v.b ∧ 3 ∣ v.c ∧ 3 ∣ v.d →
      (a=0 ∧ b=0 ∧ c=0 ∧ d=0) ∨ (e=0 ∧ f=0 ∧ g=0 ∧ h=0) := by
  decide +kernel

theorem prime3 : Prime (3 : 𝓞 K) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro hu
    have hd : (3:𝓞 K) ∣ ev ⟨1,0,0,0⟩ := hu.dvd
    exact (by decide : ¬ (3:ℤ) ∣ 1) (ev_dvd hd).1
  intro X Y hd
  obtain ⟨a,b,c,d,Q,rfl⟩ := reduce X
  obtain ⟨e,f,g,h,R,rfl⟩ := reduce Y
  have hxy : (3:𝓞 K) ∣ ev ((V.mk a b c d).prod (V.mk e f g h)) := by
    rw [ev_mul]
    obtain ⟨T,hT⟩ := hd
    refine ⟨T - ev ⟨a,b,c,d⟩ * R - Q * ev ⟨e,f,g,h⟩ - 3*Q*R,?_⟩
    linear_combination hT
  rcases no_zero_divisors a b c d e f g h (ev_dvd hxy) with
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact .inl ⟨Q,by simp [ev]⟩
  · exact .inr ⟨R,by simp [ev]⟩

private theorem sum_product {S T P Q : 𝓞 K} (h : S^3-T^3=3*(S*P-T*Q)) :
    (3:𝓞 K) ∣ S-T ∧ (3:𝓞 K) ∣ S*(P-Q) := by
  have hd := prime3.dvd_of_dvd_pow (n := 3) (a := S-T)
    (by exact ⟨S*P-T*Q-S*T*(S-T),by linear_combination h⟩)
  refine ⟨hd,?_⟩
  obtain ⟨D,hD⟩ := hd
  refine ⟨D*T^2 + 3*D^2*T + 3*D^3 - D*Q,?_⟩
  apply mul_left_cancel₀ prime3.ne_zero
  linear_combination -h + (S^2+S*(T+3*D)+(T+3*D)^2-3*Q)*hD

theorem cube_pair {A B U V : 𝓞 K} (h : A^3+B^3=U^3+V^3) :
    (3:𝓞 K) ∣ (A+B)-(U+V) ∧ (3:𝓞 K) ∣ (A+B)*(A*B-U*V) := by
  apply sum_product
  linear_combination h

theorem unit_case {A B C : 𝓞 K} (h : A^3+B^3=C^3) :
    (3:𝓞 K) ∣ A ∨ (3:𝓞 K) ∣ B ∨ (3:𝓞 K) ∣ C := by
  obtain ⟨hs,hp⟩ := cube_pair (U := C) (V := 0) (by simpa using h : A^3+B^3=C^3+0^3)
  simp only [add_zero,mul_zero,sub_zero] at hs hp
  rcases prime3.dvd_or_dvd hp with hd|hd
  · exact .inr (.inr (by simpa using dvd_sub hd hs))
  exact (prime3.dvd_or_dvd hd).imp_right Or.inl

end CyclotomicForms.Section6.FiveLocal
