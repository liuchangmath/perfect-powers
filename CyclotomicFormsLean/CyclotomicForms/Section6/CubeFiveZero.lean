import CyclotomicForms.Section6.CubeUnitFive

/-!
# §6. The exponent-zero branch at p = 5

The line through a point on U³ + V³ = d and its conjugate has a
third point over the fixed field. If that field has no affine point,
the direction lies at infinity, forcing conjugation to interchange
the two coordinates. The original numerator then gives a contradiction.
-/

namespace CyclotomicForms.Section6

open NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {5} ℚ K]
  {ξ : K} {x y z : ℤ} {ε : ℕ}

namespace CubeFiveZero

private theorem cube_root_one {r : K} (h : r^3 = 1) : r = 1 := by
  by_contra hn
  have hr : IsPrimitiveRoot r 3 := by
    refine (IsPrimitiveRoot.iff (by decide)).mpr ⟨h,?_⟩
    intro i hi hl
    interval_cases i
    · simpa using hn
    · intro he
      rw [show 3 = 2+1 by decide,pow_succ,he,one_mul] at h
      exact hn h
  have ht := hr.toInteger_isPrimitiveRoot
  obtain ⟨u,hu⟩ := ht.isUnit (by decide)
  have hc : Nat.Coprime (3 : ℕ+) (NumberField.Units.torsionOrder K) := by
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 5)]
    decide
  have he : u = 1 := by
    apply (NumberField.Units.rootsOfUnity_eq_one K (k := 3) hc).mp
    rw [mem_rootsOfUnity]
    apply Units.ext
    change (u : 𝓞 K)^3 = 1
    rw [hu, ht.pow_eq_one]
  exact ht.ne_one (by decide) (hu.symm.trans (by rw [he]; rfl))

theorem cube_injective {a b : K} (h : a^3 = b^3) : a = b := by
  by_cases hb : b = 0
  · subst b
    simp at h
    exact h
  have he : (a / b)^3 = 1 := by rw [div_pow,h,div_self (pow_ne_zero 3 hb)]
  exact (div_eq_one_iff_eq hb).mp (cube_root_one he)

omit [IsCyclotomicExtension {5} ℚ K] in
private theorem third_point {A B C D d t : K}
    (hp : (A+C)^3 + (B+D)^3 = 8*d)
    (hq : (A-C)^3 + (B-D)^3 = 8*d)
    (ht : 3*(A*C^2 + B*D^2) + t*(C^3+D^3) = 0) :
    ((A+t*C)/2)^3 + ((B+t*D)/2)^3 = d := by
  linear_combination (1+t)/16 * hp + (1-t)/16 * hq + (t^2-1)/8 * ht

omit [IsCyclotomicExtension {5} ℚ K] in
private theorem direction (κ : K ≃ₐ[ℚ] K) (hi : ∀ x, κ (κ x) = x)
    {u v d : K} (hp : u^3+v^3 = d) (hq : (κ u)^3+(κ v)^3 = d)
    (hF : ∀ U V : K, κ U = U → κ V = V → U^3+V^3 ≠ d) :
    (u-κ u)^3+(v-κ v)^3 = 0 := by
  let A := u+κ u
  let B := v+κ v
  let C := u-κ u
  let D := v-κ v
  have ha : κ A = A := by simp [A,hi,add_comm]
  have hb : κ B = B := by simp [B,hi,add_comm]
  have hc : κ C = -C := by simp [C,hi]
  have hd : κ D = -D := by simp [D,hi]
  let M := 3*(A*C^2 + B*D^2)
  let N := C^3 + D^3
  by_contra hne
  change N ≠ 0 at hne
  let t := -(M / N)
  have hm : κ M = M := by simp [map_ofNat,M,ha,hb,hc,hd]
  have hn : κ N = -N := by
    simp only [N,map_add,map_pow,hc,hd]
    ring
  have ht : κ t = -t := by simp [t,map_div₀,hm,hn,div_neg]
  apply hF ((A+t*C)/2) ((B+t*D)/2)
  · simp [map_ofNat,map_div₀,ha,ht,hc]
  · simp [map_ofNat,map_div₀,hb,ht,hd]
  apply third_point
  · dsimp [A,B,C,D]; linear_combination 8*hp
  · dsimp [A,B,C,D]; linear_combination 8*hq
  · change M + -(M/N) * N = 0
    rw [neg_mul,div_mul_cancel₀ _ hne,add_neg_cancel]

theorem swap (κ : K ≃ₐ[ℚ] K) (hi : ∀ x, κ (κ x) = x)
    {u v d : K} (hd : κ d = d) (hp : u^3+v^3 = d)
    (hF : ∀ U V : K, κ U = U → κ V = V → U^3+V^3 ≠ d) :
    κ u = v := by
  have hq : (κ u)^3+(κ v)^3 = d := by rw [← map_pow,← map_pow,← map_add,hp,hd]
  have hc := direction κ hi hp hq hF
  have he : u-κ u = -(v-κ v) := by
    apply cube_injective
    linear_combination hc
  have hv : κ v = u + v - κ u := by linear_combination -he
  have hn : u+v ≠ 0 := by
    intro h
    apply hF 0 0 (map_zero κ) (map_zero κ)
    rw [← hp,eq_neg_of_add_eq_zero_left h]
    ring
  have hu : u-κ u ≠ 0 := by
    intro h
    have hu' := (sub_eq_zero.mp h).symm
    exact hF u v hu' (by rw [hv,hu']; ring) hp
  rw [hv] at hq
  have hz : 3*(u+v)*(u-κ u)*(κ u-v) = 0 := by linear_combination hp-hq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) hn) hu))

omit [IsCyclotomicExtension {5} ℚ K] in
private theorem unequal (hξ : IsPrimitiveRoot ξ 5) (hx : x ≠ 0) (hy : y ≠ 0)
    (ε : ℕ) :
    (ξ^3*((x:K)+ξ^4*y)/5^ε)^2 ≠
      (ξ^2*((x:K)+ξ*y)/5^ε) * (ξ^4*((x:K)+ξ^2*y)/5^ε) := by
  intro he
  have h1 : ξ^6 / (5^ε)^2 * ((((x:K)+ξ^4*y)^2) - (x+ξ*y)*(x+ξ^2*y)) = 0 := by
    linear_combination he
  have h2 := (mul_eq_zero.mp h1).resolve_left
    (div_ne_zero (pow_ne_zero _ (hξ.ne_zero (by decide))) (pow_ne_zero _ (pow_ne_zero _ (by norm_num : (5:K) ≠ 0))))
  have h3 : (x:K)*y*(2*ξ^4-ξ-ξ^2) = 0 := by
    linear_combination h2 - ξ^3*(y:K)^2*hξ.pow_eq_one
  have h4 := (mul_eq_zero.mp h3).resolve_left
    (mul_ne_zero (by exact_mod_cast hx) (by exact_mod_cast hy))
  have h5 : (ξ-ξ^2)^2 = 0 := by
    linear_combination -(2*ξ^4 + ξ + ξ^2)*h4 + 4*ξ^3*hξ.pow_eq_one
  have h6 : ξ^1 = ξ^2 := by rw [pow_one]; exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h5)
  exact (by decide : (1:ℕ) ≠ 2) (hξ.pow_inj (by decide) (by decide) h6)

omit [IsCyclotomicExtension {5} ℚ K] in
theorem point (hξ : IsPrimitiveRoot ξ 5) (σ κ : K ≃ₐ[ℚ] K)
    (hσ : σ ξ = ξ^2) (hκ : κ ξ = ξ^4) {B : K} (hB : B ≠ 0)
    (he : B^3 = ξ^2*((x:K)+ξ*y)/5^ε) :
    (B / κ B)^3 + (σ B / κ B)^3 = ξ + ξ^4 ∧
    (κ B)^3 = ξ^3*((x:K)+ξ^4*y)/5^ε ∧
    (σ B)^3 = ξ^4*((x:K)+ξ^2*y)/5^ε := by
  have hb : (κ B)^3 = ξ^3*((x:K)+ξ^4*y)/5^ε := by
    rw [← map_pow,he,map_div₀,map_mul,map_pow,map_add,map_mul,map_intCast,map_intCast,hκ,
      map_pow,map_ofNat,← pow_mul,show 4*2 = 5+3 by rfl,pow_add,hξ.pow_eq_one,one_mul]
  have hs : (σ B)^3 = ξ^4*((x:K)+ξ^2*y)/5^ε := by
    rw [← map_pow,he,map_div₀,map_mul,map_pow,map_add,map_mul,map_intCast,map_intCast,hσ,
      map_pow,map_ofNat,← pow_mul]
  refine ⟨?_,hb,hs⟩
  rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero _ ((map_ne_zero_iff κ κ.injective).mpr hB)),
    he,hb,hs,← add_div, ← mul_div_assoc]
  apply congrArg (· / (5:K)^ε)
  linear_combination -(ξ^2*x + (ξ^3+ξ^6)*y)*hξ.pow_eq_one

end CubeFiveZero

/-- The sole remaining input here is absence of affine points on
the cubic over the subfield fixed by κ. -/
theorem no_cube_five_zero (hs : IsSolution 5 x y z ε 3) (hξ : IsPrimitiveRoot ξ 5)
    (σ κ : K ≃ₐ[ℚ] K) (hσ : σ ξ = ξ^2) (hκ : κ ξ = ξ^4)
    (hκκ : ∀ x, κ (κ x) = x)
    (hF : ∀ U V : K, κ U = U → κ V = V → U^3+V^3 ≠ ξ+ξ^4)
    {β : K} (hb : β ≠ 0) (he : ((x:K)+ξ*y)/5^ε = β^3) : False := by
  let B := ξ^4 * β
  have hB : B ≠ 0 := mul_ne_zero (pow_ne_zero _ (hξ.ne_zero (by decide))) hb
  have hB' : B^3 = ξ^2*((x:K)+ξ*y)/5^ε := by
    unfold B
    rw [mul_pow,← pow_mul,show 4*3 = 5*2+2 by rfl,pow_add,pow_mul,
      hξ.pow_eq_one,one_pow,one_mul,← he,mul_div_assoc]
  have hd : κ (ξ+ξ^4) = ξ+ξ^4 := by
    have hh : κ (ξ^4) = ξ := by rw [← hκ,hκκ]
    rw [map_add,hκ,hh,add_comm]
  obtain ⟨hp,hk,ht⟩ := CubeFiveZero.point hξ σ κ hσ hκ hB hB'
  have hu := CubeFiveZero.swap κ hκκ hd hp hF
  rw [map_div₀,hκκ,div_eq_div_iff hB ((map_ne_zero_iff κ κ.injective).mpr hB)] at hu
  have h₂ : (κ B)^2 = B * σ B := by rw [sq,mul_comm B]; exact hu
  apply CubeFiveZero.unequal hξ hs.x_ne_zero hs.y_ne_zero ε
  rw [← hk,← hB',← ht,← pow_mul,show 3*2 = 2*3 by rfl,pow_mul,h₂,mul_pow]

end CyclotomicForms.Section6
