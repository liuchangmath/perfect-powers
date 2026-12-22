import CyclotomicForms.Squares.GlobalNorm

namespace CyclotomicForms.SquareDescent
open NumberField UnifiedInput

private theorem pos_norm {t a u b m n : ℝ} {ε : ℕ}
    (ha : a^2*(2+t)=1) (ht : t < 2) (hne : m ≠ n)
    (h : u*b^2 * (2-t)^ε = m^2+t*m*n+n^2) : 0 < u := by
  have hp : 0 < 2-t := sub_pos.mpr ht
  have hs : 0 < 2+t := pos_of_mul_pos_right (ha.symm ▸ one_pos) (sq_nonneg a)
  have hx := mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hy := mul_nonneg hs.le (sq_nonneg (m+n))
  have hq : 0 < m^2+t*m*n+n^2 := by linarith only [hx,hy]
  rw [← h] at hq
  exact pos_of_mul_pos_left (pos_of_mul_pos_left hq (pow_nonneg hp.le _)) (sq_nonneg b)

section
variable {K : Type*} [Field K] [NumberField K]
local notation "R" => 𝓞 K
local notation "ι" => algebraMap (𝓞 K) K
variable {t s α β : 𝓞 K} {m n : ℤ} {ε : ℕ}

theorem Coeffs.factor (C : Coeffs t s α β) (T : Tests (4*α^2-1))
    (hp : Prime (2-t)) (hne : m ≠ n) {u : Rˣ} {b : R} (hb : (u:R)*b^2 ≠ 0)
    (he : (u:R)*b^2*(2-t)^ε=(m:R)^2+t*m*n+n^2) :
    Sq (Q (ι t) m n / (2-ι t)^ε) := by
  have hpos (σ : R →+* ℝ) : 0 < σ (u:R) := by
    have h := congrArg σ he
    have g := congrArg σ C.left
    simp only [map_mul,map_pow,map_add,map_sub,map_intCast,map_one,map_ofNat] at h g
    exact pos_norm g (C.pos σ) (by exact_mod_cast hne) h
  have hn : 2-ι t ≠ 0 := by
    rw [← map_ofNat ι 2,← map_sub]
    exact (map_ne_zero_iff ι (IsFractionRing.injective R K)).mpr hp.ne_zero
  have he' : Q (ι t) m n / (2-ι t)^ε = ι ((u:R)*b^2) := by
    rw [div_eq_iff (pow_ne_zero _ hn),Q]
    simpa only [map_mul,map_pow,map_add,map_sub,map_intCast,map_ofNat] using (congrArg ι he).symm
  rw [he']
  refine ⟨(map_ne_zero_iff ι (IsFractionRing.injective R K)).mpr hb,IsSquare.map ι ?_⟩
  obtain ⟨w,hw⟩ := T.sign _ hpos
  rw [hw,Units.val_mul]
  exact (show IsSquare ((w:R)*w) from ⟨_,rfl⟩).mul (IsSquare.sq b)

omit [NumberField K] in
theorem factor_map (f : K ≃+* K) (hf : f (ι t) = ι s)
    (h : Sq (Q (ι t) m n / (2-ι t)^ε)) : Sq (Q (ι s) m n / (2-ι s)^ε) := by
  have g : Sq (f (Q (ι t) m n / (2-ι t)^ε)) :=
    ⟨(map_ne_zero_iff f f.injective).mpr h.1,h.2.map f⟩
  simpa only [Q,map_div₀,map_pow,map_sub,map_add,map_mul,map_intCast,map_ofNat,hf] using g
end

open SquareField
variable {p : ℕ} [NeZero p] [Fact p.Prime]
local notation "R" => 𝓞 (K p)
local notation "ι" => algebraMap (𝓞 (K p)) (K p)

theorem Coeffs.full_extract [IsPrincipalIdealRing (𝓞 (K p))] {hp : 2 < p}
    {s α β : R} (C : Coeffs (t p hp) s α β)
    (T : Tests (4*α^2-1)) (hπ : Prime (2-t p hp))
    (ha : s = (t p hp)^2-2 ∨ 3 < p ∧ s = (t p hp)^3-3*t p hp)
    (ε : ℕ) :
    Extract p ε (ι (4*α^2-1)) (ι (4*β^2-1)) (ι (t p hp)) (ι s) := by
  apply C.extract (C.frame hπ)
  intro m n z hs hne
  obtain ⟨u,b,hb,he⟩ := norm_square_unit hp hs
  have h := C.factor T hπ hne hb he
  refine ⟨h,?_⟩
  rcases ha with rfl|⟨h3,rfl⟩
  · exact factor_map (aut p 2 (coprime_of_lt p (by decide) hp)) (congrArg ι (phi_t p hp)) h
  · exact factor_map (aut p 3 (coprime_of_lt p (by decide) h3)) (congrArg ι (sigma_three p h3)) h

end CyclotomicForms.SquareDescent
