import CyclotomicForms.Squares.LocalPrime
import CyclotomicForms.Squares.LocalPrimeDefs
import CyclotomicForms.Squares.LocalPrimeDegree
import CyclotomicForms.Squares.UnifiedInert

/-! Inert primes at 2 and the two distinct dyadic primes at p = 17. -/
universe u
namespace CyclotomicForms.SquareDescent.Dyadic
open NumberField Ideal
variable {K : Type u} [Field K] [NumberField K] {t : 𝓞 K} {k : Type*} [Field k]

private theorem norm_two {d : ℕ} (hd : Module.finrank ℚ K=d) :
    absNorm (span {(2:𝓞 K)})=2^d := by
  change absNorm (span {((2:ℕ):𝓞 K)})=2^d
  rw [absNorm_span_natCast,RingOfIntegers.rank,hd]

omit [NumberField K] in
private theorem red7 (ht : t^3+t^2-2*t-1=0)
    (f : 𝓞 K →+* k) (h2 : (2:k)=0) : 1+(f t)^2+(f t)^3=0 := by
  have hf := congrArg f ht
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_ofNat] at hf
  linear_combination (1)*hf + (1+(f t))*h2

theorem inert7 (hd : Module.finrank ℚ K=3) (ht : t^3+t^2-2*t-1=0) :
    Prime (2:𝓞 K) ∧ ∀ (k : Type u) [Field k] (f : 𝓞 K →+* k), (2:k)=0 → InertRoot (f t) := by
  constructor
  · exact prime_of_degree (t:=t) (by decide : 0 < 3) (dvd_refl _) (norm_two hd)
      (fun _ _ f h2 _ ↦ deg_seven h2 (red7 ht f h2))
  · intro k _ f h2
    exact (.inl (red7 ht f h2))

omit [NumberField K] in
private theorem red11 (ht : t^5+t^4-4*t^3-3*t^2+3*t+1=0)
    (f : 𝓞 K →+* k) (h2 : (2:k)=0) : 1+(f t)+(f t)^2+(f t)^4+(f t)^5=0 := by
  have hf := congrArg f ht
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_ofNat] at hf
  linear_combination (1)*hf + (-(f t)+2*(f t)^2+2*(f t)^3)*h2

theorem inert11 (hd : Module.finrank ℚ K=5) (ht : t^5+t^4-4*t^3-3*t^2+3*t+1=0) :
    Prime (2:𝓞 K) ∧ ∀ (k : Type u) [Field k] (f : 𝓞 K →+* k), (2:k)=0 → InertRoot (f t) := by
  constructor
  · exact prime_of_degree (t:=t) (by decide : 0 < 5) (dvd_refl _) (norm_two hd)
      (fun _ _ f h2 _ ↦ deg_eleven h2 (red11 ht f h2))
  · intro k _ f h2
    exact (.inr (.inl (red11 ht f h2)))

omit [NumberField K] in
private theorem red13 (ht : t^6+t^5-5*t^4-4*t^3+6*t^2+3*t-1=0)
    (f : 𝓞 K →+* k) (h2 : (2:k)=0) : 1+(f t)+(f t)^4+(f t)^5+(f t)^6=0 := by
  have hf := congrArg f ht
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_ofNat] at hf
  linear_combination (1)*hf + (1-(f t)-3*(f t)^2+2*(f t)^3+3*(f t)^4)*h2

theorem inert13 (hd : Module.finrank ℚ K=6) (ht : t^6+t^5-5*t^4-4*t^3+6*t^2+3*t-1=0) :
    Prime (2:𝓞 K) ∧ ∀ (k : Type u) [Field k] (f : 𝓞 K →+* k), (2:k)=0 → InertRoot (f t) := by
  constructor
  · exact prime_of_degree (t:=t) (by decide : 0 < 6) (dvd_refl _) (norm_two hd)
      (fun _ _ f h2 _ ↦ deg_thirteen h2 (red13 ht f h2))
  · intro k _ f h2
    exact (.inr (.inr (.inl (red13 ht f h2))))

omit [NumberField K] in
private theorem red17 (ht : t^8+t^7-7*t^6-6*t^5+15*t^4+10*t^3-10*t^2-4*t+1=0)
    (f : 𝓞 K →+* k) (h2 : (2:k)=0) : 1+(f t)^4+(f t)^6+(f t)^7+(f t)^8=0 := by
  have hf := congrArg f ht
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_ofNat] at hf
  linear_combination (1)*hf + (2*(f t)+5*(f t)^2-5*(f t)^3-7*(f t)^4+3*(f t)^5+4*(f t)^6)*h2

omit [NumberField K] in
private theorem red19 (ht : t^9+t^8-8*t^7-7*t^6+21*t^5+15*t^4-20*t^3-10*t^2+5*t+1=0)
    (f : 𝓞 K →+* k) (h2 : (2:k)=0) : 1+(f t)+(f t)^4+(f t)^5+(f t)^6+(f t)^8+(f t)^9=0 := by
  have hf := congrArg f ht
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_ofNat] at hf
  linear_combination (1)*hf + (-2*(f t)+5*(f t)^2+10*(f t)^3-7*(f t)^4-10*(f t)^5+4*(f t)^6+4*(f t)^7)*h2

theorem inert19 (hd : Module.finrank ℚ K=9) (ht : t^9+t^8-8*t^7-7*t^6+21*t^5+15*t^4-20*t^3-10*t^2+5*t+1=0) :
    Prime (2:𝓞 K) ∧ ∀ (k : Type u) [Field k] (f : 𝓞 K →+* k), (2:k)=0 → InertRoot (f t) := by
  constructor
  · exact prime_of_degree (t:=t) (by decide : 0 < 9) (dvd_refl _) (norm_two hd)
      (fun _ _ f h2 _ ↦ deg_nineteen h2 (red19 ht f h2))
  · intro k _ f h2
    exact (.inr (.inr (.inr (red19 ht f h2))))

omit [NumberField K] in
private theorem factors17 (ht : t^8+t^7-7*t^6-6*t^5+15*t^4+10*t^3-10*t^2-4*t+1=0)
    (f : 𝓞 K →+* k) (h2 : (2:k)=0) :
    (f t)^4+f t+1=0 ∨ (f t)^4+(f t)^3+(f t)^2+f t+1=0 := by
  apply mul_eq_zero.mp
  linear_combination (1)*(red17 ht f h2) + ((f t)+(f t)^2+(f t)^3+(f t)^4+(f t)^5)*h2

omit [NumberField K] in
theorem first17 (ht : t^8+t^7-7*t^6-6*t^5+15*t^4+10*t^3-10*t^2-4*t+1=0)
    (f : 𝓞 K →+* k) (h2 : (2:k)=0) (hq : f (qMinus t)=0) :
    (f t)^4+f t+1=0 := by
  apply (factors17 ht f h2).resolve_right
  intro he
  apply one_ne_zero (α:=k)
  simp only [qMinus,qPlus,map_sub,map_add,map_mul,map_pow,map_neg,map_ofNat] at hq
  linear_combination (1)*hq + ((f t)+(f t)^3)*he + (2*(f t)-5*(f t)^2-6*(f t)^3+2*(f t)^4+2*(f t)^5-(f t)^6-(f t)^7)*h2

omit [NumberField K] in
theorem second17 (ht : t^8+t^7-7*t^6-6*t^5+15*t^4+10*t^3-10*t^2-4*t+1=0)
    (f : 𝓞 K →+* k) (h2 : (2:k)=0) (hq : f (qPlus t)=0) :
    (f t)^4+(f t)^3+(f t)^2+f t+1=0 := by
  apply (factors17 ht f h2).resolve_left
  intro he
  apply one_ne_zero (α:=k)
  simp only [qPlus,map_sub,map_add,map_mul,map_pow,map_neg,map_ofNat] at hq
  linear_combination (1)*hq + (1+(f t)^2+(f t)^3)*he + (-2-3*(f t)+4*(f t)^2+4*(f t)^3-4*(f t)^4-3*(f t)^5)*h2

omit [NumberField K] in
theorem product17 (ht : t^8+t^7-7*t^6-6*t^5+15*t^4+10*t^3-10*t^2-4*t+1=0) :
    qMinus t*qPlus t=2 := by
  unfold qMinus qPlus
  linear_combination (2-7*t-6*t^2+6*t^3+5*t^4-t^5-t^6)*ht

theorem split17 (ht : t^8+t^7-7*t^6-6*t^5+15*t^4+10*t^3-10*t^2-4*t+1=0)
    (hp : (Algebra.norm ℤ (qPlus t)).natAbs=16)
    (hm : (Algebra.norm ℤ (qMinus t)).natAbs=16) :
    Prime (qMinus t) ∧ Prime (qPlus t) ∧ IsCoprime (qMinus t) (qPlus t) ∧ qMinus t*qPlus t=2 := by
  have he := product17 ht
  refine ⟨?_,?_,?_,he⟩
  · exact prime_of_degree (t:=t) (by decide : 0 < 4) ⟨_,he.symm⟩
      (by rw [absNorm_span_singleton,hm]; decide)
      (fun _ _ f h2 _ ↦ deg_seventeen h2 (red17 ht f h2))
  · exact prime_of_degree (t:=t) (by decide : 0 < 4) ⟨qMinus t,by rw [mul_comm,he]⟩
      (by rw [absNorm_span_singleton,hp]; decide)
      (fun _ _ f h2 _ ↦ deg_seventeen h2 (red17 ht f h2))
  · refine ⟨1-2*qPlus t,1,?_⟩
    have hs : qMinus t + qPlus t=5 := sub_add_cancel _ _
    linear_combination hs-2*he

end CyclotomicForms.SquareDescent.Dyadic
