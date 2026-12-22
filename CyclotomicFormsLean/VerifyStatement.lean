import CyclotomicForms.Aligned

/- Standalone checks for Theorem 1.1, the six propositions and seven lemmas.
   Run from the matching Lake project.
   No file of the proof library imports this check. -/
namespace ManuscriptCheck
open CyclotomicForms

def form (p : ℕ) (x y : ℤ) : ℤ :=
  ∑ j ∈ Finset.range p, (-1 : ℤ)^j * x^(p-1-j) * y^j

def admissible (p : ℕ) (x y z : ℤ) (ε n : ℕ) : Prop :=
  Int.gcd x y = 1 ∧ x * y * (x+y) ≠ 0 ∧ form p x y = (p : ℤ)^ε * z^n

def eisenstein (x y z : ℤ) (ε n : ℕ) : Prop :=
  x * y * (x+y) ≠ 0 ∧ (Odd n → 0 < z) ∧
  ∃ (η : EisensteinInt) (a b : ℤ),
    (η = 1 ∨ η = -1 ∨ η = EisensteinInt.omega ∨ η = -EisensteinInt.omega ∨
     η = EisensteinInt.omega^2 ∨ η = -(EisensteinInt.omega^2)) ∧
    Int.gcd a b = 1 ∧ ¬ (3 : ℤ) ∣ a+b ∧
    EisensteinInt.mk x y = η * EisensteinInt.pi^ε * (EisensteinInt.mk a b)^n ∧
    |z| = a^2 - a*b + b^2

def pair (U V : ℚ) (x y z : ℤ) : Prop :=
  V ≠ 0 ∧
  let r := U / V
  let a := r.num
  let b : ℤ := r.den
  let g : ℤ := Int.gcd (b+a) (b-a)
  x = (b+a) / g ∧ y = (b-a) / g ∧
  (|z| : ℚ) = ((x+y : ℚ)^2 / 4) * |(2*U-5)*r^2-1|

def family (x y z : ℤ) : Prop :=
  ∃ (m : ℕ) (U V : ℚ) (h : E0.Nonsingular U V) (u v w : ℤ),
    2 ≤ m ∧ m • E0_P = WeierstrassCurve.Affine.Point.some U V h ∧
    pair U V u v w ∧
    ((x = u ∧ y = v) ∨ (x = v ∧ y = u) ∨
     (x = -u ∧ y = -v) ∨ (x = -v ∧ y = -u)) ∧ (z = w ∨ z = -w)

/-- The printed fraction in the domain x+y ≠ 0. -/
theorem fraction {p : ℕ} {x y : ℤ} (ho : Odd p) (h : x + y ≠ 0) :
    ((x : ℚ)^p + (y : ℚ)^p) / ((x : ℚ) + y) = (form p x y : ℚ) := by
  rw [div_eq_iff (by exact_mod_cast h : (x : ℚ) + y ≠ 0), mul_comm]
  exact_mod_cast (add_mul_F ho (x := x) (y := y)).symm

theorem solution {p ε n : ℕ} {x y z : ℤ} (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 1 < n) :
    admissible p x y z ε n ↔ IsSolution p x y z ε n :=
  ⟨fun ⟨hg, hd, hf⟩ => ⟨hp, ho, hg, hd, he, hn, hf⟩,
   fun hs => ⟨hs.hcop, hs.hdom, hs.heq⟩⟩

/-- Expanding the printed hypotheses, signs and both directions of the classification. -/
theorem classification (p : ℕ) (x y z : ℤ) (ε n : ℕ) (hp : p.Prime) (ho : Odd p)
    (he : ε = 0 ∨ ε = 1) (hn : 1 < n) :
    admissible p x y z ε n ↔
      (p = 3 ∧ eisenstein x y z ε n) ∨
      (5 ≤ p ∧ ε = 0 ∧ ((x = 1 ∧ y = 1) ∨ (x = -1 ∧ y = -1)) ∧ z^n = 1) ∨
      (p = 5 ∧ n = 2 ∧ ε = 0 ∧ family x y z) :=
  (solution hp ho he hn).trans (Aligned.classification.1 p x y z ε n hp ho he hn)

/-- For each index the construction gives a non-diagonal solution in the printed domain. -/
theorem total (m : ℕ) (hm : 2 ≤ m) :
    ∃ U V : ℚ, ∃ h : E0.Nonsingular U V,
      m • E0_P = WeierstrassCurve.Affine.Point.some U V h ∧
      ∃ x y z : ℤ, pair U V x y z ∧ admissible 5 x y z 0 2 ∧ |x| ≠ |y| := by
  obtain ⟨U,V,h,hmul,x,y,z,hw,hs,hne⟩ := Aligned.classification.2.1 m hm
  exact ⟨U,V,h,hmul,x,y,z,hw,⟨hs.hcop, hs.hdom, hs.heq⟩,hne⟩

/-- The infinite set consists of distinct positive pairs, not merely infinitely many indices. -/
theorem infinite :
    Set.Infinite {a : ℤ × ℤ | 0 < a.1 ∧ 0 < a.2 ∧ a.1 ≠ a.2 ∧
      ∃ z : ℤ, admissible 5 a.1 a.2 z 0 2} := by
  apply Aligned.classification.2.2.mono
  rintro a ⟨hx,hy,hne,z,hs⟩
  exact ⟨hx,hy,hne,z,hs.hcop,hs.hdom,hs.heq⟩

#print axioms fraction
#print axioms classification
#print axioms total
#print axioms infinite
end ManuscriptCheck

namespace ManuscriptCheck
open CyclotomicForms

variable {x y z : ℤ} {p ε n : ℕ}

theorem prop3_1 (hp : 11 ≤ p) (hn : 3 ≤ n) (h : IsSolution p x y z ε n) :
    IsTrivialSolution x y z ε n :=
  Section3.trivial_ge11_three h hp hn

theorem prop3_2 (hp : 23 ≤ p) (h : IsSolution p x y z ε 2) :
    IsTrivialSolution x y z ε 2 :=
  Aligned.large_square hp h

theorem prop4_1 (hp : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19) (t Z : ℚ) :
    (Z^2 = Phi p t ↔ (t = -1 ∨ t = 0) ∧ (Z = 1 ∨ Z = -1)) ∧
    (Z^2 = (p : ℚ) * Phi p t ↔ t = 1 ∧ (Z = (p : ℚ) ∨ Z = -(p : ℚ))) :=
  Aligned.proposition4_1 hp t Z

theorem prop5_1_five (h : IsSolution 5 x y z 0 4) (hd : |x| ≠ |y|) :
    Real.log (max |(x : ℝ)| |(y : ℝ)|) < 400 :=
  Aligned.proposition5_1.1 h hd

theorem prop5_1_seven (hn : 5 ≤ n) (h : IsSolution 7 x y z ε n) (hd : |x| ≠ |y|) :
    Real.log (max |x| |y| : ℤ) < 12.64 ∧ max |x| |y| < 330000 ∧ n ≤ 23 :=
  Aligned.proposition5_1.2 hn h hd

theorem prop6_1 (hp : p = 5 ∨ p = 7) (he : ε = 0 ∨ ε = 1)
    (hg : Int.gcd x y = 1) (hd : x*y*(x+y) ≠ 0)
    (h : ((x : ℚ)^p + (y : ℚ)^p) / (x+y) = (p : ℚ)^ε * (z : ℚ)^3) :
    ε = 0 ∧ ((x = 1 ∧ y = 1) ∨ (x = -1 ∧ y = -1)) ∧ z = 1 :=
  Aligned.proposition6_1 hp he hg hd h

theorem prop8_1 (hp : (p = 11 ∧ n = 3) ∨ (p = 7 ∧ n.Prime ∧ 5 ≤ n))
    (h : IsSolution p x y z ε n) : IsTrivialSolution x y z ε n := by
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl, hq, hn⟩
  · exact Section3.trivial_cubic_11 h
  · exact Section8.seven_odd_prime h hq hn

open Section6

/-- Lemma 6.4, including the second coordinate in all three symmetry statements. -/
theorem lemma6_4 :
    (∀ a b : FiveSymmetry.K, FiveSymmetry.kappa a = a → FiveSymmetry.kappa b = b →
      a^3+b^3 ≠ FiveSymmetry.root + FiveSymmetry.root⁻¹) ∧
    (∀ a b : FiveSymmetry.K, a^3+b^3 = 1 →
      FiveSymmetry.kappa a = a ∧ FiveSymmetry.kappa b = b) ∧
    (∀ a b : SevenSymmetry.K, a^3+b^3 = 7 →
      SevenSymmetry.kappa a = a ∧ SevenSymmetry.kappa b = b) ∧
    (∀ a b : SevenSymmetry.K, a^3+b^3 = 49 →
      SevenSymmetry.sigma a = a ∧ SevenSymmetry.sigma b = b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hinv : FiveSymmetry.root⁻¹ = FiveSymmetry.root^4 := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', FiveSymmetry.primitive.pow_eq_one]
    rw [hinv]
    exact FiveDone.real_fifth
  · intro a b h
    exact ⟨FiveDone.fermat_reality a b h, FiveDone.fermat_reality b a ((add_comm _ _).trans h)⟩
  · intro a b h
    exact ⟨seven_reality a b h, seven_reality b a ((add_comm _ _).trans h)⟩
  · intro a b h
    exact ⟨fixed_forty_nine a b h, fixed_forty_nine b a ((add_comm _ _).trans h)⟩

#print axioms prop3_1
#print axioms prop3_2
#print axioms prop4_1
#print axioms prop5_1_five
#print axioms prop5_1_seven
#print axioms prop6_1
#print axioms prop8_1
#print axioms lemma6_4
end ManuscriptCheck

namespace ManuscriptCheck
open CyclotomicForms

/-- The two integer divisions in the displayed parametrization are exact. -/
theorem exact_pair (r : ℚ) :
    let a := r.num
    let b : ℤ := r.den
    let g : ℤ := Int.gcd (b+a) (b-a)
    0 < g ∧ g * ((b+a) / g) = b+a ∧ g * ((b-a) / g) = b-a := by
  let a := r.num
  let b : ℤ := r.den
  have hb : 0 < b := by dsimp [b]; exact_mod_cast r.den_pos
  have hg : 0 < Int.gcd (b+a) (b-a) := by
    apply Int.gcd_pos_iff.mpr
    omega
  have hp : (0 : ℤ) < (Int.gcd (b+a) (b-a) : ℤ) := by exact_mod_cast hg
  exact ⟨hp, Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _),
    Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)⟩

open WeierstrassCurve.Affine in
/-- Lemma 7.1. The pair (k,b) encodes kP with a possible translation by T. -/
theorem lemma7_1 :
    (∀ k : ℕ, k ≠ 0 → k • E0_P ≠ 0) ∧
    E0_T ≠ 0 ∧ E0_T + E0_T = 0 ∧ E1_T ≠ 0 ∧ E1_T + E1_T = 0 ∧
    Function.Bijective (fun k : ℤ × Bool => k.1 • E0_P + if k.2 then E0_T else 0) ∧
    (∀ Q : E1.Point, Q = 0 ∨ Q = E1_T) := by
  refine ⟨E0_P_nontorsion, ?_, Fourth.T_double, ?_, ?_,
    Fourth.E0_decomposition, E1_rational_points⟩
  · intro h
    cases h
  · intro h
    cases h
  · rw [E1_T, Point.add_self_of_Y_eq (by norm_num [negY, E1])]

#print axioms exact_pair
#print axioms lemma7_1

end ManuscriptCheck

namespace ManuscriptCheck
open CyclotomicForms NumberField NumberField.IsCMField

section
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
local notation "R" => 𝓞 (maximalRealSubfield K)

/-- Section 3. The norm is already a square in the real subfield before base change. -/
theorem real_norm_square (hc : Odd (classNumber (maximalRealSubfield K)))
    (hu : ∀ u : Rˣ, (∀ σ : K →+* ℂ, 0 < (σ (algebraMap R K (u : R))).re) → IsSquare u)
    {a : 𝓞 K} {I : Ideal (𝓞 K)} (ha : a ≠ 0) (hi : Ideal.span ({a} : Set (𝓞 K)) = I^2) :
    IsSquare (Algebra.intNorm R (𝓞 K) a) := by
  have hI := congrArg (Ideal.relNorm R) hi
  rw [Ideal.relNorm_singleton, map_pow] at hI
  obtain ⟨u,b,he⟩ := unit_mul_pow_of_ideal_power hI (Nat.coprime_two_left.mpr hc)
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp (hu u (Section3.RealNorm23.unit_pos ha he))
  rw [he, hv, Units.val_pow_eq_pow_val, ← mul_pow]
  exact (isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩

#print axioms real_norm_square
end
end ManuscriptCheck

namespace ManuscriptCheck

open CyclotomicForms

/-- Lemma 1.2 for any characteristic-zero Dedekind domain containing a primitive
`p`-th root, in particular for the ring of cyclotomic integers.
The factor at index `i` uses the exponent `i.val + 1`. Multiplying by the
denominator expresses the normalized quotient inside the ring of integers.
Only the last conclusion uses the class number hypothesis. -/
theorem lemma1_2 {R : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R]
    {p ε n : ℕ} {x y z : ℤ} {ξ : R}
    (h : IsSolution p x y z ε n) (hξ : IsPrimitiveRoot ξ p) :
    ∃ γ : Fin (p - 1) → R,
      (∀ i, γ i * (1 - ξ ^ (i.val + 1)) ^ ε = (x : R) + y * ξ ^ (i.val + 1)) ∧
      (∏ i, γ i) = (z : R) ^ n ∧
      Pairwise (fun i j ↦ IsCoprime (Ideal.span ({γ i} : Set R))
        (Ideal.span ({γ j} : Set R))) ∧
      (∀ i, ∃ I : Ideal R, Ideal.span ({γ i} : Set R) = I ^ n) ∧
      (∀ [Fintype (ClassGroup R)], n.Coprime (Fintype.card (ClassGroup R)) →
        ∀ i, ∃ (u : Rˣ) (β : R), γ i = (u : R) * β ^ n) := by
  obtain ⟨γ, hγ, hprod, _, hcop, hpowers⟩ := h.cyclotomic_splitting hξ
  refine ⟨γ, hγ, hprod, hcop, hpowers, ?_⟩
  intro inst hclass i
  obtain ⟨I, hI⟩ := hpowers i
  exact unit_mul_pow_of_ideal_power hI hclass

#print axioms lemma1_2

end ManuscriptCheck

namespace ManuscriptCheck
open NumberField CyclotomicForms

/-- Lemma 4.2. Here R is the ring of integers of the maximal real
subfield of the p-th cyclotomic field. A square root in the conclusion
is itself a unit. The residue representative r need not be a unit. -/
theorem lemma4_2 (p : ℕ) [NeZero p] (hp : p ∈ [7, 11, 13, 17, 19]) :
    let R := 𝓞 (SquareField.K p)
    IsDomain R ∧ IsPrincipalIdealRing R ∧
      ∀ u : Rˣ, ((∀ σ : R →+* ℝ, 0 < σ (u : R)) ∨
        (∃ r : R, (4 : R) ∣ (u : R) - r^2)) → IsSquare u := by
  refine ⟨inferInstance, SquareField.pid p hp, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact fun _ h ↦ h.elim Squares.Units.positive_7 Squares.Units.mod_four_square_7
  · exact fun _ h ↦ h.elim Squares.Units.positive_11 Squares.Units.mod_four_square_11
  · exact fun _ h ↦ h.elim Squares.Units.positive_13 Squares.Units.mod_four_square_13
  · exact fun _ h ↦ h.elim Squares.Units.positive_17 Squares.Units.mod_four_square_17
  · exact fun _ h ↦ h.elim Squares.Units.positive_19 Squares.Units.mod_four_square_19

#print axioms lemma4_2

end ManuscriptCheck

/-! Lemma 4.3. Keep the actual dyadic places when assembling the descent.
The coefficients A and B of the paper are (a+1)/4 and (b+1)/4. -/

namespace ManuscriptCheck

open CyclotomicForms CyclotomicForms.SquareDescent CyclotomicForms.SevenSquareHalf
open NumberField WeierstrassCurve.Affine CyclotomicForms.SquareField

set_option maxHeartbeats 4000000

/-- A nonzero point in 4E has a dyadic leading residue outside {1, A B}. -/
def FourResidue {F : Type} [Field F] [DecidableEq F] (a b : F) : Prop :=
  ∀ Q : (E a b).Point, Q ≠ 0 →
    Q ∈ Set.range (fun S : (E a b).Point ↦ (4 : ℕ) • S) →
    ∃ (x y : F) (h : (E a b).Nonsingular x y), Q = Point.some x y h ∧
    ∃ (k : Type) (_ : Field k) (v : Place F k) (n : ℕ) (r A B : k),
      (2 : k) = 0 ∧ 0 < n ∧ v.Red ((4 : F)^n * x) r ∧ r ≠ 0 ∧
      v.Red ((a+1)/4) A ∧ v.Red ((b+1)/4) B ∧ r ≠ 1 ∧ r ≠ A*B

theorem lemma4_3 {F I : Type} [Field F] [CharZero F] [DecidableEq F] {a b : F}
    {k : I → Type} [∀ i, Field (k i)] {v : ∀ i, Place F (k i)}
    (L : ∀ i, LocalParams a b (v i)) (base : I)
    {yP : F} (hP : (E a b).Nonsingular 1 yP) (J : (E a b).Point)
    (half : (2 : ℕ) • J = Point.some 1 yP hP)
    (cover : ∀ S, TorsionClass S ∨ TorsionClass (S-J) ∨
      ∃ i, (v i).depth ((2 : ℕ) • S) = 1 ∧ (L i).safe ((2 : ℕ) • S)) :
    FourResidue a b := by
  intro Q hn hQ
  obtain ⟨S, e⟩ := hQ
  change (4 : ℕ) • S = Q at e
  let H := Arithmetic.ofPlaces L base hP J half cover
  obtain ⟨i, hi⟩ := H.localData.four_safe S (by rwa [e])
  change (L i).safe ((4 : ℕ) • S) at hi
  rw [e] at hi
  cases Q with
  | zero => exact (hn rfl).elim
  | some x y h =>
    obtain ⟨n,r,hr,h1,hAB⟩ := hi
    refine ⟨x,y,h,rfl,k i,inferInstance,v i,n,r,(L i).A,(L i).B,(v i).two_zero,
      hr.pos,?_,hr.ne,(L i).hA,(L i).hB,h1,hAB⟩
    rw [show (4 : F)^n = ((2 : F)^n)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact hr.red

section Inert
variable {p : ℕ} [NeZero p] [IsPrincipalIdealRing (𝓞 (K p))]
local notation "R" => 𝓞 (K p)
local notation "ι" => algebraMap (𝓞 (K p)) (K p)

theorem inertFour [DecidableEq (K p)] {hp : 2 < p} {α β : R}
    (C : Coeffs (t p hp) ((t p hp)^2-2) α β) (T : Tests (4*α^2-1))
    (hπ : Prime (2-t p hp)) (hd : Prime (2:R) ∧
      ∀ (k : Type) [Field k] (f : R →+* k), (2:k)=0 → InertRoot (f (t p hp))) :
    FourResidue (ι (4*α^2-1)) (ι (4*β^2-1)) := by
  obtain ⟨k,_,f,v,_,_,hv⟩ := residue_place hd.1 (w := 1) ⟨0,1,by ring⟩ (mul_one _)
  let L := LocalParams.ofInert (hv (t p hp)) (hd.2 k f v.two_zero) C.left C.right
  have H := C.frame hπ
  obtain ⟨J,hJ⟩ := H.half C.roots
  obtain ⟨y,hP,he⟩ := hJ.half
  refine lemma4_3 (k := fun _ : Unit ↦ k) (v := fun _ ↦ v) (fun _ ↦ L) () hP J he ?_
  intro S
  exact (H.inert_cover hJ T hd.1 S).imp_right Or.inl
end Inert

section
local notation "T" => (t 7 (by decide))
local notation "ι" => algebraMap (𝓞 (K 7)) (K 7)
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem lemma4_3_7 [DecidableEq (K 7)] :
    FourResidue (ι (4*(alpha7 T)^2-1)) (ι (4*(beta7 T)^2-1)) := by
  let : IsPrincipalIdealRing (𝓞 (K 7)) := pid 7 (by decide)
  exact inertFour (coeff7 T (relation7 T rfl)) tests7 (prime_pi 7 (by decide))
    (Dyadic.inert7 (degree 7 (by decide)) (relation7 T rfl))
end

section
local notation "T" => (t 11 (by decide))
local notation "ι" => algebraMap (𝓞 (K 11)) (K 11)
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem lemma4_3_11 [DecidableEq (K 11)] :
    FourResidue (ι (4*(alpha11 T)^2-1)) (ι (4*(beta11 T)^2-1)) := by
  let : IsPrincipalIdealRing (𝓞 (K 11)) := pid 11 (by decide)
  exact inertFour (coeff11 T (relation11 T rfl)) tests11 (prime_pi 11 (by decide))
    (Dyadic.inert11 (degree 11 (by decide)) (relation11 T rfl))
end

section
local notation "T" => (t 13 (by decide))
local notation "ι" => algebraMap (𝓞 (K 13)) (K 13)
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem lemma4_3_13 [DecidableEq (K 13)] :
    FourResidue (ι (4*(alpha13 T)^2-1)) (ι (4*(beta13 T)^2-1)) := by
  let : IsPrincipalIdealRing (𝓞 (K 13)) := pid 13 (by decide)
  exact inertFour (coeff13 T (relation13 T rfl)) tests13 (prime_pi 13 (by decide))
    (Dyadic.inert13 (degree 13 (by decide)) (relation13 T rfl))
end

section
local notation "T" => (t 19 (by decide))
local notation "ι" => algebraMap (𝓞 (K 19)) (K 19)
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

theorem lemma4_3_19 [DecidableEq (K 19)] :
    FourResidue (ι (4*(alpha19 T)^2-1)) (ι (4*(beta19 T)^2-1)) := by
  let : IsPrincipalIdealRing (𝓞 (K 19)) := pid 19 (by decide)
  exact inertFour (coeff19 T (relation19 T rfl)) tests19 (prime_pi 19 (by decide))
    (Dyadic.inert19 (degree 19 (by decide)) (relation19 T rfl))
end

section
local notation "T" => (t 17 (by decide))
local notation "ι" => algebraMap (𝓞 (K 17)) (K 17)
local notation "a₀" => (4*(alpha17 T)^2-1)
local notation "b₀" => (4*(beta17 T)^2-1)
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem lemma4_3_17 [DecidableEq (K 17)] : FourResidue (ι a₀) (ι b₀) := by
  let : IsPrincipalIdealRing (𝓞 (K 17)) := pid 17 (by decide)
  have ht := SquareDescent.relation17 T rfl
  have C := coeff17 T ht
  have H := C.frame (prime_pi 17 (by decide))
  obtain ⟨hq,hw,hc,he⟩ := Dyadic.split17 ht norm_qPlus norm_qMinus
  have he' := (mul_comm _ _).trans he
  obtain ⟨k₁,_,f₁,v₁,_,ker₁,red₁⟩ := residue_place hq hc he
  obtain ⟨k₂,_,f₂,v₂,_,ker₂,red₂⟩ := residue_place hw hc.symm he'
  have hf₁ := Dyadic.first17 ht f₁ v₁.two_zero ((ker₁ _).mpr (dvd_refl _))
  have hf₂ := Dyadic.second17 ht f₂ v₂.two_zero ((ker₂ _).mpr (dvd_refl _))
  let L₁ := LocalParams.ofFirst (red₁ T) hf₁ C.left C.right
  let L₂ := LocalParams.ofSecond (red₂ T) hf₂ C.left C.right
  have M₁ : MixedAt a₀ b₀ ((1+2*alpha17 T)*(1+2*beta17 T)) (qMinus T) (qPlus T)
      (fun Z ↦ v₁.depth Z=1 ∧ L₁.safe Z) :=
    check_first f₁ ker₁ red₁ he hc (by simpa using hf₁) L₁ rfl rfl
  have M₂ : MixedAt a₀ b₀ ((1+2*alpha17 T)*(1+2*beta17 T)) (qPlus T) (qMinus T)
      (fun Z ↦ v₂.depth Z=1 ∧ L₂.safe Z) :=
    check_second f₂ ker₂ red₂ he' hc.symm (by simpa using hf₂) L₂ rfl rfl
  obtain ⟨J,hJ⟩ := H.half C.roots
  obtain ⟨y,hP,hP'⟩ := hJ.half
  let d : Bool → Site (ι a₀) (ι b₀) := fun i ↦
    if i then ⟨k₁,_,v₁,L₁⟩ else ⟨k₂,_,v₂,L₂⟩
  let : ∀ i, Field (d i).k := fun i ↦ (d i).field
  refine lemma4_3 (k := fun i ↦ (d i).k) (v := fun i ↦ (d i).v)
    (fun i ↦ (d i).par) true hP J hP' ?_
  intro S
  rcases H.split_cover hJ tests17 hq hw he hc pos_qMinus pos_qPlus
      (F₁ := fun Z ↦ v₁.depth Z=1 ∧ L₁.safe Z)
      (F₂ := fun Z ↦ v₂.depth Z=1 ∧ L₂.safe Z) M₁ M₂ S with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨true,h⟩)
  · exact .inr (.inr ⟨false,h⟩)
end

#print axioms lemma4_3
#print axioms lemma4_3_7
#print axioms lemma4_3_11
#print axioms lemma4_3_13
#print axioms lemma4_3_17
#print axioms lemma4_3_19

end ManuscriptCheck

namespace ManuscriptCheck
open CyclotomicForms NumberField

/-- Lemma 6.2. K and M have conductors p and 3p, respectively. -/
theorem lemma6_2 (p : ℕ) (hp : p = 5 ∨ p = 7) (K M : Type*)
    [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    [Field M] [NumberField M] [IsCyclotomicExtension {3*p} ℚ M] :
    classNumber K = 1 ∧ classNumber M = 1 := by
  rcases hp with rfl | rfl
  · let : IsCyclotomicExtension {15} ℚ M := ‹IsCyclotomicExtension {3*5} ℚ M›
    exact ⟨classNumber_five K, Section6.classNumber_fifteen M⟩
  · let : IsCyclotomicExtension {21} ℚ M := ‹IsCyclotomicExtension {3*7} ℚ M›
    exact ⟨classNumber_seven K, Section6.classNumber_twentyone M⟩

/-- Lemma 6.3 starts with the fractional equation of Proposition 6.1.
Clear its denominator before applying the two unit computations. -/
theorem lemma6_3 {p ε : ℕ} {x y z : ℤ} {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ξ : K} (hξ : IsPrimitiveRoot ξ p)
    (hp : p = 5 ∨ p = 7) (he : ε = 0 ∨ ε = 1)
    (hg : Int.gcd x y = 1) (hd : x*y*(x+y) ≠ 0)
    (hq : ((x:ℚ)^p + (y:ℚ)^p) / (x+y) = (p:ℚ)^ε * (z:ℚ)^3) :
    ∃ (h : ℕ) (β : K), (h = 0 ∨ h = 1) ∧ β ≠ 0 ∧
      (p = 5 → ((x:K) + y*ξ)/5^ε = (1+ξ)^h * β^3) ∧
      (p = 7 → (ε = 1 → h = 0) ∧ ∃ d : ℚ, d ≠ 0 ∧
        ((x:K) + y*ξ)/(1-ξ)^ε = (d:K) * (1+ξ)^h * β^3) := by
  have ho : Odd p := by rcases hp with rfl|rfl <;> decide
  have hxy := right_ne_zero_of_mul hd
  have h' := (div_eq_iff (by exact_mod_cast hxy : (x:ℚ)+y ≠ 0)).mp hq
  have hz : x^p+y^p=(p:ℤ)^ε*z^3*(x+y) := by exact_mod_cast h'
  have hf : F p x y = (p:ℤ)^ε*z^3 := by
    apply mul_left_cancel₀ hxy
    rw [add_mul_F ho,hz,mul_comm]
  have hs : IsSolution p x y z ε 3 :=
    ⟨by rcases hp with rfl|rfl <;> decide,ho,hg,hd,he,by decide,hf⟩
  rcases hp with rfl | rfl
  · obtain ⟨h,β,hh,hβ,eq⟩ := Section6.cube_unit_five hs hξ
    exact ⟨h,β,hh,hβ,fun _ => by rw [mul_comm (y:K) ξ]; exact eq,by simp⟩
  · obtain ⟨h,d,β,hh,hd',hβ,eq⟩ := Section6.cube_unit_seven hs hξ
    refine ⟨h,β,by omega,hβ,by simp,fun _ => ⟨by omega,d,hd',?_⟩⟩
    have hn : 1-ξ ≠ 0 := sub_ne_zero.mpr (hξ.ne_one (by decide)).symm
    apply (div_eq_iff (pow_ne_zero ε hn)).mpr
    rw [mul_comm (y:K) ξ,eq]
    ring

#print axioms lemma6_2
#print axioms lemma6_3

end ManuscriptCheck

#print axioms ManuscriptCheck.solution
#print axioms ManuscriptCheck.inertFour
