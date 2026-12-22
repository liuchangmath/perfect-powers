import CyclotomicForms

/-! Additional application tests. Run from the Lean project with the
absolute path of this file. All the examples are independent of Outstanding. -/
open CyclotomicForms

-- The ramified, non-diagonal unit solution at p = 3 survives for every n > 1.
example (n : ℕ) (hn : 1 < n) : IsEisensteinParam 2 1 1 1 n := by
  apply (three_iff (Or.inr rfl) hn).mp
  refine ⟨by decide, by decide, by decide, by decide, Or.inr rfl, hn, ?_⟩
  norm_num [F_three]

-- The explicit positive pair (8,11) and the negative choice of z.
example : IsExceptionalSquare 8 11 (-101) := by
  apply exceptional_iff.mpr
  refine ⟨⟨by decide, by decide, by decide, by decide, Or.inl rfl, by decide, ?_⟩, by decide⟩
  norm_num [F_five]

-- Swapping x,y and simultaneously changing signs.
example : IsExceptionalSquare (-11) (-8) 101 := by
  apply exceptional_iff.mpr
  refine ⟨⟨by decide, by decide, by decide, by decide, Or.inl rfl, by decide, ?_⟩, by decide⟩
  norm_num [F_five]

-- Diagonal solutions include a negative z at even exponents.
example : IsSolution 5 (-1) (-1) (-1) 0 2 := by
  exact five_square_iff.mpr (.inl ⟨rfl,.inr ⟨rfl,rfl⟩,by norm_num⟩)

-- No accidental exclusion of q = p in the reduction to a prime exponent.
example {x y z : ℤ} {p ε : ℕ} (h : IsSolution p x y z ε (p*p)) :
    IsSolution p x y (z ^ (p*p / p)) ε p :=
  h.reduceExponent h.hp.one_lt (dvd_mul_right p p)

-- The excluded value x + y = 0 cannot become a solution.
example (p ε n : ℕ) (x z : ℤ) : ¬ IsSolution p x (-x) z ε n := by
  intro h
  exact h.add_ne_zero (add_neg_cancel x)

-- The new conclusions require no additional input, including at n = p.
example {p n ε : ℕ} {x y z : ℤ} (hp : 29 ≤ p) (h : IsSolution p x y z ε n) :
    IsTrivialSolution x y z ε n := Section3.trivial_ge29 h hp

example {ε : ℕ} {x y z : ℤ} (h : IsSolution 11 x y z ε 11) :
    IsTrivialSolution x y z ε 11 := Section3.equal_exponent h (by decide)

example {ε : ℕ} {x y z : ℤ} (h : IsSolution 13 x y z ε 3) :
    IsTrivialSolution x y z ε 3 := Section3.trivial_cubic_13 h

example {ε : ℕ} {x y z : ℤ} (h : IsSolution 29 x y z ε 2) :
    IsTrivialSolution x y z ε 2 := Section3.trivial_square_ge29 h (by decide)

example {ε : ℕ} {x y z : ℤ} (h : IsSolution 11 x y z ε 9) :
    IsTrivialSolution x y z ε 9 := Section3.trivial_ge11 h (by decide) (by decide)

example {ε : ℕ} {x y z : ℤ} (h : IsSolution 5 x y z ε 23) (hb : |z| ≤ 1400) :
    IsTrivialSolution x y z ε 23 :=
  Section9.trivial_in_table h (by decide) (by decide) (by decide) (by simpa [Section9.zCap] using hb)

example {ε : ℕ} {x y z : ℤ} (h : IsSolution 11 x y z ε 3) :
    IsTrivialSolution x y z ε 3 := Section3.trivial_cubic_11 h

example {ε : ℕ} {x y z : ℤ} (h : IsSolution 7 x y z ε 5) :
    IsTrivialSolution x y z ε 5 := Section8.trivial_seven_5 h

example {ε : ℕ} {x y z : ℤ} (h : IsSolution 7 x y z ε 7) :
    IsTrivialSolution x y z ε 7 := Section8.trivial_seven_7 h

example {ε : ℕ} {x y z : ℤ} (h : IsSolution 7 x y z ε 10) :
    IsTrivialSolution x y z ε 10 := Section8.seven_proved h (by decide)

example {ε : ℕ} {x y z : ℤ} (h : IsSolution 7 x y z ε 12) :
    IsTrivialSolution x y z ε 12 := Section8.seven_all_ge_eleven h (by decide)

example {ε : ℕ} {x y z : ℤ} (h : IsSolution 7 x y z ε 23) :
    IsTrivialSolution x y z ε 23 := Section8.seven_all_ge_eleven h (by decide)

example {ε : ℕ} {x y z : ℤ} (h : IsSolution 7 x y z ε 29) :
    IsTrivialSolution x y z ε 29 := Section8.seven_all_ge_eleven h (by decide)

-- The imprimitive input with X = 86 and y = 43 cannot enter the classification.
example (ε : ℕ) (z : ℤ) : ¬ IsSolution 7 86 43 z ε 7 :=
  fun h ↦ (by decide : Int.gcd 86 43 ≠ 1) h.hcop

example {p ε : ℕ} {x y z : ℤ} (hp : p.Prime) (ho : Odd p) (hne : p ≠ 5)
    (he : ε = 0 ∨ ε = 1) :
    IsSolution p x y z ε p ↔ Classified p x y z ε p :=
  classification_equal_except_five hp ho hne he

-- Endpoints, composite exponents, and both possible twists.
example {x y z : ℤ} {n ε : ℕ} (h : IsSolution 5 x y z ε n) (hd : 4 ∣ n) :
    IsTrivialSolution x y z ε n := Section5.trivial_four_dvd h hd

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 11) (hn : |x| ≠ |y|) :
    11 ≤ |z| ∧ |z| ≤ 32000000 := by
  simpa [Section9.zCap] using (Section9.quintic_box h hn (by decide)).2

example {p ε : ℕ} {x y z : ℤ} (hp : p.Prime) (ho : Odd p) (he : ε = 0 ∨ ε = 1) :
    IsSolution p x y z ε 12 ↔ Classified p x y z ε 12 :=
  classification_from_twelve hp ho he (by decide)

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 13) :
    IsTrivialSolution x y z ε 13 := Section9.trivial_ge13 h (by decide)

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 14) :
    IsTrivialSolution x y z ε 14 := Section9.trivial_ge13 h (by decide)

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 15) :
    IsTrivialSolution x y z ε 15 := Section9.trivial_ge13 h (by decide)

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 17) :
    IsTrivialSolution x y z ε 17 := Section9.trivial_ge13 h (by decide)

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 18) :
    IsTrivialSolution x y z ε 18 := Section9.trivial_ge13 h (by decide)

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 19) :
    IsTrivialSolution x y z ε 19 := Section9.trivial_ge13 h (by decide)

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 21) :
    IsTrivialSolution x y z ε 21 := Section9.trivial_ge13 h (by decide)

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 22) :
    IsTrivialSolution x y z ε 22 := Section9.trivial_ge13 h (by decide)

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 23) :
    IsTrivialSolution x y z ε 23 := Section9.trivial_ge13 h (by decide)

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 25) :
    IsTrivialSolution x y z ε 25 := Section9.trivial_ge13 h (by decide)

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 27) :
    IsTrivialSolution x y z ε 27 := Section9.trivial_ge13 h (by decide)

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 66) :
    IsTrivialSolution x y z ε 66 := Section9.trivial_ge13 h (by decide)

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 67) :
    IsTrivialSolution x y z ε 67 := Section9.trivial_ge13 h (by decide)

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 7 x y z ε 6) :
    IsTrivialSolution x y z ε 6 := Section8.trivial_seven_6 h

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 7 x y z ε 8) :
    IsTrivialSolution x y z ε 8 := Section8.trivial_seven_8 h

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 7 x y z ε 9) :
    IsTrivialSolution x y z ε 9 := Section8.trivial_seven_9 h

example {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 3) (hn : |x| ≠ |y|) :
    100000 < |z| := Section9.remaining_base_gt hs hn (.inl rfl)

example {x y z : ℤ} (hs : IsSolution 5 x y z 0 11) (hn : |x| ≠ |y|) :
    100000 < |z| ∧ |z| < 14280000 :=
  Section9.remaining_base_interval hs hn (.inr (.inr rfl))

example {x y z : ℤ} (hs : IsSolution 5 x y z 1 11) (hn : |x| ≠ |y|) :
    100000 < |z| ∧ |z| < 21750000 :=
  Section9.remaining_base_interval hs hn (.inr (.inr rfl))

-- Direct applications of the new proofs, including both endpoints and open cases.
example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 6) :
    IsTrivialSolution x y z ε 6 := trivial_five_six h

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 10) :
    IsTrivialSolution x y z ε 10 := trivial_five_ten h

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 11) :
    IsTrivialSolution x y z ε 11 := Section9.trivial_five_eleven h

example {x y z : ℤ} (h : IsSolution 5 x y z 1 5) : False :=
  Section10.fifth_no_twist h

example {x y z : ℤ} (h : IsSolution 5 x y z 1 25) : False :=
  no_twisted_five_dvd h (by decide)

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 5 x y z ε 5) (hne : |x| ≠ |y|) :
    ε = 0 := (Section10.fifth_remaining h hne).1

example {x y z : ℤ} {ε : ℕ} (h : IsSolution 7 x y z ε 3) (hne : |x| ≠ |y|) :
    3903918926 < |z| := (Section8.SevenCube.remaining h hne).lowerZ

example {x y z : ℤ} {p ε : ℕ} (hp : p.Prime) (ho : Odd p) (he : ε = 0 ∨ ε = 1) :
    IsSolution p x y z ε 10 ↔ Classified p x y z ε 10 :=
  classification_from_ten hp ho he (by decide)

example {x y z : ℤ} :
    IsSolution 5 x y z 0 2 ↔ Classified 5 x y z 0 2 :=
  classification_five_even (.inl rfl) (by decide) (by decide)

example : (5,9) ∈ twelvePairs ∧ (7,4) ∈ twelvePairs ∧ (5,6) ∉ twelvePairs ∧
    (5,10) ∉ twelvePairs ∧ (5,11) ∉ twelvePairs := by decide

example : ClassificationTheorem ↔ TenExclusions := classification_iff_ten

example : ClassificationTheorem ↔ RestrictedCases := classification_iff_restricted

example : ((5,5),1) ∉ remainingTriples ∧ ((5,5),0) ∈ remainingTriples ∧
    ((23,2),1) ∈ remainingTriples ∧ ((23,2),0) ∈ remainingTriples := by decide

example : ClassificationTheorem ↔ TripleExclusions := classification_iff_nineteen

example {x y z : ℤ} {ε : ℕ} (hs : IsSolution 23 x y z ε 2) (hn : |x| ≠ |y|) :
    Even (NumberField.classNumber Section3.Field23) :=
  Section3.classNumber_even_of_square23 hs hn

-- The following examples intentionally keep each additional hypothesis visible.
example {x y z : ℤ} {ε : ℕ} (h : Odd (NumberField.classNumber Section3.Field23))
    (hs : IsSolution 23 x y z ε 2) : IsTrivialSolution x y z ε 2 :=
  Section3.square23_of_odd_classNumber h hs

example {x y z : ℤ} {ε : ℕ} (hv : Section11.CRTBox.Verified)
    (hs : IsSolution 5 x y z ε 7) : IsTrivialSolution x y z ε 7 :=
  Section11.seventh_of_crt hv hs

example (hc : Odd (NumberField.classNumber Section3.Field23))
    (hv : Section11.CRTBox.Verified) : ClassificationTheorem ↔ EightExclusions :=
  classification_iff_eight_given hc hv

example {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {5} ℚ K]
    {ξ : K} {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 3) (hξ : IsPrimitiveRoot ξ 5) :
    ∃ (h : ℕ) (β : K), (h = 0 ∨ h = 1) ∧ β ≠ 0 ∧
      ((x : K) + ξ*y) / 5^ε = (1+ξ)^h * β^3 :=
  Section6.cube_unit_five hs hξ

-- Unconditional applications at every newly covered pair.
example {x y z : ℤ} {ε : ℕ} (hs : IsSolution 23 x y z ε 2) :
    IsTrivialSolution x y z ε 2 := Section3.trivial_square23 hs
example {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 5) :
    IsTrivialSolution x y z ε 5 := Section10.trivial_five_five hs
example {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 7) :
    IsTrivialSolution x y z ε 7 := Section11.trivial_five_seven hs
example {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 9) :
    IsTrivialSolution x y z ε 9 := Section6.trivial_five_nine hs
example {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 4) :
    IsTrivialSolution x y z ε 4 := Section8.trivial_seven_four hs
example {x y z : ℤ} {p n ε : ℕ} (hp : p.Prime) (ho : Odd p)
    (he : ε=0 ∨ ε=1) (hn : 4 ≤ n) :
    IsSolution p x y z ε n ↔ Classified p x y z ε n :=
  classification_from_four hp ho he hn
example {x y z : ℤ} {p n : ℕ} (hp : 5 ≤ p) (hn : 4 ≤ n) :
    ¬ IsSolution p x y z 1 n := by
  intro hs
  exact (by decide : (1:ℕ) ≠ 0) (trivial_from_four hp hn hs).1
example : IsSolution 7 (-1) (-1) (-1) 0 4 :=
  (classification_from_four (by decide) (by decide) (.inl rfl) (by decide)).mpr
    (.inr (.inl ⟨by decide,rfl,.inr ⟨rfl,rfl⟩,by norm_num⟩))
example {x y z : ℤ} {p ε : ℕ} (hp : p.Prime) (ho : Odd p) (he : ε=0 ∨ ε=1) :
    IsSolution p x y z ε p ↔ Classified p x y z ε p := classification_equal hp ho he
example : sevenPairs.card = 7 ∧ fourteenTriples.card = 14 := by decide
example : (5,9) ∉ sevenPairs ∧ (7,4) ∉ sevenPairs ∧ (5,3) ∈ sevenPairs ∧
    (7,3) ∈ sevenPairs ∧ (19,2) ∈ sevenPairs ∧ (23,2) ∉ sevenPairs := by decide
example : ClassificationTheorem ↔ SevenExclusions := classification_iff_seven
example : ClassificationTheorem ↔ FourteenExclusions := classification_iff_fourteen
example : ClassificationTheorem ↔ RemainingCases := classification_iff_remaining
example : ClassificationTheorem ↔ SquarePoints ∧ CubeExclusions :=
  classification_iff_points_and_cubes
example (sq : SquarePoints) (cu : CubicPoints) : ClassificationTheorem :=
  classification_of_curve_inputs sq cu
example {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 3) (cu : CubicPoints) :
    IsTrivialSolution x y z ε 3 := cu.excludes (.inl rfl) hs
example {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 3) (cu : CubicPoints) :
    IsTrivialSolution x y z ε 3 := cu.excludes (.inr rfl) hs

-- The twisted seventh-form cubic is excluded, independently of any curve input.
example : ((7,3),1) ∉ thirteenTriples ∧ ((7,3),0) ∈ thirteenTriples := by decide
example : ((5,3),1) ∈ thirteenTriples ∧ ((5,3),0) ∈ thirteenTriples := by decide
example : thirteenTriples.card = 13 := thirteenTriples_card
example {x y z : ℤ} : ¬ IsSolution 7 x y z 1 3 := Section8.CubeSplit.no_twist
example {x y z : ℤ} {n : ℕ} (hn : 3 ≤ n) : ¬ IsSolution 7 x y z 1 n :=
  no_twisted_seven_from_three hn
example {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 3) :
    Squarefree z := Section8.CubeSplit.squarefree hs
example {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 3)
    (hx : max |x| |y| ≤ 185000000000000000) : IsTrivialSolution x y z ε 3 := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  exact hx.not_gt (Section8.CubeSplit.necessary hs hn).2.2.1
example {x y z : ℤ} : IsSolution 7 x y z 1 3 ↔ Classified 7 x y z 1 3 :=
  classification_off_thirteen (by decide) (by decide) (by decide) (by decide) (by decide)
example {p n : ℕ} {x y z : ℤ} (hp : p.Prime) (ho : Odd p) (hn : 3 ≤ n) (hh : (p,n) ≠ (5,3)) :
    IsSolution p x y z 1 n ↔ Classified p x y z 1 n :=
  classification_twist_from_three_except_five hp ho hn hh
example : ClassificationTheorem ↔ ThirteenExclusions := classification_iff_thirteen
example : ClassificationTheorem ↔ SharpCases := classification_iff_sharp

-- Endpoint tests and the new unconditional exclusions from the elliptic quotient.
example (x y : ℚ) : y^2 ≠ x*(x+49)^2+16807 := fun h ↦ Sept.no_affine h
example (t W : ℚ) : Phi 7 t = 7*W^2 ↔ t=1 ∧ (W=1 ∨ W= -1) :=
  Sept.rational_twist t W
example : Phi 7 1 = 7*(-1:ℚ)^2 := (Sept.rational_twist _ _).mpr ⟨rfl,.inr rfl⟩
example : Phi 7 1 = 7*(1:ℚ)^2 := (Sept.rational_twist _ _).mpr ⟨rfl,.inl rfl⟩
example {x y z : ℤ} {n : ℕ} : ¬ IsSolution 7 x y z 1 n := no_twisted_seven
example : ((7,2),1) ∉ twelveTriples ∧ ((7,2),0) ∈ twelveTriples ∧
    ((7,3),1) ∉ twelveTriples ∧ ((7,3),0) ∈ twelveTriples := by decide
example : twelveTriples.card = 12 := twelveTriples_card
example {x y z : ℤ} : IsSolution 7 x y z 1 2 ↔ Classified 7 x y z 1 2 :=
  classification_off_twelve_triples (by decide) (by decide) (by decide) (by decide) (by decide)
example : ClassificationTheorem ↔ TwelveExclusions := classification_iff_twelve
example : ClassificationTheorem ↔ TwelveCases := classification_iff_twelve_cases

-- No curve hypotheses, height assumptions or external computation in these applications.
example : Section6.FiveSymmetry.RealFifthCurve := Section6.FiveDone.real_fifth
example : Section6.FiveSymmetry.FermatReality := Section6.FiveDone.fermat_reality
example {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 3) :
    IsTrivialSolution x y z ε 3 := Section6.trivial_five_cube hs
example {x y z : ℤ} (hs : IsSolution 5 x y z 1 3) : False :=
  (by decide : (1:ℕ) ≠ 0) (Section6.trivial_five_cube hs).1
example {x y z : ℤ} {ε n : ℕ} (he : ε = 0 ∨ ε = 1) (hn : 1 < n) :
    IsSolution 5 x y z ε n ↔ Classified 5 x y z ε n := classification_five he hn
example {p n : ℕ} {x y z : ℤ} (hp : p.Prime) (ho : Odd p) (hn : 3 ≤ n) :
    IsSolution p x y z 1 n ↔ Classified p x y z 1 n := classification_twist_from_three hp ho hn
example : tenTriples.card = 10 := tenTriples_card
example : ClassificationTheorem ↔ TenTripleExclusions := classification_iff_ten_triples
example : ClassificationTheorem ↔ TenCases := classification_iff_ten_cases

-- All odd primes and all exponents above two.
example : Section6.SevenSymmetry.SevenReality := Section6.seven_reality
example : Section6.SevenSymmetry.Fixed49 := Section6.fixed_forty_nine
example : CubicPoints := cubic_points
example : CubeExclusions := cube_exclusions
example {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 3) :
    IsTrivialSolution x y z ε 3 := Section6.trivial_seven_cube hs
example {p n ε : ℕ} {x y z : ℤ} (hp : p.Prime) (ho : Odd p) (he : ε=0 ∨ ε=1)
    (hn : 3 ≤ n) : IsSolution p x y z ε n ↔ Classified p x y z ε n :=
  classification_from_three hp ho he hn
example {p n ε : ℕ} {x y z : ℤ} (hp : 5 ≤ p) (hn : 3 ≤ n) (h : IsSolution p x y z ε n) :
    IsTrivialSolution x y z ε n := trivial_from_three hp hn h
example : nineTriples.card = 9 := nineTriples_card
example : ClassificationTheorem ↔ NineTripleExclusions := classification_iff_nine_triples
example : ClassificationTheorem ↔ RemainingSquarePoints := classification_iff_squares

-- Unconditional theorem and the two equivalent forms of the final nine cases.
example : ClassificationTheorem := classification
example : NineTripleExclusions := nine_exclusions
example : RemainingSquarePoints := remaining_square_points
example {p ε n : ℕ} {x y z : ℤ} (hp : p.Prime) (ho : Odd p) (he : ε=0 ∨ ε=1)
    (hn : 1 < n) : IsSolution p x y z ε n ↔ Classified p x y z ε n :=
  classification_iff hp ho he hn
example {p n : ℕ} {x y z : ℤ} (hp : 7 ≤ p) : ¬ IsSolution p x y z 1 n :=
  fun h ↦ (by decide : (1:ℕ) ≠ 0) (trivial_from_seven hp h).1

-- Exercise each branch with arbitrary integral coordinates.
example {x y z : ℤ} (h : IsSolution 7 x y z 0 2) : IsTrivialSolution x y z 0 2 :=
  SquareDescent.trivial_of_ready (SquareDescent.ready7 0) h
example {x y z : ℤ} (h : IsSolution 11 x y z 0 2) : IsTrivialSolution x y z 0 2 :=
  SquareDescent.trivial_of_ready (SquareDescent.ready11 0) h
example {x y z : ℤ} (h : IsSolution 11 x y z 1 2) : IsTrivialSolution x y z 1 2 :=
  SquareDescent.trivial_of_ready (SquareDescent.ready11 1) h
example {x y z : ℤ} (h : IsSolution 13 x y z 0 2) : IsTrivialSolution x y z 0 2 :=
  SquareDescent.trivial_of_ready (SquareDescent.ready13 0) h
example {x y z : ℤ} (h : IsSolution 13 x y z 1 2) : IsTrivialSolution x y z 1 2 :=
  SquareDescent.trivial_of_ready (SquareDescent.ready13 1) h
example {x y z : ℤ} (h : IsSolution 17 x y z 0 2) : IsTrivialSolution x y z 0 2 :=
  SquareDescent.trivial_of_ready (SquareDescent.ready17 0) h
example {x y z : ℤ} (h : IsSolution 17 x y z 1 2) : IsTrivialSolution x y z 1 2 :=
  SquareDescent.trivial_of_ready (SquareDescent.ready17 1) h
example {x y z : ℤ} (h : IsSolution 19 x y z 0 2) : IsTrivialSolution x y z 0 2 :=
  SquareDescent.trivial_of_ready (SquareDescent.ready19 0) h
example {x y z : ℤ} (h : IsSolution 19 x y z 1 2) : IsTrivialSolution x y z 1 2 :=
  SquareDescent.trivial_of_ready (SquareDescent.ready19 1) h

-- The point table and bounds in the aligned edition.
example (t Z : ℚ) : (Z^2 = 19 * Phi 19 t) ↔ t = 1 ∧ (Z = 19 ∨ Z = -19) := by
  simpa using (Aligned.proposition4_1 (p := 19) (by decide) t Z).2
example {x y z : ℤ} (h : IsSolution 7 x y z 0 5) (hne : |x| ≠ |y|) :
    Real.log (max |x| |y| : ℤ) < 12.64 :=
  (Aligned.proposition5_1.2 (by decide) h hne).1
example {x y z : ℤ} (hg : Int.gcd x y = 1) (hd : x*y*(x+y) ≠ 0)
    (h : ((x:ℚ)^5 + (y:ℚ)^5) / (x+y) = (5:ℚ)^0 * (z:ℚ)^3) : z = 1 :=
  (Aligned.proposition6_1 (p:=5) (ε:=0) (.inl rfl) (.inl rfl) hg hd h).2.2

example : ClassificationTheorem := Aligned.classification
