import CyclotomicForms.Section8.Certificate
import CyclotomicForms.Section8.SevenBounds

/-! §8. One number field and one finite family of split-prime certificates
for each pair of primes. The certificates are independent of the solution. -/
namespace CyclotomicForms.Section8
open NumberField

def FieldData (p q X : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : NeZero p)
    (_ : IsCyclotomicExtension {p} ℚ K) (_ : Fintype (ClassGroup (𝓞 K)))
    (ζ : K) (hζ : IsPrimitiveRoot ζ p) (allowed : (ℕ → ℕ) → ℕ → Prop),
    q.Coprime (Fintype.card (ClassGroup (𝓞 K))) ∧
    SplitUnitCoverage p q hζ.toInteger allowed ∧
    ∀ d j, allowed d j → SplitCertificate p q X d j

theorem FieldData.exclude {p q X ε : ℕ} {x y z : ℤ}
    (data : FieldData p q X) (hs : IsSolution p x y z ε q)
    (hc : (p-1).Coprime q) (hn : |x| ≠ |y|) (hb : max |x| |y| < (X : ℤ)) : False := by
  obtain ⟨K,hK,hN,hp,hcK,hF,ζ,hζ,allowed,hclass,hunits,hcert⟩ := data
  obtain ⟨hx,hy⟩ := max_lt_iff.mp hb
  rw [← Int.natCast_natAbs] at hx hy
  exact hs.false_of_split_certificates hζ hclass hc (fun he ↦ hn (congrArg abs he))
    (by exact_mod_cast hx : x.natAbs < X) (by exact_mod_cast hy) hunits hcert

structure SplitInputs : Prop where
  seven5 : FieldData 7 5 (10^50)
  sevenLarge : ∀ q : ℕ, q.Prime → 7 ≤ q → q ≤ 110 → FieldData 7 q (10^27)
  eleven3 : FieldData 11 3 (10^24)

theorem SplitInputs.seven {q ε : ℕ} {x y z : ℤ} (d : SplitInputs)
    (c : Section5.ComparisonSeven) (hq : q.Prime) (h5 : 5 ≤ q)
    (hs : IsSolution 7 x y z ε q) : IsTrivialSolution x y z ε q := by
  by_cases hn : |x| = |y|
  · exact hs.trivial_of_abs_eq hn
  exfalso
  rcases seven_box c hq h5 hs hn with ⟨rfl,hb⟩ | ⟨h7,hu,hb⟩
  · exact d.seven5.exclude hs (by decide) hn (by push_cast; exact hb)
  have hc : (7 - 1).Coprime q := by
    apply Nat.Coprime.symm
    exact hq.coprime_iff_not_dvd.mpr (fun h ↦ by
      have := Nat.le_of_dvd (by decide : 0 < 7 - 1) h
      omega)
  exact (d.sevenLarge q hq h7 hu).exclude hs hc hn (by push_cast; exact hb)

theorem SplitInputs.eleven {ε : ℕ} {x y z : ℤ} (d : SplitInputs)
    (hs : IsSolution 11 x y z ε 3) (hn : |x| ≠ |y|) (hb : max |x| |y| < 162000) : False :=
  d.eleven3.exclude hs (by decide) hn (hb.trans (by norm_num))

end CyclotomicForms.Section8
