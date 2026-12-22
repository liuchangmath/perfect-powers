import CyclotomicForms.Section2.Spectral
import CyclotomicForms.Section3.Gains

/-!
# Section 2. Specializing the cited spectral theorem

The hypotheses below expose the concrete envelope and local obligations.
No numerical comparison inequality is included among them.
-/
namespace CyclotomicForms.Section2
open OAI.NumberTheory.Beal.Cyclic Real
noncomputable section

def AtFinite {ι : Type} [Fintype ι] (s : Shape) (T : ℝ) (g cap : Nat.Primes → ℝ)
    (a b : ι → Qbar) : Prop :=
  ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
    ∃ d : ι → ℝ, (∀ i, s.Local p T (σ (a i) / σ (b i)) (d i) ∧
      s.padMin (σ (a i)) (σ (b i)) ≤ cap p) ∧
    Fintype.card ι * g p ≤ ∑ i, (d i + s.padMin (σ (a i)) (σ (b i)))

def Envelope (s : Shape) (T A : ℝ) (g : Nat.Primes → ℝ) (N : ℕ) : Prop :=
  ∃ (w : Qbar) (R : Finset Qbar) (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
      (a b : ι → Qbar) (cap : Nat.Primes → ℝ),
    s.Root w ∧ R.card ≤ N ∧ inverseStable w R ∧
    (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧ (∀ i, a i / b i ∈ R) ∧
    cap.HasFiniteSupport ∧ (9 + primeSum cap ≤ A) ∧
    (∀ i (σ : Qbar →+* ℂ),
      log (‖σ (a i)‖ ^ ((2:ℝ)/s.n) + ‖σ (b i)‖ ^ ((2:ℝ)/s.n)) ≤ A) ∧
    AtFinite s T g cap a b

theorem Envelope.bound {s : Shape} {T A : ℝ} {g : Nat.Primes → ℝ} {N : ℕ}
    (h : Envelope s T A g N) (ht : 1 < T) (hg : g.HasFiniteSupport) :
    ∃ r : ℕ, 0 < r ∧ r ≤ N ∧
      primeSum g ≤ A + s.delta + max 0 (log ((s.n : ℝ) * r / 2) + budget T) := by
  obtain ⟨w,R,ι,hι,hi,a,b,cap,hw,hN,hinv,hgood,hR,hc,hA,harch,hloc⟩ := h
  obtain ⟨i⟩ := hi
  letI : Nonempty ι := ⟨i⟩
  exact ⟨R.card, Finset.card_pos.mpr ⟨_, hR i⟩, hN,
    global_comparison s w R a b T A g cap hw hinv hgood hR ht hg hc harch hloc hA⟩

def primes (G : ℕ → ℝ) (p : Nat.Primes) : ℝ := G p.val

theorem finite_primes {G : ℕ → ℝ} {S : Finset ℕ}
    (ho : ∀ {ℓ}, ℓ ∉ S → G ℓ = 0) : (primes G).HasFiniteSupport := by
  apply (S.subtype Nat.Prime).finite_toSet.subset
  intro i hi
  exact Finset.mem_subtype.mpr (by_contra fun hn ↦ hi (ho hn))

theorem prime_sum {G : ℕ → ℝ} {S : Finset ℕ} (hp : ∀ ℓ ∈ S, Nat.Prime ℓ)
    (ho : ∀ {ℓ}, ℓ ∉ S → G ℓ = 0) :
    primeSum (primes G) = ∑ ℓ ∈ S, G ℓ * log ℓ := by
  unfold primeSum
  refine (finsum_eq_sum_of_support_subset (fun p : Nat.Primes ↦ primes G p * log p.val)
    (s := S.subtype Nat.Prime) ?_).trans (Finset.sum_subtype_of_mem (fun ℓ ↦ G ℓ * log ℓ) hp)
  intro i hi
  apply Finset.mem_subtype.mpr
  by_contra hn
  exact hi (by simp [primes, ho hn])

theorem hex_sum {T A : ℝ} {G : ℕ → ℝ} {S : Finset ℕ} {N : ℕ}
    (h : Envelope .hex T A (primes G) N) (ht : 1 < T)
    (hp : ∀ ℓ ∈ S, Nat.Prime ℓ) (ho : ∀ {ℓ}, ℓ ∉ S → G ℓ = 0) :
    ∑ ℓ ∈ S, G ℓ * log ℓ ≤ A + log (√3) + max 0 (log (3 * N / 2) + Section3.B T) := by
  obtain ⟨r,hr,hrN,hg⟩ := h.bound ht (finite_primes ho)
  have hd : Shape.hex.delta = log (√3) := by norm_num [Shape.delta, Shape.e]
  rw [prime_sum hp ho, hd, show (Shape.hex.n : ℝ) = 3 by norm_num [Shape.n]] at hg
  apply hg.trans
  apply add_le_add_right
  apply max_le_max le_rfl
  apply add_le_add_left
  exact log_le_log (by positivity) (by gcongr)

end
end CyclotomicForms.Section2
