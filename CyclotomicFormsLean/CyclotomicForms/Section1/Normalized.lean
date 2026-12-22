import CyclotomicForms.Section1.Reductions
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Normalization and coprimality of cyclotomic factors

The product of the normalized factors is z^n. Thus every normalized
factor is coprime to p already in the ambient ring, by an integer
Bezout identity. This avoids imposing a ramification assumption.
-/
namespace CyclotomicForms
namespace Splitting

variable {R : Type*} [CommRing R]
variable {p ε n : ℕ} {x y z : ℤ} {ζ : R}

def root (ζ : R) (i : Fin (p-1)) := ζ^(i.val+1)

def Normalized (ζ : R) (x y : ℤ) (ε : ℕ) (a : Fin (p-1) → R) : Prop :=
  ∀ i : Fin (p-1), a i * (1 - root ζ i)^ε = x + y * root ζ i

lemma one_sub_dvd (hm : (∏ i : Fin (p-1), (1 - root ζ i)) = (p:R))
    (i : Fin (p-1)) : (1 - root ζ i) ∣ (p:R) :=
  hm ▸ Finset.dvd_prod_of_mem (fun k : Fin (p-1) ↦ 1 - root ζ k) (Finset.mem_univ i)

private lemma ordered_sub_dvd (hp : p.Prime) (hz : IsPrimitiveRoot ζ p)
    (hm : (∏ i : Fin (p-1), (1 - root ζ i)) = (p:R))
    {i j : Fin (p-1)} (hij : i.val < j.val) : root ζ i - root ζ j ∣ (p:R) := by
  let k : Fin (p-1) := ⟨j.val - i.val - 1, by omega⟩
  have h : root ζ i * (1 - root ζ k) = root ζ i - root ζ j := by
    unfold root
    rw [mul_sub, mul_one, ← pow_add, show i.val+1+(k.val+1) = j.val+1 by dsimp [k]; omega]
  rw [← h, ← one_mul (p:R)]
  exact mul_dvd_mul ((hz.isUnit hp.ne_zero).pow _).dvd (one_sub_dvd hm k)

lemma sub_dvd (hp : p.Prime) (hz : IsPrimitiveRoot ζ p)
    (hm : (∏ i : Fin (p-1), (1 - root ζ i)) = (p:R))
    {i j : Fin (p-1)} (hij : i ≠ j) : root ζ i - root ζ j ∣ (p:R) := by
  rcases lt_or_gt_of_ne (mt Fin.ext hij) with h|h
  · exact ordered_sub_dvd hp hz hm h
  · rw [← neg_sub (root ζ j), neg_dvd]
    exact ordered_sub_dvd hp hz hm h

lemma normalized_exists (h : IsSolution p x y z ε n)
    (hm : (∏ i : Fin (p-1), (1 - root ζ i)) = (p:R)) :
    ∃ a : Fin (p-1) → R, Normalized ζ x y ε a := by
  have hd (i : Fin (p-1)) : (1-root ζ i)^ε ∣ (x:R) + y*root ζ i := by
    rcases h.hε with e|e
    · simp [e]
    rw [e,pow_one]
    have hs : (p:R) ∣ (x:R)+y := by
      obtain ⟨k,hk⟩ := h.epsilon_eq_one_iff.mp e
      exact ⟨(k:R), by simpa using congrArg (Int.castRingHom R) hk⟩
    rw [show (x:R) + y * root ζ i = x + y - (1-root ζ i)*y by ring]
    exact dvd_sub ((one_sub_dvd hm i).trans hs) (dvd_mul_right _ _)
  choose a ha using hd
  exact ⟨a, fun i ↦ by rw [mul_comm]; exact (ha i).symm⟩

variable {a : Fin (p-1) → R} [IsDomain R] [CharZero R]

lemma Normalized.prod (ha : Normalized ζ x y ε a) (h : IsSolution p x y z ε n)
    (hm : (∏ i : Fin (p-1), (1 - root ζ i)) = (p:R))
    (hl : (∏ i : Fin (p-1), ((x:R) + y * root ζ i)) = (F p x y : R)) :
    (∏ i, a i) = (z:R)^n := by
  have hp : (p:R) ≠ 0 := by exact_mod_cast h.hp.ne_zero
  apply mul_right_cancel₀ (pow_ne_zero ε hp)
  calc
    _ = ∏ i, a i * (1-root ζ i)^ε := by rw [Finset.prod_mul_distrib, Finset.prod_pow, hm]
    _ = (F p x y : R) := (Finset.prod_congr rfl fun i _ ↦ ha i).trans hl
    _ = _ := by rw [h.heq]; push_cast; ring

omit [IsDomain R] [CharZero R] in
lemma Normalized.coprime (ha : Normalized ζ x y ε a) (h : IsSolution p x y z ε n)
    (hz : IsPrimitiveRoot ζ p)
    (hm : (∏ i : Fin (p-1), (1 - root ζ i)) = (p:R))
    (hprod : (∏ i, a i) = (z:R)^n) :
    Pairwise (fun i j ↦ IsCoprime (a i) (a j)) := by
  intro i j hij
  have hz' : IsCoprime (z:R) (p:R) := by
    have hc := (Nat.prime_iff_prime_int.mp h.hp).coprime_iff_not_dvd.mpr h.prime_not_dvd_z
    simpa using hc.symm.map (Int.castRingHom R)
  have hxy : IsCoprime (x:R) (y:R) := by
    simpa using (Int.isCoprime_iff_gcd_eq_one.mpr h.hcop).map (Int.castRingHom R)
  have hi : IsCoprime (a i) (p:R) := by
    apply IsCoprime.of_isCoprime_of_dvd_left (hz'.pow_left (m := n))
    rw [← hprod]
    exact Finset.dvd_prod_of_mem a (Finset.mem_univ _)
  have hy := hxy.add_mul_left_left (root ζ i)
  rw [← ha i] at hy
  have hd := hi.of_isCoprime_of_dvd_right (sub_dvd h.hp hz hm hij.symm)
  have ht := (hy.of_mul_left_left.mul_right hd).add_mul_left_right ((1-root ζ i)^ε)
  rw [ha i, show (y:R) * (root ζ j - root ζ i) + (x + y * root ζ i) =
    x + y * root ζ j by ring, ← ha j] at ht
  exact ht.of_mul_right_left

end Splitting
end CyclotomicForms
