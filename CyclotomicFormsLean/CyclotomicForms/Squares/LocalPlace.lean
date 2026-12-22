import CyclotomicForms.Squares.UnifiedAssembly

/-!
# Local rings at unramified dyadic places

Use a subring of the field, reduction to a field, and three elementary
properties of a discrete valuation ring with uniformizer 2. No valuation
or residue function on elements outside the local ring is required.
-/
namespace CyclotomicForms.SquareDescent

structure Place (K k : Type*) [Field K] [Field k] where
  O : Subring K
  res : O →+* k
  kernel : ∀ u : O, res u = 0 ↔ (u:K)/2 ∈ O
  inverse : ∀ u : O, res u ≠ 0 → (u:K)⁻¹ ∈ O
  scale : ∀ x : K, ∃ n : ℕ, (2:K)^n*x ∈ O

namespace Place
variable {K k : Type*} [Field K] [Field k] {v : Place K k} {x y : K} {r s : k}

def Red (v : Place K k) (x : K) (r : k) : Prop :=
  ∃ u : v.O, (u:K)=x ∧ v.res u=r

theorem Red.mem (h : v.Red x r) : x ∈ v.O := by
  obtain ⟨u,rfl,_⟩ := h
  exact u.property

theorem red_of_mem (h : x ∈ v.O) : ∃ r, v.Red x r := ⟨_,⟨x,h⟩,rfl,rfl⟩

theorem Red.unique (h : v.Red x r) (h' : v.Red x s) : r=s := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := h'
  rw [show t=u from Subtype.ext ht]

theorem zero (v : Place K k) : v.Red 0 0 := ⟨0,rfl,map_zero _⟩
theorem one (v : Place K k) : v.Red 1 1 := ⟨1,rfl,map_one _⟩
theorem natCast (v : Place K k) (n : ℕ) : v.Red n n :=
  ⟨n,by simp,map_natCast _ _⟩
theorem intCast (v : Place K k) (n : ℤ) : v.Red n n :=
  ⟨n,by simp,map_intCast _ _⟩

theorem Red.add (h : v.Red x r) (g : v.Red y s) : v.Red (x+y) (r+s) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨t,rfl,rfl⟩ := g
  exact ⟨u+t,rfl,map_add _ _ _⟩

theorem Red.sub (h : v.Red x r) (g : v.Red y s) : v.Red (x-y) (r-s) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨t,rfl,rfl⟩ := g
  exact ⟨u-t,rfl,map_sub _ _ _⟩

theorem Red.neg (h : v.Red x r) : v.Red (-x) (-r) := by
  obtain ⟨u,rfl,rfl⟩ := h
  exact ⟨-u,rfl,map_neg _ _⟩

theorem Red.mul (h : v.Red x r) (g : v.Red y s) : v.Red (x*y) (r*s) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨t,rfl,rfl⟩ := g
  exact ⟨u*t,rfl,map_mul _ _ _⟩

theorem Red.pow (h : v.Red x r) (n : ℕ) : v.Red (x^n) (r^n) := by
  obtain ⟨u,rfl,rfl⟩ := h
  exact ⟨u^n,by simp,map_pow _ _ _⟩

theorem Red.ne (h : v.Red x r) (hr : r ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hr (h.unique v.zero)

theorem Red.inv (h : v.Red x r) (hr : r ≠ 0) : v.Red x⁻¹ r⁻¹ := by
  have hmem : x⁻¹ ∈ v.O := by
    obtain ⟨u,rfl,rfl⟩ := h
    exact v.inverse u hr
  obtain ⟨s,hs⟩ := red_of_mem hmem
  have hh := h.mul hs
  rw [mul_inv_cancel₀ (h.ne hr)] at hh
  have he := hh.unique v.one
  rw [← inv_eq_of_mul_eq_one_right he] at hs
  exact hs

theorem Red.div (h : v.Red x r) (g : v.Red y s) (hs : s ≠ 0) : v.Red (x/y) (r/s) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (g.inv hs)

theorem Red.half (h : v.Red x 0) : x/2 ∈ v.O := by
  obtain ⟨u,rfl,hu⟩ := h
  exact (v.kernel u).mp hu

variable [CharZero K]

theorem two (v : Place K k) : v.Red 2 0 := by
  have hx : (2:K) ∈ v.O := by norm_num
  let u : v.O := ⟨2,hx⟩
  refine ⟨u,rfl,(v.kernel u).mpr ?_⟩
  change (2:K)/2 ∈ v.O
  rw [div_self (by norm_num : (2:K) ≠ 0)]
  exact v.O.one_mem

theorem two_zero (v : Place K k) : (2:k)=0 := by
  simpa only [Nat.cast_ofNat] using (v.natCast 2).unique v.two

theorem neg_eq (v : Place K k) (r : k) : -r = r := by
  apply neg_eq_of_add_eq_zero_left
  rw [← two_mul,v.two_zero,zero_mul]

theorem four (v : Place K k) : v.Red 4 0 := by
  simpa only [show (2:K)*2 = 4 by ring,zero_mul] using v.two.mul v.two

theorem Red.factor (h : v.Red x 0) : ∃ y, y ∈ v.O ∧ x=2*y :=
  ⟨x/2,h.half,(mul_div_cancel₀ x (by norm_num : (2:K) ≠ 0)).symm⟩

omit [CharZero K] in
theorem red_pow_two (v : Place K k) (h2 : v.Red 2 0) {n : ℕ} (hn : 0 < n) :
    v.Red ((2:K)^n) 0 := by simpa only [zero_pow hn.ne'] using h2.pow n

/-- If x is not integral it has a minimal power of 2 clearing its denominator. -/
theorem denominator (h : x ∉ v.O) :
    ∃ (n : ℕ) (r : k), 0 < n ∧ r ≠ 0 ∧ v.Red ((2:K)^n*x) r := by
  classical
  let n := Nat.find (v.scale x)
  have hm : (2:K)^n*x ∈ v.O := Nat.find_spec (v.scale x)
  have hn : n ≠ 0 := by intro h0; apply h; simpa [h0] using hm
  obtain ⟨u,hu⟩ := red_of_mem hm
  refine ⟨n,u,Nat.pos_of_ne_zero hn,?_,hu⟩
  intro hz
  subst u
  have ht := hu.half
  have hh : (2:K)^n*x/2 = 2^(n-1)*x := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ n by omega),pow_succ]
    field_simp
  rw [hh] at ht
  exact (Nat.not_lt.mpr (Nat.find_min' (v.scale x) ht)) (show n-1 < n by omega)

theorem integral_of_sq (h : x^2 ∈ v.O) : x ∈ v.O := by
  by_contra hn
  obtain ⟨n,u,hn,hu,hx⟩ := denominator hn
  obtain ⟨y,hy⟩ := red_of_mem h
  have hh := hx.pow 2
  rw [mul_pow] at hh
  have hr := ((v.red_pow_two v.two hn).pow 2).mul hy
  exact pow_ne_zero 2 hu (by simpa using hh.unique hr)

end Place

/-- Residues of (a+1)/4 and (b+1)/4 and the finite exclusions (L). -/
structure LocalParams {K k : Type*} [Field K] [Field k] (a b : K) (v : Place K k) where
  A : k
  B : k
  hA : v.Red ((a+1)/4) A
  hB : v.Red ((b+1)/4) B
  A0 : A ≠ 0
  B0 : B ≠ 0
  sum0 : A+B ≠ 0
  sum1 : A+B ≠ 1
  lead1 : (A+B)^2/(A*B) ≠ 1
  leadAB : (A+B)^2/(A*B) ≠ A*B

end CyclotomicForms.SquareDescent
