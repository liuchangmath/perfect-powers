import Mathlib.Data.List.Range
import Mathlib.Tactic.NormNum

/-!
A finite local obstruction for the untwisted seventh form. We use only the
real signs and reduction modulo 8. Coordinates in (ℤ/8)[t]/(t³+t²-2t-1)
are encoded by u + 8*v + 64*w. This file proves the finite implication.
It leaves the passage from number field square classes to these conditions
as a separate obligation.
-/
namespace CyclotomicForms.SevenSquareSieve

def enc (u v w : ℕ) := u%8 + 8*(v%8) + 64*(w%8)
def add (x y : ℕ) := enc (x%8 + y%8) (x/8%8 + y/8%8) (x/64 + y/64)

-- t³ = 1+2t−t², t⁴ = −1−t+3t².
def mul (x y : ℕ) : ℕ :=
  let u := x%8
  let v := x/8%8
  let w := x/64
  let a := y%8
  let b := y/8%8
  let c := y/64
  let r := v*c + w*b
  let s := w*c
  enc (u*a+r+7*s) (u*b+v*a+2*r+7*s) (u*c+v*b+w*a+7*r+3*s)

def a := enc 7 4 4
def b := enc 3 4 0
def rep (i : ℕ) : ℕ :=
  let x := if i%2 == 1 then enc 7 0 0 else 1
  let x := if i/2%2 == 1 then mul x (enc 0 1 0) else x
  let x := if i/4%2 == 1 then mul x (enc 6 0 1) else x
  let x := if i/8%2 == 1 then mul x (enc 2 7 0) else x
  if i/16%2 == 1 then mul x (enc 2 0 0) else x

def sign (i : ℕ) : ℕ :=
  (if i%2 == 1 then 7 else 0) ^^^ (if i/2%2 == 1 then 3 else 0) ^^^
  (if i/4%2 == 1 then 6 else 0)

def sq : List ℕ :=
  [0,1,4,10,14,32,36,37,64,68,81,92,96,100,113,120,153,185,251,255,256,260,
   261,288,289,292,298,302,337,348,369,376,413,445,507,511]

def evenSq : List ℕ := [0,4,32,36,256,260,288,292]
def even (x : ℕ) : Bool := x%2 == 0 && x/8%2 == 0 && x/64%2 == 0

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem covers :
    (List.range 512).all (fun x => sq.contains (mul x x) &&
      (!even x || evenSq.contains (mul x x))) = true := by decide +kernel

def localTest (i j : ℕ) : Bool :=
  let d := rep i
  let e := (sq.map (mul (rep j)))
  let g := (sq.map (mul (rep (i ^^^ j))))
  (sq.any fun s => e.contains (add (mul d s) a) && g.contains (add (mul d s) b)) ||
  (evenSq.any fun s => e.contains (add d (mul a s)) && g.contains (add d (mul b s)))

def pairs : List (ℕ × ℕ) :=
  (List.range 16).flatMap (fun i => ((List.range 32).filter
    (fun j => sign j == (sign i &&& 6) && localTest i j)).map (fun j => (i,j)))

def eight : List (ℕ × ℕ) :=
  [(0,0),(0,8),(4,20),(4,28),(9,4),(9,12),(13,16),(13,24)]

theorem table : pairs = eight := by decide +kernel

/-- The integral branch and the negative-valuation branch, in the latter
case allowing any classes and requiring a nonunit denominator. -/
def LocalCondition (i j : ℕ) : Prop :=
  (∃ u v w : ℕ, u < 512 ∧ v < 512 ∧ w < 512 ∧
    add (mul (rep i) (mul u u)) a = mul (rep j) (mul v v) ∧
    add (mul (rep i) (mul u u)) b = mul (rep (i ^^^ j)) (mul w w)) ∨
  (∃ z v w : ℕ, z < 512 ∧ even z = true ∧ v < 512 ∧ w < 512 ∧
    add (rep i) (mul a (mul z z)) = mul (rep j) (mul v v) ∧
    add (rep i) (mul b (mul z z)) = mul (rep (i ^^^ j)) (mul w w))

theorem square_mem {u : ℕ} (hu : u < 512) : mul u u ∈ sq := by
  have h := List.all_eq_true.mp covers u (List.mem_range.mpr hu)
  rw [Bool.and_eq_true] at h
  exact List.contains_iff_mem.mp h.1

theorem even_mem {u : ℕ} (hu : u < 512) (he : even u = true) : mul u u ∈ evenSq := by
  have h := List.all_eq_true.mp covers u (List.mem_range.mpr hu)
  simp only [he,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
  exact List.contains_iff_mem.mp h.2

theorem test_of_local {i j : ℕ} (h : LocalCondition i j) : localTest i j = true := by
  unfold localTest
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    List.contains_iff_mem, List.mem_map]
  rcases h with ⟨u,v,w,hu,hv,hw,h₁,h₂⟩ | ⟨z,v,w,hz,he,hv,hw,h₁,h₂⟩
  · exact .inl ⟨_, square_mem hu, ⟨_,square_mem hv,h₁.symm⟩, _,square_mem hw,h₂.symm⟩
  · exact .inr ⟨_, even_mem hz he, ⟨_,square_mem hv,h₁.symm⟩, _,square_mem hw,h₂.symm⟩

theorem local_bound {i j : ℕ} (hi : i < 16) (hj : j < 32)
    (hs : sign j = (sign i &&& 6)) (h : LocalCondition i j) :
    (i,j) ∈ eight := by
  rw [← table]
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hj,
    (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr hs, test_of_local h⟩⟩

def span (e f g : ℕ) : ℕ × ℕ :=
  ((9*f) ^^^ (13*g), (8*e) ^^^ (4*f) ^^^ (16*g))

theorem in_span {i j : ℕ} (hi : i < 16) (hj : j < 32)
    (hs : sign j = (sign i &&& 6)) (h : LocalCondition i j) :
    ∃ e f g : ℕ, e ≤ 1 ∧ f ≤ 1 ∧ g ≤ 1 ∧ (i,j) = span e f g := by
  have hm := local_bound hi hj hs h
  simp only [eight, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h|h|h|h|h|h|h|h
  · exact ⟨0,0,0,by decide,by decide,by decide,h⟩
  · exact ⟨1,0,0,by decide,by decide,by decide,h⟩
  · exact ⟨0,1,1,by decide,by decide,by decide,h⟩
  · exact ⟨1,1,1,by decide,by decide,by decide,h⟩
  · exact ⟨0,1,0,by decide,by decide,by decide,h⟩
  · exact ⟨1,1,0,by decide,by decide,by decide,h⟩
  · exact ⟨0,0,1,by decide,by decide,by decide,h⟩
  · exact ⟨1,0,1,by decide,by decide,by decide,h⟩

#print axioms local_bound
#print axioms in_span
end CyclotomicForms.SevenSquareSieve
