import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Basic

/-! Generated with GenerateFifteen.lean and fifteen.gp. Checked by the kernel. -/
namespace CyclotomicForms.Section6.FifteenData

def point0 : ZMod 31 := 9
def point1 : ZMod 31 := 19
def point2 : ZMod 31 := 20
def point3 : ZMod 31 := 10

def expr {R : Type*} [CommRing R] (x w : R) (i j k : ℕ) : R :=
  w^i * (1-x*w)^j * (1-x^2*w)^k

variable {R : Type*} [CommRing R] (x w : R)
  (hx : x^4+x^3+x^2+x+1 = 0) (hw : w^2+w+1 = 0) (hn : ¬ (3:R) ∣ 1+2*w)

include hx hw hn

set_option maxHeartbeats 800000 in
private theorem row001 :
    ¬ (3:R) ∣ expr x w 0 0 1 - expr x (-1-w) 0 0 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-x^3)*s-(1+2*w)*0,?_⟩
  linear_combination (-x^3)*hs - (-x^3)*0*hw - (1+2*w)*(-1 + x)*hx

set_option maxHeartbeats 800000 in
private theorem row002 :
    ¬ (3:R) ∣ expr x w 0 0 2 - expr x (-1-w) 0 0 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 + x - x^2)*s-(1+2*w)*(-1 - x^2 - x^3),?_⟩
  linear_combination (1 + x - x^2)*hs - (1 + x - x^2)*0*hw - (1+2*w)*(2 - 2*x + x^2)*hx

set_option maxHeartbeats 800000 in
private theorem row010 :
    ¬ (3:R) ∣ expr x w 0 1 0 - expr x (-1-w) 0 1 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 + x + x^2 + x^3)*s-(1+2*w)*0,?_⟩
  linear_combination (1 + x + x^2 + x^3)*hs - (1 + x + x^2 + x^3)*0*hw - (1+2*w)*(-1)*hx

set_option maxHeartbeats 800000 in
private theorem row011 :
    ¬ (3:R) ∣ expr x w 0 1 1 - expr x (-1-w) 0 1 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 + x + x^3)*s-(1+2*w)*0,?_⟩
  linear_combination (1 + x + x^3)*hs - (1 + x + x^3)*0*hw - (1+2*w)*(-1 - x^2)*hx

set_option maxHeartbeats 800000 in
private theorem row012 :
    ¬ (3:R) ∣ expr x w 0 1 2 - expr x (-1-w) 0 1 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 + x^2 + x^3)*s-(1+2*w)*(-1 + x^2 + x^3),?_⟩
  linear_combination (-1 + x^2 + x^3)*hs - (-1 + x^2 + x^3)*((-x^5) + (-2*x^5)*w)*hw - (1+2*w)*(2 - x - 2*x^2 - x^3)*hx

set_option maxHeartbeats 800000 in
private theorem row020 :
    ¬ (3:R) ∣ expr x w 0 2 0 - expr x (-1-w) 0 2 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x + x^3)*s-(1+2*w)*(x^2 + x^3),?_⟩
  linear_combination (1 - x + x^3)*hs - (1 - x + x^3)*0*hw - (1+2*w)*(-1 - x)*hx

set_option maxHeartbeats 800000 in
private theorem row021 :
    ¬ (3:R) ∣ expr x w 0 2 1 - expr x (-1-w) 0 2 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x - x^3)*s-(1+2*w)*(-1),?_⟩
  linear_combination (-1 - x - x^3)*hs - (-1 - x - x^3)*((-x^4) + (-2*x^4)*w)*hw - (1+2*w)*(2 + 2*x^2)*hx

set_option maxHeartbeats 800000 in
private theorem row022 :
    ¬ (3:R) ∣ expr x w 0 2 2 - expr x (-1-w) 0 2 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-x - x^2)*s-(1+2*w)*(-1 - 2*x - 2*x^2 - x^3),?_⟩
  linear_combination (-x - x^2)*hs - (-x - x^2)*((-2*x^4 - 2*x^5 - 2*x^6) + (-4*x^4 - 4*x^5 - 4*x^6)*w)*hw - (1+2*w)*(2 + 4*x + 2*x^2 - x^4)*hx

set_option maxHeartbeats 800000 in
private theorem row100 :
    ¬ (3:R) ∣ expr x w 1 0 0 - expr x (-1-w) 1 0 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1)*s-(1+2*w)*0,?_⟩
  linear_combination (1)*hs - (1)*0*hw - (1+2*w)*0*hx

set_option maxHeartbeats 800000 in
private theorem row101 :
    ¬ (3:R) ∣ expr x w 1 0 1 - expr x (-1-w) 1 0 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-x - x^2)*s-(1+2*w)*0,?_⟩
  linear_combination (-x - x^2)*hs - (-x - x^2)*0*hw - (1+2*w)*(-1)*hx

set_option maxHeartbeats 800000 in
private theorem row102 :
    ¬ (3:R) ∣ expr x w 1 0 2 - expr x (-1-w) 1 0 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 + x - x^2 - x^3)*s-(1+2*w)*(x + x^2 + x^3),?_⟩
  linear_combination (1 + x - x^2 - x^3)*hs - (1 + x - x^2 - x^3)*((x^4) + (2*x^4)*w)*hw - (1+2*w)*(-2*x)*hx

set_option maxHeartbeats 800000 in
private theorem row110 :
    ¬ (3:R) ∣ expr x w 1 1 0 - expr x (-1-w) 1 1 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-x - x^3)*s-(1+2*w)*0,?_⟩
  linear_combination (-x - x^3)*hs - (-x - x^3)*0*hw - (1+2*w)*(-1)*hx

set_option maxHeartbeats 800000 in
private theorem row111 :
    ¬ (3:R) ∣ expr x w 1 1 1 - expr x (-1-w) 1 1 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 + x^3)*s-(1+2*w)*0,?_⟩
  linear_combination (1 + x^3)*hs - (1 + x^3)*((x^3) + (2*x^3)*w)*hw - (1+2*w)*(x)*hx

set_option maxHeartbeats 800000 in
private theorem row112 :
    ¬ (3:R) ∣ expr x w 1 1 2 - expr x (-1-w) 1 1 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x + x^3)*s-(1+2*w)*(-x^3),?_⟩
  linear_combination (1 - x + x^3)*hs - (1 - x + x^3)*((2*x^3 + x^4 + 2*x^5) + (4*x^3 + 2*x^4 + 4*x^5)*w)*hw - (1+2*w)*(x^2 + x^3 - x^4)*hx

set_option maxHeartbeats 800000 in
private theorem row120 :
    ¬ (3:R) ∣ expr x w 1 2 0 - expr x (-1-w) 1 2 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 + x^2 - x^3)*s-(1+2*w)*(x^2 + x^3),?_⟩
  linear_combination (-1 + x^2 - x^3)*hs - (-1 + x^2 - x^3)*((x^2) + (2*x^2)*w)*hw - (1+2*w)*(-2)*hx

set_option maxHeartbeats 800000 in
private theorem row121 :
    ¬ (3:R) ∣ expr x w 1 2 1 - expr x (-1-w) 1 2 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 + x + x^2 + x^3)*s-(1+2*w)*(-2 - 2*x - x^2),?_⟩
  linear_combination (-1 + x + x^2 + x^3)*hs - (-1 + x + x^2 + x^3)*((x^2 + 2*x^3 + 2*x^4) + (2*x^2 + 4*x^3 + 4*x^4)*w)*hw - (1+2*w)*(4 + x - x^3)*hx

set_option maxHeartbeats 800000 in
private theorem row122 :
    ¬ (3:R) ∣ expr x w 1 2 2 - expr x (-1-w) 1 2 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x - x^2 - x^3)*s-(1+2*w)*(1 + 3*x + 3*x^2 + x^3),?_⟩
  linear_combination (1 - x - x^2 - x^3)*hs - (1 - x - x^2 - x^3)*((x^2 + 4*x^3 + 5*x^4 + 4*x^5 + 2*x^6) + (2*x^2 + 8*x^3 + 10*x^4 + 8*x^5 + 5*x^6)*w + (3*x^6)*w^2 + (2*x^6)*w^3)*hw - (1+2*w)*(-3 - 5*x - 2*x^2 + 2*x^3 + 2*x^4 + x^5)*hx

set_option maxHeartbeats 800000 in
private theorem row200 :
    ¬ (3:R) ∣ expr x w 2 0 0 - expr x (-1-w) 2 0 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1)*s-(1+2*w)*0,?_⟩
  linear_combination (-1)*hs - (-1)*0*hw - (1+2*w)*0*hx

set_option maxHeartbeats 800000 in
private theorem row201 :
    ¬ (3:R) ∣ expr x w 2 0 1 - expr x (-1-w) 2 0 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1)*s-(1+2*w)*0,?_⟩
  linear_combination (-1)*hs - (-1)*((-x^2) + (-2*x^2)*w)*hw - (1+2*w)*0*hx

set_option maxHeartbeats 800000 in
private theorem row202 :
    ¬ (3:R) ∣ expr x w 2 0 2 - expr x (-1-w) 2 0 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 + x^2 - x^3)*s-(1+2*w)*(-1 - x^2),?_⟩
  linear_combination (1 + x^2 - x^3)*hs - (1 + x^2 - x^3)*((-2*x^2 - 2*x^4) + (-4*x^2 - 4*x^4)*w)*hw - (1+2*w)*(1 - x + 2*x^2 - x^3)*hx

set_option maxHeartbeats 800000 in
private theorem row210 :
    ¬ (3:R) ∣ expr x w 2 1 0 - expr x (-1-w) 2 1 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1)*s-(1+2*w)*0,?_⟩
  linear_combination (-1)*hs - (-1)*((-x) + (-2*x)*w)*hw - (1+2*w)*0*hx

set_option maxHeartbeats 800000 in
private theorem row211 :
    ¬ (3:R) ∣ expr x w 2 1 1 - expr x (-1-w) 2 1 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(x - x^2 - x^3)*s-(1+2*w)*(-1 - x),?_⟩
  linear_combination (x - x^2 - x^3)*hs - (x - x^2 - x^3)*((-x - x^2 - 2*x^3) + (-2*x - 2*x^2 - 4*x^3)*w)*hw - (1+2*w)*(2 - x^2)*hx

set_option maxHeartbeats 800000 in
private theorem row212 :
    ¬ (3:R) ∣ expr x w 2 1 2 - expr x (-1-w) 2 1 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 + x - x^2 + x^3)*s-(1+2*w)*(-1 - x^3),?_⟩
  linear_combination (-1 + x - x^2 + x^3)*hs - (-1 + x - x^2 + x^3)*((-x - 2*x^2 - 4*x^3 - 2*x^4 - 2*x^5) + (-2*x - 4*x^2 - 8*x^3 - 4*x^4 - 5*x^5)*w + (-3*x^5)*w^2 + (-2*x^5)*w^3)*hw - (1+2*w)*(3 - 4*x + 2*x^2 - x^3 + x^4)*hx

set_option maxHeartbeats 800000 in
private theorem row220 :
    ¬ (3:R) ∣ expr x w 2 2 0 - expr x (-1-w) 2 2 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x + x^2 + x^3)*s-(1+2*w)*(-x^2 - x^3),?_⟩
  linear_combination (-1 - x + x^2 + x^3)*hs - (-1 - x + x^2 + x^3)*((-2*x - 2*x^2) + (-4*x - 4*x^2)*w)*hw - (1+2*w)*(x)*hx

set_option maxHeartbeats 800000 in
private theorem row221 :
    ¬ (3:R) ∣ expr x w 2 2 1 - expr x (-1-w) 2 2 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(x - x^2)*s-(1+2*w)*(-1 - x),?_⟩
  linear_combination (x - x^2)*hs - (x - x^2)*((-2*x - 3*x^2 - 4*x^3 - 2*x^4) + (-4*x - 6*x^2 - 8*x^3 - 5*x^4)*w + (-3*x^4)*w^2 + (-2*x^4)*w^3)*hw - (1+2*w)*(2 - x^2)*hx

set_option maxHeartbeats 800000 in
private theorem row222 :
    ¬ (3:R) ∣ expr x w 2 2 2 - expr x (-1-w) 2 2 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(x^2 + x^3)*s-(1+2*w)*(1 + 2*x + x^2),?_⟩
  linear_combination (x^2 + x^3)*hs - (x^2 + x^3)*((-2*x - 4*x^2 - 8*x^3 - 6*x^4 - 4*x^5 - x^6) + (-4*x - 8*x^2 - 16*x^3 - 14*x^4 - 10*x^5 - 5*x^6)*w + (-6*x^4 - 6*x^5 - 9*x^6)*w^2 + (-4*x^4 - 4*x^5 - 6*x^6)*w^3)*hw - (1+2*w)*(-4 - 2*x + 2*x^2 + 3*x^3 + 2*x^4)*hx

theorem distinguish (i j k : Fin 3)
    (h : (3:R) ∣ expr x w i.val j.val k.val - expr x (-1-w) i.val j.val k.val) :
    i = 0 ∧ j = 0 ∧ k = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact ⟨rfl,rfl,rfl⟩
  · exact (row001 x w hx hw hn h).elim
  · exact (row002 x w hx hw hn h).elim
  · exact (row010 x w hx hw hn h).elim
  · exact (row011 x w hx hw hn h).elim
  · exact (row012 x w hx hw hn h).elim
  · exact (row020 x w hx hw hn h).elim
  · exact (row021 x w hx hw hn h).elim
  · exact (row022 x w hx hw hn h).elim
  · exact (row100 x w hx hw hn h).elim
  · exact (row101 x w hx hw hn h).elim
  · exact (row102 x w hx hw hn h).elim
  · exact (row110 x w hx hw hn h).elim
  · exact (row111 x w hx hw hn h).elim
  · exact (row112 x w hx hw hn h).elim
  · exact (row120 x w hx hw hn h).elim
  · exact (row121 x w hx hw hn h).elim
  · exact (row122 x w hx hw hn h).elim
  · exact (row200 x w hx hw hn h).elim
  · exact (row201 x w hx hw hn h).elim
  · exact (row202 x w hx hw hn h).elim
  · exact (row210 x w hx hw hn h).elim
  · exact (row211 x w hx hw hn h).elim
  · exact (row212 x w hx hw hn h).elim
  · exact (row220 x w hx hw hn h).elim
  · exact (row221 x w hx hw hn h).elim
  · exact (row222 x w hx hw hn h).elim

end CyclotomicForms.Section6.FifteenData
