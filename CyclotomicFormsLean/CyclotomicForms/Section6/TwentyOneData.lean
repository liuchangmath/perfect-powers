import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Basic

/-! Generated with GenerateTwentyOne.lean and twentyone.gp. Checked by the kernel. -/
namespace CyclotomicForms.Section6.TwentyOneData

def point0 : ZMod 43 := 9
def point1 : ZMod 43 := 38
def point2 : ZMod 43 := 25
def point3 : ZMod 43 := 10
def point4 : ZMod 43 := 23
def point5 : ZMod 43 := 40

abbrev Exp := Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3
private def log3 (a : ZMod 43) : Fin 3 :=
  if a = 1 then 0 else if a = 36 then 1 else 2

def decode (a b c d e f : ZMod 43) : Exp :=
  (2*log3 a + 2*log3 c + 1*log3 d + 2*log3 e + 2*log3 f,
   1*log3 a + 2*log3 c + 2*log3 d + 1*log3 e,
   2*log3 a + 1*log3 c + 2*log3 d + 1*log3 f,
   1*log3 b + 1*log3 d + 2*log3 e + 2*log3 f,
   1*log3 a + 2*log3 b + 1*log3 d + 1*log3 f,
   2*log3 a + 2*log3 c + 1*log3 e)

def expr {R : Type*} [CommRing R] (x w : R) (i j k l : ℕ) : R :=
  w^i * (1-x*w)^j * (1-x^2*w)^k * (1-x^3*w)^l

variable {R : Type*} [CommRing R] (x w : R)
  (hx : x^6+x^5+x^4+x^3+x^2+x+1 = 0) (hw : w^2+w+1 = 0) (hn : ¬ (3:R) ∣ 1+2*w)

include hx hw hn

set_option maxHeartbeats 2500000 in
private theorem row0001 :
    ¬ (3:R) ∣ expr x w 0 0 0 1 - expr x (-1-w) 0 0 0 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-x^4)*s-(1+2*w)*0,?_⟩
  linear_combination (-x^4)*hs - (-x^4)*0*hw - (1+2*w)*(-1 + x)*hx

set_option maxHeartbeats 2500000 in
private theorem row0002 :
    ¬ (3:R) ∣ expr x w 0 0 0 2 - expr x (-1-w) 0 0 0 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x^2 + x^3 + x^5)*s-(1+2*w)*(x^3 + x^5),?_⟩
  linear_combination (-1 - x^2 + x^3 + x^5)*hs - (-1 - x^2 + x^3 + x^5)*0*hw - (1+2*w)*(-1 + x - x^3 + x^4 - x^5)*hx

set_option maxHeartbeats 2500000 in
private theorem row0010 :
    ¬ (3:R) ∣ expr x w 0 0 1 0 - expr x (-1-w) 0 0 1 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-x^5)*s-(1+2*w)*0,?_⟩
  linear_combination (-x^5)*hs - (-x^5)*0*hw - (1+2*w)*(-1 + x)*hx

set_option maxHeartbeats 2500000 in
private theorem row0011 :
    ¬ (3:R) ∣ expr x w 0 0 1 1 - expr x (-1-w) 0 0 1 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(x^2 + x^4 + x^5)*s-(1+2*w)*(-1),?_⟩
  linear_combination (x^2 + x^4 + x^5)*hs - (x^2 + x^4 + x^5)*0*hw - (1+2*w)*(2 - 2*x - x^4)*hx

set_option maxHeartbeats 2500000 in
private theorem row0012 :
    ¬ (3:R) ∣ expr x w 0 0 1 2 - expr x (-1-w) 0 0 1 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(x + x^2 - x^3 + x^4 + x^5)*s-(1+2*w)*(-2 - x^3 - x^4),?_⟩
  linear_combination (x + x^2 - x^3 + x^4 + x^5)*hs - (x + x^2 - x^3 + x^4 + x^5)*((-x^8) + (-2*x^8)*w)*hw - (1+2*w)*(5 - 5*x + 2*x^3 - 2*x^4 - x^5)*hx

set_option maxHeartbeats 2500000 in
private theorem row0020 :
    ¬ (3:R) ∣ expr x w 0 0 2 0 - expr x (-1-w) 0 0 2 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-x - x^2 + x^3 + x^4 + x^5)*s-(1+2*w)*(-1 + x^3 + x^4),?_⟩
  linear_combination (-x - x^2 + x^3 + x^4 + x^5)*hs - (-x - x^2 + x^3 + x^4 + x^5)*0*hw - (1+2*w)*(2 - 2*x - x^3)*hx

set_option maxHeartbeats 2500000 in
private theorem row0021 :
    ¬ (3:R) ∣ expr x w 0 0 2 1 - expr x (-1-w) 0 0 2 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 + x^2 + x^3 + x^4 + x^5)*s-(1+2*w)*(-1 + x^2 + x^3 + x^4 + x^5),?_⟩
  linear_combination (-1 + x^2 + x^3 + x^4 + x^5)*hs - (-1 + x^2 + x^3 + x^4 + x^5)*((-x^7) + (-2*x^7)*w)*hw - (1+2*w)*(2 - 2*x - x^2 - x^3 - 2*x^4)*hx

set_option maxHeartbeats 2500000 in
private theorem row0022 :
    ¬ (3:R) ∣ expr x w 0 0 2 2 - expr x (-1-w) 0 0 2 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x^2 - x^3 + x^4 - x^5)*s-(1+2*w)*(2 + 2*x - x^2 + x^3 + x^4),?_⟩
  linear_combination (1 - x^2 - x^3 + x^4 - x^5)*hs - (1 - x^2 - x^3 + x^4 - x^5)*((-2*x^7 - 2*x^8 - 2*x^10) + (-4*x^7 - 4*x^8 - 4*x^10)*w)*hw - (1+2*w)*(-7 + x + 7*x^2 - 6*x^3 + 3*x^4 + 2*x^5 - 2*x^7 + 2*x^8 - x^9)*hx

set_option maxHeartbeats 2500000 in
private theorem row0100 :
    ¬ (3:R) ∣ expr x w 0 1 0 0 - expr x (-1-w) 0 1 0 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 + x + x^2 + x^3 + x^4 + x^5)*s-(1+2*w)*0,?_⟩
  linear_combination (1 + x + x^2 + x^3 + x^4 + x^5)*hs - (1 + x + x^2 + x^3 + x^4 + x^5)*0*hw - (1+2*w)*(-1)*hx

set_option maxHeartbeats 2500000 in
private theorem row0101 :
    ¬ (3:R) ∣ expr x w 0 1 0 1 - expr x (-1-w) 0 1 0 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x - x^2 - x^5)*s-(1+2*w)*(-1),?_⟩
  linear_combination (-1 - x - x^2 - x^5)*hs - (-1 - x - x^2 - x^5)*0*hw - (1+2*w)*(2 - x + x^3)*hx

set_option maxHeartbeats 2500000 in
private theorem row0102 :
    ¬ (3:R) ∣ expr x w 0 1 0 2 - expr x (-1-w) 0 1 0 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x^2 - x^5)*s-(1+2*w)*(-1 - x^3 - x^4),?_⟩
  linear_combination (1 - x^2 - x^5)*hs - (1 - x^2 - x^5)*((-x^7) + (-2*x^7)*w)*hw - (1+2*w)*(2 - 3*x + x^2 + 2*x^3 - x^4 + x^5)*hx

set_option maxHeartbeats 2500000 in
private theorem row0110 :
    ¬ (3:R) ∣ expr x w 0 1 1 0 - expr x (-1-w) 0 1 1 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 + x^3)*s-(1+2*w)*0,?_⟩
  linear_combination (1 + x^3)*hs - (1 + x^3)*0*hw - (1+2*w)*(-1)*hx

set_option maxHeartbeats 2500000 in
private theorem row0111 :
    ¬ (3:R) ∣ expr x w 0 1 1 1 - expr x (-1-w) 0 1 1 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x + x^3 - x^4 + x^5)*s-(1+2*w)*(x^2 + x^3 + x^4 + x^5),?_⟩
  linear_combination (-1 - x + x^3 - x^4 + x^5)*hs - (-1 - x + x^3 - x^4 + x^5)*((-x^6) + (-2*x^6)*w)*hw - (1+2*w)*(-1 + 2*x - 2*x^2 + x^3 - x^4)*hx

set_option maxHeartbeats 2500000 in
private theorem row0112 :
    ¬ (3:R) ∣ expr x w 0 1 1 2 - expr x (-1-w) 0 1 1 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x - x^3 - x^4 + x^5)*s-(1+2*w)*(-x - x^2 - x^3),?_⟩
  linear_combination (-1 - x - x^3 - x^4 + x^5)*hs - (-1 - x - x^3 - x^4 + x^5)*((-2*x^6 - x^7 - x^8 - 2*x^9) + (-4*x^6 - 2*x^7 - 2*x^8 - 4*x^9)*w)*hw - (1+2*w)*(-1 + 5*x + x^2 + 2*x^3 - x^4 - 2*x^7 + x^8)*hx

set_option maxHeartbeats 2500000 in
private theorem row0120 :
    ¬ (3:R) ∣ expr x w 0 1 2 0 - expr x (-1-w) 0 1 2 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x + x^2)*s-(1+2*w)*0,?_⟩
  linear_combination (1 - x + x^2)*hs - (1 - x + x^2)*((-x^5) + (-2*x^5)*w)*hw - (1+2*w)*(-1)*hx

set_option maxHeartbeats 2500000 in
private theorem row0121 :
    ¬ (3:R) ∣ expr x w 0 1 2 1 - expr x (-1-w) 0 1 2 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-x^2 - x^3 - x^5)*s-(1+2*w)*(-x^2 - x^3 - x^4),?_⟩
  linear_combination (-x^2 - x^3 - x^5)*hs - (-x^2 - x^3 - x^5)*((-x^5 - 2*x^6 - x^7 - 2*x^8) + (-2*x^5 - 4*x^6 - 2*x^7 - 4*x^8)*w)*hw - (1+2*w)*(-1 + x + 3*x^2 + x^3 + 2*x^4 - x^5 + x^6 - x^7)*hx

set_option maxHeartbeats 2500000 in
private theorem row0122 :
    ¬ (3:R) ∣ expr x w 0 1 2 2 - expr x (-1-w) 0 1 2 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x^2 - x^3 + x^4 - x^5)*s-(1+2*w)*(-1 - 2*x^2 - x^4 + x^5),?_⟩
  linear_combination (-1 - x^2 - x^3 + x^4 - x^5)*hs - (-1 - x^2 - x^3 + x^4 - x^5)*((-x^5 - 4*x^6 - 3*x^7 - 6*x^8 - 4*x^9 - 2*x^10 - 2*x^11) + (-2*x^5 - 8*x^6 - 6*x^7 - 12*x^8 - 8*x^9 - 4*x^10 - 5*x^11)*w + (-3*x^11)*w^2 + (-2*x^11)*w^3)*hw - (1+2*w)*(2 - x + 7*x^2 - 3*x^3 + 4*x^4 - 3*x^5 + x^6 - 2*x^8 + x^9 - x^10)*hx

set_option maxHeartbeats 2500000 in
private theorem row0200 :
    ¬ (3:R) ∣ expr x w 0 2 0 0 - expr x (-1-w) 0 2 0 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 + x - x^3 + x^4)*s-(1+2*w)*(x + x^4),?_⟩
  linear_combination (-1 + x - x^3 + x^4)*hs - (-1 + x - x^3 + x^4)*0*hw - (1+2*w)*(-1)*hx

set_option maxHeartbeats 2500000 in
private theorem row0201 :
    ¬ (3:R) ∣ expr x w 0 2 0 1 - expr x (-1-w) 0 2 0 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 + x - x^2)*s-(1+2*w)*(-1 - x^2 - x^5),?_⟩
  linear_combination (-1 + x - x^2)*hs - (-1 + x - x^2)*((-x^5) + (-2*x^5)*w)*hw - (1+2*w)*(2)*hx

set_option maxHeartbeats 2500000 in
private theorem row0202 :
    ¬ (3:R) ∣ expr x w 0 2 0 2 - expr x (-1-w) 0 2 0 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(x - x^2 + x^3 + x^4 - x^5)*s-(1+2*w)*(-3 - x - x^3 - x^4 - 2*x^5),?_⟩
  linear_combination (x - x^2 + x^3 + x^4 - x^5)*hs - (x - x^2 + x^3 + x^4 - x^5)*((-2*x^5 - 2*x^7 - 2*x^8) + (-4*x^5 - 4*x^7 - 4*x^8)*w)*hw - (1+2*w)*(8 - 5*x - 5*x^2 + 6*x^3 - 4*x^4 + x^5 + 2*x^6 - x^7)*hx

set_option maxHeartbeats 2500000 in
private theorem row0210 :
    ¬ (3:R) ∣ expr x w 0 2 1 0 - expr x (-1-w) 0 2 1 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x^3)*s-(1+2*w)*(-1),?_⟩
  linear_combination (-1 - x^3)*hs - (-1 - x^3)*((-x^4) + (-2*x^4)*w)*hw - (1+2*w)*(2)*hx

set_option maxHeartbeats 2500000 in
private theorem row0211 :
    ¬ (3:R) ∣ expr x w 0 2 1 1 - expr x (-1-w) 0 2 1 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x + x^2 - x^3)*s-(1+2*w)*(-1 + x^2 + x^4),?_⟩
  linear_combination (-1 - x + x^2 - x^3)*hs - (-1 - x + x^2 - x^3)*((-x^4 - x^5 - 2*x^6 - 2*x^7) + (-2*x^4 - 2*x^5 - 4*x^6 - 4*x^7)*w)*hw - (1+2*w)*(2 - x^2 + 2*x^3 - x^4)*hx

set_option maxHeartbeats 2500000 in
private theorem row0212 :
    ¬ (3:R) ∣ expr x w 0 2 1 2 - expr x (-1-w) 0 2 1 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-x + x^2 - x^3 - x^5)*s-(1+2*w)*(2*x^2 - x^3 + x^4 - x^5),?_⟩
  linear_combination (-x + x^2 - x^3 - x^5)*hs - (-x + x^2 - x^3 - x^5)*((-x^4 - 2*x^5 - 4*x^6 - 6*x^7 - 3*x^8 - 4*x^9 - 2*x^10) + (-2*x^4 - 4*x^5 - 8*x^6 - 12*x^7 - 6*x^8 - 8*x^9 - 5*x^10)*w + (-3*x^10)*w^2 + (-2*x^10)*w^3)*hw - (1+2*w)*(-1 + x - 4*x^2 + 7*x^3 - 2*x^4 + 4*x^5 - x^6 - x^8 - x^9)*hx

set_option maxHeartbeats 2500000 in
private theorem row0220 :
    ¬ (3:R) ∣ expr x w 0 2 2 0 - expr x (-1-w) 0 2 2 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 + x^2 + x^5)*s-(1+2*w)*(x + 2*x^2 + 2*x^3 + x^4),?_⟩
  linear_combination (-1 + x^2 + x^5)*hs - (-1 + x^2 + x^5)*((-2*x^4 - 2*x^5 - 2*x^6) + (-4*x^4 - 4*x^5 - 4*x^6)*w)*hw - (1+2*w)*(-1 - 2*x^2 - x^3 - x^4 + x^5)*hx

set_option maxHeartbeats 2500000 in
private theorem row0221 :
    ¬ (3:R) ∣ expr x w 0 2 2 1 - expr x (-1-w) 0 2 2 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x + x^2 + x^3 - x^5)*s-(1+2*w)*(3*x + 5*x^2 + 6*x^3 + 4*x^4 + x^5),?_⟩
  linear_combination (-1 - x + x^2 + x^3 - x^5)*hs - (-1 - x + x^2 + x^3 - x^5)*((-2*x^4 - 3*x^5 - 6*x^6 - 5*x^7 - 4*x^8 - 2*x^9) + (-4*x^4 - 6*x^5 - 12*x^6 - 10*x^7 - 8*x^8 - 5*x^9)*w + (-3*x^9)*w^2 + (-2*x^9)*w^3)*hw - (1+2*w)*(-1 - 6*x - 3*x^2 - 2*x^3 + 3*x^4 + 3*x^5 + x^6 - x^7 - x^8)*hx

set_option maxHeartbeats 2500000 in
private theorem row0222 :
    ¬ (3:R) ∣ expr x w 0 2 2 2 - expr x (-1-w) 0 2 2 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 + x + x^2 - x^3 - x^4)*s-(1+2*w)*(4 + 7*x + 7*x^2 + 2*x^3 - x^4 - 3*x^5),?_⟩
  linear_combination (1 + x + x^2 - x^3 - x^4)*hs - (1 + x + x^2 - x^3 - x^4)*((-2*x^4 - 4*x^5 - 10*x^6 - 12*x^7 - 12*x^8 - 12*x^9 - 6*x^10 - 4*x^11 - x^12) + (-4*x^4 - 8*x^5 - 20*x^6 - 24*x^7 - 24*x^8 - 26*x^9 - 14*x^10 - 10*x^11 - 5*x^12)*w + (-6*x^9 - 6*x^10 - 6*x^11 - 9*x^12)*w^2 + (-4*x^9 - 4*x^10 - 4*x^11 - 6*x^12)*w^3)*hw - (1+2*w)*(-13 - 10*x - 3*x^2 + 9*x^3 + 8*x^4 + 8*x^5 + x^6 - 2*x^7 - 3*x^8 - 2*x^9)*hx

set_option maxHeartbeats 2500000 in
private theorem row1000 :
    ¬ (3:R) ∣ expr x w 1 0 0 0 - expr x (-1-w) 1 0 0 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1)*s-(1+2*w)*0,?_⟩
  linear_combination (1)*hs - (1)*0*hw - (1+2*w)*0*hx

set_option maxHeartbeats 2500000 in
private theorem row1001 :
    ¬ (3:R) ∣ expr x w 1 0 0 1 - expr x (-1-w) 1 0 0 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-x - x^2 - x^3)*s-(1+2*w)*0,?_⟩
  linear_combination (-x - x^2 - x^3)*hs - (-x - x^2 - x^3)*0*hw - (1+2*w)*(-1)*hx

set_option maxHeartbeats 2500000 in
private theorem row1002 :
    ¬ (3:R) ∣ expr x w 1 0 0 2 - expr x (-1-w) 1 0 0 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x^2 + x^3 - x^4 + x^5)*s-(1+2*w)*(-2 - x^2 - x^3 - x^4 - x^5),?_⟩
  linear_combination (-1 - x^2 + x^3 - x^4 + x^5)*hs - (-1 - x^2 + x^3 - x^4 + x^5)*((x^6) + (2*x^6)*w)*hw - (1+2*w)*(4 - 4*x + 2*x^2)*hx

set_option maxHeartbeats 2500000 in
private theorem row1010 :
    ¬ (3:R) ∣ expr x w 1 0 1 0 - expr x (-1-w) 1 0 1 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 + x + x^4 + x^5)*s-(1+2*w)*0,?_⟩
  linear_combination (1 + x + x^4 + x^5)*hs - (1 + x + x^4 + x^5)*0*hw - (1+2*w)*(x)*hx

set_option maxHeartbeats 2500000 in
private theorem row1011 :
    ¬ (3:R) ∣ expr x w 1 0 1 1 - expr x (-1-w) 1 0 1 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x^4 - x^5)*s-(1+2*w)*(-1),?_⟩
  linear_combination (-1 - x^4 - x^5)*hs - (-1 - x^4 - x^5)*((x^5) + (2*x^5)*w)*hw - (1+2*w)*(1 - x - x^2)*hx

set_option maxHeartbeats 2500000 in
private theorem row1012 :
    ¬ (3:R) ∣ expr x w 1 0 1 2 - expr x (-1-w) 1 0 1 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-x^2 + x^3 + x^4 + x^5)*s-(1+2*w)*(-x^2 - x^4 - x^5),?_⟩
  linear_combination (-x^2 + x^3 + x^4 + x^5)*hs - (-x^2 + x^3 + x^4 + x^5)*((2*x^5 + x^6 + 2*x^8) + (4*x^5 + 2*x^6 + 4*x^8)*w)*hw - (1+2*w)*(-1 + x + 2*x^2 - x^3 + 2*x^4 - x^7)*hx

set_option maxHeartbeats 2500000 in
private theorem row1020 :
    ¬ (3:R) ∣ expr x w 1 0 2 0 - expr x (-1-w) 1 0 2 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-x - x^2 + x^3 + x^4)*s-(1+2*w)*(-1 - x - x^2 - x^3 - x^4),?_⟩
  linear_combination (-x - x^2 + x^3 + x^4)*hs - (-x - x^2 + x^3 + x^4)*((x^4) + (2*x^4)*w)*hw - (1+2*w)*(2)*hx

set_option maxHeartbeats 2500000 in
private theorem row1021 :
    ¬ (3:R) ∣ expr x w 1 0 2 1 - expr x (-1-w) 1 0 2 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x + x^3 - x^4 - x^5)*s-(1+2*w)*(-1 + x^2 + x^5),?_⟩
  linear_combination (1 - x + x^3 - x^4 - x^5)*hs - (1 - x + x^3 - x^4 - x^5)*((x^4 + 2*x^5 + 2*x^7) + (2*x^4 + 4*x^5 + 4*x^7)*w)*hw - (1+2*w)*(3 - 4*x + x^3 - 2*x^4 + x^6)*hx

set_option maxHeartbeats 2500000 in
private theorem row1022 :
    ¬ (3:R) ∣ expr x w 1 0 2 2 - expr x (-1-w) 1 0 2 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(x^2 - x^3 - x^4 - x^5)*s-(1+2*w)*(-1 + 2*x^4 + x^5),?_⟩
  linear_combination (x^2 - x^3 - x^4 - x^5)*hs - (x^2 - x^3 - x^4 - x^5)*((x^4 + 4*x^5 + x^6 + 4*x^7 + 4*x^8 + 2*x^10) + (2*x^4 + 8*x^5 + 2*x^6 + 8*x^7 + 8*x^8 + 5*x^10)*w + (3*x^10)*w^2 + (2*x^10)*w^3)*hw - (1+2*w)*(2 - 2*x + x^2 - 2*x^3 - 4*x^4 + x^5 + 2*x^7 + x^9)*hx

set_option maxHeartbeats 2500000 in
private theorem row1100 :
    ¬ (3:R) ∣ expr x w 1 1 0 0 - expr x (-1-w) 1 1 0 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-x - x^3 - x^5)*s-(1+2*w)*0,?_⟩
  linear_combination (-x - x^3 - x^5)*hs - (-x - x^3 - x^5)*0*hw - (1+2*w)*(-1)*hx

set_option maxHeartbeats 2500000 in
private theorem row1101 :
    ¬ (3:R) ∣ expr x w 1 1 0 1 - expr x (-1-w) 1 1 0 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(x + x^2 + x^3 + x^5)*s-(1+2*w)*(-1),?_⟩
  linear_combination (x + x^2 + x^3 + x^5)*hs - (x + x^2 + x^3 + x^5)*((x^4) + (2*x^4)*w)*hw - (1+2*w)*(2 - x + x^2)*hx

set_option maxHeartbeats 2500000 in
private theorem row1102 :
    ¬ (3:R) ∣ expr x w 1 1 0 2 - expr x (-1-w) 1 1 0 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x + x^2 + x^3)*s-(1+2*w)*(-1 - x - x^2 - x^3 - x^4),?_⟩
  linear_combination (-1 - x + x^2 + x^3)*hs - (-1 - x + x^2 + x^3)*((2*x^4 + x^6 + 2*x^7) + (4*x^4 + 2*x^6 + 4*x^7)*w)*hw - (1+2*w)*(1 + 2*x^2 - x^4)*hx

set_option maxHeartbeats 2500000 in
private theorem row1110 :
    ¬ (3:R) ∣ expr x w 1 1 1 0 - expr x (-1-w) 1 1 1 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-x - x^4)*s-(1+2*w)*0,?_⟩
  linear_combination (-x - x^4)*hs - (-x - x^4)*((x^3) + (2*x^3)*w)*hw - (1+2*w)*(-1)*hx

set_option maxHeartbeats 2500000 in
private theorem row1111 :
    ¬ (3:R) ∣ expr x w 1 1 1 1 - expr x (-1-w) 1 1 1 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x^2 + x^3 - x^4)*s-(1+2*w)*(x + x^3),?_⟩
  linear_combination (1 - x^2 + x^3 - x^4)*hs - (1 - x^2 + x^3 - x^4)*((x^3 + x^4 + x^5 + 2*x^6) + (2*x^3 + 2*x^4 + 2*x^5 + 4*x^6)*w)*hw - (1+2*w)*(-2*x + 2*x^2 - 2*x^3 + x^4)*hx

set_option maxHeartbeats 2500000 in
private theorem row1112 :
    ¬ (3:R) ∣ expr x w 1 1 1 2 - expr x (-1-w) 1 1 1 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 + x^2 - x^3 - x^5)*s-(1+2*w)*(1 + 2*x^2 + 2*x^3 + 2*x^4 + 2*x^5),?_⟩
  linear_combination (1 + x^2 - x^3 - x^5)*hs - (1 + x^2 - x^3 - x^5)*((x^3 + 2*x^4 + 2*x^5 + 5*x^6 + 2*x^7 + 2*x^8 + 2*x^9) + (2*x^3 + 4*x^4 + 4*x^5 + 10*x^6 + 4*x^7 + 4*x^8 + 5*x^9)*w + (3*x^9)*w^2 + (2*x^9)*w^3)*hw - (1+2*w)*(-3 + 4*x - 5*x^2 - 2*x^4 + x^6 + x^8)*hx

set_option maxHeartbeats 2500000 in
private theorem row1120 :
    ¬ (3:R) ∣ expr x w 1 1 2 0 - expr x (-1-w) 1 1 2 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x^2 + x^4)*s-(1+2*w)*(-1 - x - 2*x^2 - x^3 - x^4),?_⟩
  linear_combination (-1 - x^2 + x^4)*hs - (-1 - x^2 + x^4)*((2*x^3 + x^4 + 2*x^5) + (4*x^3 + 2*x^4 + 4*x^5)*w)*hw - (1+2*w)*(1 + x + x^2 - x^3)*hx

set_option maxHeartbeats 2500000 in
private theorem row1121 :
    ¬ (3:R) ∣ expr x w 1 1 2 1 - expr x (-1-w) 1 1 2 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x - x^2 - x^3 - x^4 - x^5)*s-(1+2*w)*(1 + 2*x + 3*x^2 + 2*x^3 + x^4),?_⟩
  linear_combination (1 - x - x^2 - x^3 - x^4 - x^5)*hs - (1 - x - x^2 - x^3 - x^4 - x^5)*((2*x^3 + 2*x^4 + 4*x^5 + 4*x^6 + 2*x^7 + 2*x^8) + (4*x^3 + 4*x^4 + 8*x^5 + 8*x^6 + 4*x^7 + 5*x^8)*w + (3*x^8)*w^2 + (2*x^8)*w^3)*hw - (1+2*w)*(-3 - 3*x - 3*x^2 + x^4 + 2*x^5 + x^6 + x^7)*hx

set_option maxHeartbeats 2500000 in
private theorem row1122 :
    ¬ (3:R) ∣ expr x w 1 1 2 2 - expr x (-1-w) 1 1 2 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 + x - x^2 + x^3 - x^4 + x^5)*s-(1+2*w)*(2*x + x^2 + 4*x^3 + x^4 + 2*x^5),?_⟩
  linear_combination (1 + x - x^2 + x^3 - x^4 + x^5)*hs - (1 + x - x^2 + x^3 - x^4 + x^5)*((2*x^3 + 3*x^4 + 6*x^5 + 9*x^6 + 6*x^7 + 8*x^8 + 4*x^9 + 2*x^10 + x^11) + (4*x^3 + 6*x^4 + 12*x^5 + 18*x^6 + 12*x^7 + 18*x^8 + 10*x^9 + 5*x^10 + 5*x^11)*w + (6*x^8 + 6*x^9 + 3*x^10 + 9*x^11)*w^2 + (4*x^8 + 4*x^9 + 2*x^10 + 6*x^11)*w^3)*hw - (1+2*w)*(-4*x + 3*x^2 - 7*x^3 + 5*x^4 - 4*x^5 + 3*x^6 - 2*x^7 - x^9)*hx

set_option maxHeartbeats 2500000 in
private theorem row1200 :
    ¬ (3:R) ∣ expr x w 1 2 0 0 - expr x (-1-w) 1 2 0 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-x + x^2 - x^4 + x^5)*s-(1+2*w)*(-1 - x - x^2 - x^4 - x^5),?_⟩
  linear_combination (-x + x^2 - x^4 + x^5)*hs - (-x + x^2 - x^4 + x^5)*((x^2) + (2*x^2)*w)*hw - (1+2*w)*(2)*hx

set_option maxHeartbeats 2500000 in
private theorem row1201 :
    ¬ (3:R) ∣ expr x w 1 2 0 1 - expr x (-1-w) 1 2 0 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x^2 + x^3 - x^5)*s-(1+2*w)*(-x + x^4),?_⟩
  linear_combination (-1 - x^2 + x^3 - x^5)*hs - (-1 - x^2 + x^3 - x^5)*((x^2 + 2*x^4 + 2*x^5) + (2*x^2 + 4*x^4 + 4*x^5)*w)*hw - (1+2*w)*(-2 + 3*x - 2*x^2 - x^3 + x^4)*hx

set_option maxHeartbeats 2500000 in
private theorem row1202 :
    ¬ (3:R) ∣ expr x w 1 2 0 2 - expr x (-1-w) 1 2 0 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 + x^2 - x^3 + x^5)*s-(1+2*w)*(-1 + 2*x + x^3),?_⟩
  linear_combination (1 + x^2 - x^3 + x^5)*hs - (1 + x^2 - x^3 + x^5)*((x^2 + 4*x^4 + 4*x^5 + x^6 + 4*x^7 + 2*x^8) + (2*x^2 + 8*x^4 + 8*x^5 + 2*x^6 + 8*x^7 + 5*x^8)*w + (3*x^8)*w^2 + (2*x^8)*w^3)*hw - (1+2*w)*(3 - 7*x + 5*x^2 - x^3 - 2*x^4 + 3*x^5 - x^6 - x^7)*hx

set_option maxHeartbeats 2500000 in
private theorem row1210 :
    ¬ (3:R) ∣ expr x w 1 2 1 0 - expr x (-1-w) 1 2 1 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x - x^2 - x^3 + x^4)*s-(1+2*w)*(-1 - 2*x - 2*x^2 - 2*x^3 - x^4),?_⟩
  linear_combination (-1 - x - x^2 - x^3 + x^4)*hs - (-1 - x - x^2 - x^3 + x^4)*((x^2 + 2*x^3 + 2*x^4) + (2*x^2 + 4*x^3 + 4*x^4)*w)*hw - (1+2*w)*(1 + 2*x - x^2)*hx

set_option maxHeartbeats 2500000 in
private theorem row1211 :
    ¬ (3:R) ∣ expr x w 1 2 1 1 - expr x (-1-w) 1 2 1 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x - x^2 + x^3 + x^4)*s-(1+2*w)*(-2*x^2 - 2*x^3 - x^4),?_⟩
  linear_combination (1 - x - x^2 + x^3 + x^4)*hs - (1 - x - x^2 + x^3 + x^4)*((x^2 + 2*x^3 + 4*x^4 + 3*x^5 + 4*x^6 + 2*x^7) + (2*x^2 + 4*x^3 + 8*x^4 + 6*x^5 + 8*x^6 + 5*x^7)*w + (3*x^7)*w^2 + (2*x^7)*w^3)*hw - (1+2*w)*(x + 3*x^2 + x^3 - 2*x^4 - x^5)*hx

set_option maxHeartbeats 2500000 in
private theorem row1212 :
    ¬ (3:R) ∣ expr x w 1 2 1 2 - expr x (-1-w) 1 2 1 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x^2 + x^4 + x^5)*s-(1+2*w)*(1 + 3*x + x^2 - x^4 - x^5),?_⟩
  linear_combination (1 - x^2 + x^4 + x^5)*hs - (1 - x^2 + x^4 + x^5)*((x^2 + 2*x^3 + 6*x^4 + 6*x^5 + 9*x^6 + 8*x^7 + 4*x^8 + 4*x^9 + x^10) + (2*x^2 + 4*x^3 + 12*x^4 + 12*x^5 + 18*x^6 + 18*x^7 + 9*x^8 + 10*x^9 + 5*x^10)*w + (6*x^7 + 3*x^8 + 6*x^9 + 9*x^10)*w^2 + (4*x^7 + 2*x^8 + 4*x^9 + 6*x^10)*w^3)*hw - (1+2*w)*(-3 - 4*x + 4*x^2 + 3*x^3 + 2*x^4 - 2*x^6 - 2*x^7 - 2*x^8)*hx

set_option maxHeartbeats 2500000 in
private theorem row1220 :
    ¬ (3:R) ∣ expr x w 1 2 2 0 - expr x (-1-w) 1 2 2 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x^2 - x^3 + x^4)*s-(1+2*w)*(-1 - 2*x - 3*x^2 - 3*x^3 - 2*x^4 - x^5),?_⟩
  linear_combination (-1 - x^2 - x^3 + x^4)*hs - (-1 - x^2 - x^3 + x^4)*((x^2 + 4*x^3 + 5*x^4 + 4*x^5 + 2*x^6) + (2*x^2 + 8*x^3 + 10*x^4 + 8*x^5 + 5*x^6)*w + (3*x^6)*w^2 + (2*x^6)*w^3)*hw - (1+2*w)*(1 + 3*x + 2*x^2 - x^4)*hx

set_option maxHeartbeats 2500000 in
private theorem row1221 :
    ¬ (3:R) ∣ expr x w 1 2 2 1 - expr x (-1-w) 1 2 2 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 + x^2 + x^3 - x^4 - x^5)*s-(1+2*w)*(-3 - 3*x - 2*x^2 + x^3 + 3*x^4 + 2*x^5),?_⟩
  linear_combination (-1 + x^2 + x^3 - x^4 - x^5)*hs - (-1 + x^2 + x^3 - x^4 - x^5)*((x^2 + 4*x^3 + 7*x^4 + 8*x^5 + 10*x^6 + 6*x^7 + 4*x^8 + x^9) + (2*x^2 + 8*x^3 + 14*x^4 + 16*x^5 + 21*x^6 + 14*x^7 + 10*x^8 + 5*x^9)*w + (3*x^6 + 6*x^7 + 6*x^8 + 9*x^9)*w^2 + (2*x^6 + 4*x^7 + 4*x^8 + 6*x^9)*w^3)*hw - (1+2*w)*(7 - 2*x^2 - 6*x^3 - 3*x^4 + x^5 + 3*x^6 + 2*x^7)*hx

set_option maxHeartbeats 2500000 in
private theorem row1222 :
    ¬ (3:R) ∣ expr x w 1 2 2 2 - expr x (-1-w) 1 2 2 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 + x + x^3 - x^4 - x^5)*s-(1+2*w)*(-6 - 6*x - 7*x^2 - 4*x^3 - x^5),?_⟩
  linear_combination (-1 + x + x^3 - x^4 - x^5)*hs - (-1 + x + x^3 - x^4 - x^5)*((x^2 + 4*x^3 + 9*x^4 + 12*x^5 + 19*x^6 + 16*x^7 + 14*x^8 + 10*x^9 + 4*x^10 + 2*x^11) + (2*x^2 + 8*x^3 + 18*x^4 + 24*x^5 + 39*x^6 + 36*x^7 + 33*x^8 + 30*x^9 + 15*x^10 + 10*x^11 + 5*x^12)*w + (3*x^6 + 12*x^7 + 15*x^8 + 30*x^9 + 21*x^10 + 18*x^11 + 16*x^12)*w^2 + (2*x^6 + 8*x^7 + 10*x^8 + 20*x^9 + 14*x^10 + 12*x^11 + 14*x^12)*w^3 + (5*x^12)*w^4 + (2*x^12)*w^5)*hw - (1+2*w)*(16 + x + 4*x^2 - 8*x^3 - 8*x^4 - x^5 - x^6 + 6*x^7 + 3*x^8 + 3*x^9 - x^11)*hx

set_option maxHeartbeats 2500000 in
private theorem row2000 :
    ¬ (3:R) ∣ expr x w 2 0 0 0 - expr x (-1-w) 2 0 0 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1)*s-(1+2*w)*0,?_⟩
  linear_combination (-1)*hs - (-1)*0*hw - (1+2*w)*0*hx

set_option maxHeartbeats 2500000 in
private theorem row2001 :
    ¬ (3:R) ∣ expr x w 2 0 0 1 - expr x (-1-w) 2 0 0 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1)*s-(1+2*w)*0,?_⟩
  linear_combination (-1)*hs - (-1)*((-x^3) + (-2*x^3)*w)*hw - (1+2*w)*0*hx

set_option maxHeartbeats 2500000 in
private theorem row2002 :
    ¬ (3:R) ∣ expr x w 2 0 0 2 - expr x (-1-w) 2 0 0 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x + x^2 - x^4 + x^5)*s-(1+2*w)*(x + x^4),?_⟩
  linear_combination (-1 - x + x^2 - x^4 + x^5)*hs - (-1 - x + x^2 - x^4 + x^5)*((-2*x^3 - 2*x^6) + (-4*x^3 - 4*x^6)*w)*hw - (1+2*w)*(-2*x + x^2 + x^3 - 2*x^4 + x^5)*hx

set_option maxHeartbeats 2500000 in
private theorem row2010 :
    ¬ (3:R) ∣ expr x w 2 0 1 0 - expr x (-1-w) 2 0 1 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1)*s-(1+2*w)*0,?_⟩
  linear_combination (-1)*hs - (-1)*((-x^2) + (-2*x^2)*w)*hw - (1+2*w)*0*hx

set_option maxHeartbeats 2500000 in
private theorem row2011 :
    ¬ (3:R) ∣ expr x w 2 0 1 1 - expr x (-1-w) 2 0 1 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x - x^2 + x^3 + x^4)*s-(1+2*w)*(x + x^2),?_⟩
  linear_combination (-1 - x - x^2 + x^3 + x^4)*hs - (-1 - x - x^2 + x^3 + x^4)*((-x^2 - x^3 - 2*x^5) + (-2*x^2 - 2*x^3 - 4*x^5)*w)*hw - (1+2*w)*(-2*x + x^3)*hx

set_option maxHeartbeats 2500000 in
private theorem row2012 :
    ¬ (3:R) ∣ expr x w 2 0 1 2 - expr x (-1-w) 2 0 1 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(x + x^2 + x^3 - x^4)*s-(1+2*w)*(-x^2 - x^3 - x^5),?_⟩
  linear_combination (x + x^2 + x^3 - x^4)*hs - (x + x^2 + x^3 - x^4)*((-x^2 - 2*x^3 - 4*x^5 - 2*x^6 - 2*x^8) + (-2*x^2 - 4*x^3 - 8*x^5 - 4*x^6 - 5*x^8)*w + (-3*x^8)*w^2 + (-2*x^8)*w^3)*hw - (1+2*w)*(-1 + 3*x^2 - x^4 + 2*x^5 - x^6)*hx

set_option maxHeartbeats 2500000 in
private theorem row2020 :
    ¬ (3:R) ∣ expr x w 2 0 2 0 - expr x (-1-w) 2 0 2 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x^2 + x^3 - x^4 + x^5)*s-(1+2*w)*(x^2 + x^4),?_⟩
  linear_combination (1 - x^2 + x^3 - x^4 + x^5)*hs - (1 - x^2 + x^3 - x^4 + x^5)*((-2*x^2 - 2*x^4) + (-4*x^2 - 4*x^4)*w)*hw - (1+2*w)*(-2 + 2*x - 2*x^2 + x^3)*hx

set_option maxHeartbeats 2500000 in
private theorem row2021 :
    ¬ (3:R) ∣ expr x w 2 0 2 1 - expr x (-1-w) 2 0 2 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 + x - x^4 + x^5)*s-(1+2*w)*(-1 - x - x^2 - x^4 - x^5),?_⟩
  linear_combination (-1 + x - x^4 + x^5)*hs - (-1 + x - x^4 + x^5)*((-2*x^2 - x^3 - 2*x^4 - 4*x^5 - 2*x^7) + (-4*x^2 - 2*x^3 - 4*x^4 - 8*x^5 - 5*x^7)*w + (-3*x^7)*w^2 + (-2*x^7)*w^3)*hw - (1+2*w)*(3 - x + x^2 - 3*x^3 + 3*x^4 - 2*x^5 + x^6)*hx

set_option maxHeartbeats 2500000 in
private theorem row2022 :
    ¬ (3:R) ∣ expr x w 2 0 2 2 - expr x (-1-w) 2 0 2 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x^3 + x^4 - x^5)*s-(1+2*w)*(x^2 - x^3 + 2*x^5),?_⟩
  linear_combination (1 - x^3 + x^4 - x^5)*hs - (1 - x^3 + x^4 - x^5)*((-2*x^2 - 2*x^3 - 2*x^4 - 8*x^5 - 2*x^6 - 4*x^7 - 4*x^8 - x^10) + (-4*x^2 - 4*x^3 - 4*x^4 - 16*x^5 - 4*x^6 - 10*x^7 - 10*x^8 - 5*x^10)*w + (-6*x^7 - 6*x^8 - 9*x^10)*w^2 + (-4*x^7 - 4*x^8 - 6*x^10)*w^3)*hw - (1+2*w)*(-2 + 2*x - 3*x^2 + 7*x^3 - 4*x^4 - x^5 + 2*x^6 - 2*x^7)*hx

set_option maxHeartbeats 2500000 in
private theorem row2100 :
    ¬ (3:R) ∣ expr x w 2 1 0 0 - expr x (-1-w) 2 1 0 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1)*s-(1+2*w)*0,?_⟩
  linear_combination (-1)*hs - (-1)*((-x) + (-2*x)*w)*hw - (1+2*w)*0*hx

set_option maxHeartbeats 2500000 in
private theorem row2101 :
    ¬ (3:R) ∣ expr x w 2 1 0 1 - expr x (-1-w) 2 1 0 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x^2 + x^3 - x^4 + x^5)*s-(1+2*w)*(x^2 + x^4),?_⟩
  linear_combination (1 - x^2 + x^3 - x^4 + x^5)*hs - (1 - x^2 + x^3 - x^4 + x^5)*((-x - x^3 - 2*x^4) + (-2*x - 2*x^3 - 4*x^4)*w)*hw - (1+2*w)*(-2 + 2*x - 2*x^2 + x^3)*hx

set_option maxHeartbeats 2500000 in
private theorem row2102 :
    ¬ (3:R) ∣ expr x w 2 1 0 2 - expr x (-1-w) 2 1 0 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(x + x^2 + x^3 - x^4 - x^5)*s-(1+2*w)*(-x - x^2 - x^3 - x^4),?_⟩
  linear_combination (x + x^2 + x^3 - x^4 - x^5)*hs - (x + x^2 + x^3 - x^4 - x^5)*((-x - 2*x^3 - 4*x^4 - 2*x^6 - 2*x^7) + (-2*x - 4*x^3 - 8*x^4 - 4*x^6 - 5*x^7)*w + (-3*x^7)*w^2 + (-2*x^7)*w^3)*hw - (1+2*w)*(-1 + 3*x + 2*x^4 - x^5 - x^6)*hx

set_option maxHeartbeats 2500000 in
private theorem row2110 :
    ¬ (3:R) ∣ expr x w 2 1 1 0 - expr x (-1-w) 2 1 1 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 + x^2 - x^3 + x^4 - x^5)*s-(1+2*w)*(x^3 + x^5),?_⟩
  linear_combination (1 + x^2 - x^3 + x^4 - x^5)*hs - (1 + x^2 - x^3 + x^4 - x^5)*((-x - x^2 - 2*x^3) + (-2*x - 2*x^2 - 4*x^3)*w)*hw - (1+2*w)*(-2 + 2*x - x^2)*hx

set_option maxHeartbeats 2500000 in
private theorem row2111 :
    ¬ (3:R) ∣ expr x w 2 1 1 1 - expr x (-1-w) 2 1 1 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x + x^2 + x^3 - x^5)*s-(1+2*w)*(-1 - x^2 - x^3 - x^4),?_⟩
  linear_combination (1 - x + x^2 + x^3 - x^5)*hs - (1 - x + x^2 + x^3 - x^5)*((-x - x^2 - 3*x^3 - 2*x^4 - 2*x^5 - 2*x^6) + (-2*x - 2*x^2 - 6*x^3 - 4*x^4 - 4*x^5 - 5*x^6)*w + (-3*x^6)*w^2 + (-2*x^6)*w^3)*hw - (1+2*w)*(1 + x^2 + x^3 - x^5)*hx

set_option maxHeartbeats 2500000 in
private theorem row2112 :
    ¬ (3:R) ∣ expr x w 2 1 1 2 - expr x (-1-w) 2 1 1 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 + x + x^2 + x^4 + x^5)*s-(1+2*w)*(1 + x + x^2 + x^3),?_⟩
  linear_combination (-1 + x + x^2 + x^4 + x^5)*hs - (-1 + x + x^2 + x^4 + x^5)*((-x - x^2 - 4*x^3 - 4*x^4 - 4*x^5 - 6*x^6 - 2*x^7 - 2*x^8 - x^9) + (-2*x - 2*x^2 - 8*x^3 - 8*x^4 - 8*x^5 - 14*x^6 - 5*x^7 - 5*x^8 - 5*x^9)*w + (-6*x^6 - 3*x^7 - 3*x^8 - 9*x^9)*w^2 + (-4*x^6 - 2*x^7 - 2*x^8 - 6*x^9)*w^3)*hw - (1+2*w)*(-3 - x + 2*x^4 + 2*x^5 + x^6 + x^7)*hx

set_option maxHeartbeats 2500000 in
private theorem row2120 :
    ¬ (3:R) ∣ expr x w 2 1 2 0 - expr x (-1-w) 2 1 2 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-1 - x^2 + x^5)*s-(1+2*w)*(x + x^2 - x^5),?_⟩
  linear_combination (-1 - x^2 + x^5)*hs - (-1 - x^2 + x^5)*((-x - 2*x^2 - 4*x^3 - 2*x^4 - 2*x^5) + (-2*x - 4*x^2 - 8*x^3 - 4*x^4 - 5*x^5)*w + (-3*x^5)*w^2 + (-2*x^5)*w^3)*hw - (1+2*w)*(-3*x + x^2 + x^4)*hx

set_option maxHeartbeats 2500000 in
private theorem row2121 :
    ¬ (3:R) ∣ expr x w 2 1 2 1 - expr x (-1-w) 2 1 2 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(x + x^3 + x^4)*s-(1+2*w)*(-x^3 - x^4 - x^5),?_⟩
  linear_combination (x + x^3 + x^4)*hs - (x + x^3 + x^4)*((-x - 2*x^2 - 5*x^3 - 4*x^4 - 6*x^5 - 4*x^6 - 2*x^7 - x^8) + (-2*x - 4*x^2 - 10*x^3 - 8*x^4 - 13*x^5 - 10*x^6 - 5*x^7 - 5*x^8)*w + (-3*x^5 - 6*x^6 - 3*x^7 - 9*x^8)*w^2 + (-2*x^5 - 4*x^6 - 2*x^7 - 6*x^8)*w^3)*hw - (1+2*w)*(-1 + x^2 + 2*x^3 + 2*x^4 + x^5)*hx

set_option maxHeartbeats 2500000 in
private theorem row2122 :
    ¬ (3:R) ∣ expr x w 2 1 2 2 - expr x (-1-w) 2 1 2 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(x^5)*s-(1+2*w)*(-1 + x^3 + x^4),?_⟩
  linear_combination (x^5)*hs - (x^5)*((-x - 2*x^2 - 6*x^3 - 6*x^4 - 10*x^5 - 10*x^6 - 6*x^7 - 6*x^8 - 2*x^9 - x^10) + (-2*x - 4*x^2 - 12*x^3 - 12*x^4 - 21*x^5 - 24*x^6 - 15*x^7 - 20*x^8 - 10*x^9 - 5*x^10 - 5*x^11)*w + (-3*x^5 - 12*x^6 - 9*x^7 - 24*x^8 - 18*x^9 - 9*x^10 - 16*x^11)*w^2 + (-2*x^5 - 8*x^6 - 6*x^7 - 16*x^8 - 12*x^9 - 6*x^10 - 14*x^11)*w^3 + (-5*x^11)*w^4 + (-2*x^11)*w^5)*hw - (1+2*w)*(2 - 2*x - 3*x^3 + 2*x^5 + x^6 + 2*x^7 + x^9 - x^10)*hx

set_option maxHeartbeats 2500000 in
private theorem row2200 :
    ¬ (3:R) ∣ expr x w 2 2 0 0 - expr x (-1-w) 2 2 0 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(x + x^2 - x^3 - x^4)*s-(1+2*w)*(x^3 + x^4),?_⟩
  linear_combination (x + x^2 - x^3 - x^4)*hs - (x + x^2 - x^3 - x^4)*((-2*x - 2*x^2) + (-4*x - 4*x^2)*w)*hw - (1+2*w)*(-1)*hx

set_option maxHeartbeats 2500000 in
private theorem row2201 :
    ¬ (3:R) ∣ expr x w 2 2 0 1 - expr x (-1-w) 2 2 0 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x + x^2 - x^3 + x^4 - x^5)*s-(1+2*w)*(-2 - x^2 - x^3 - x^5),?_⟩
  linear_combination (1 - x + x^2 - x^3 + x^4 - x^5)*hs - (1 - x + x^2 - x^3 + x^4 - x^5)*((-2*x - 2*x^2 - x^3 - 4*x^4 - 2*x^5) + (-4*x - 4*x^2 - 2*x^3 - 8*x^4 - 5*x^5)*w + (-3*x^5)*w^2 + (-2*x^5)*w^3)*hw - (1+2*w)*(4 - 3*x + 2*x^2 - x^4)*hx

set_option maxHeartbeats 2500000 in
private theorem row2202 :
    ¬ (3:R) ∣ expr x w 2 2 0 2 - expr x (-1-w) 2 2 0 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(x - x^2 - x^3 + x^4 - x^5)*s-(1+2*w)*(-2 + x - x^2 + x^5),?_⟩
  linear_combination (x - x^2 - x^3 + x^4 - x^5)*hs - (x - x^2 - x^3 + x^4 - x^5)*((-2*x - 2*x^2 - 2*x^3 - 8*x^4 - 4*x^5 - 2*x^6 - 4*x^7 - x^8) + (-4*x - 4*x^2 - 4*x^3 - 16*x^4 - 10*x^5 - 4*x^6 - 10*x^7 - 5*x^8)*w + (-6*x^5 - 6*x^7 - 9*x^8)*w^2 + (-4*x^5 - 4*x^7 - 6*x^8)*w^3)*hw - (1+2*w)*(5 - 9*x + 8*x^2 - 2*x^3 - 4*x^4 + 3*x^5 - 2*x^6)*hx

set_option maxHeartbeats 2500000 in
private theorem row2210 :
    ¬ (3:R) ∣ expr x w 2 2 1 0 - expr x (-1-w) 2 2 1 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 + x + x^2 + x^3 - x^4 - x^5)*s-(1+2*w)*(-2 - 2*x - x^2 + x^4 + x^5),?_⟩
  linear_combination (1 + x + x^2 + x^3 - x^4 - x^5)*hs - (1 + x + x^2 + x^3 - x^4 - x^5)*((-2*x - 3*x^2 - 4*x^3 - 2*x^4) + (-4*x - 6*x^2 - 8*x^3 - 5*x^4)*w + (-3*x^4)*w^2 + (-2*x^4)*w^3)*hw - (1+2*w)*(4 + x - 2*x^2 - x^3)*hx

set_option maxHeartbeats 2500000 in
private theorem row2211 :
    ¬ (3:R) ∣ expr x w 2 2 1 1 - expr x (-1-w) 2 2 1 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(-x - x^2 - x^3 + x^5)*s-(1+2*w)*(2*x + 3*x^2 + 3*x^3 + 2*x^4),?_⟩
  linear_combination (-x - x^2 - x^3 + x^5)*hs - (-x - x^2 - x^3 + x^5)*((-2*x - 3*x^2 - 5*x^3 - 6*x^4 - 4*x^5 - 4*x^6 - x^7) + (-4*x - 6*x^2 - 10*x^3 - 13*x^4 - 9*x^5 - 10*x^6 - 5*x^7)*w + (-3*x^4 - 3*x^5 - 6*x^6 - 9*x^7)*w^2 + (-2*x^4 - 2*x^5 - 4*x^6 - 6*x^7)*w^3)*hw - (1+2*w)*(-1 - 4*x - 3*x^2 - x^3 + 2*x^5)*hx

set_option maxHeartbeats 2500000 in
private theorem row2212 :
    ¬ (3:R) ∣ expr x w 2 2 1 2 - expr x (-1-w) 2 2 1 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 + x + x^3 + x^4)*s-(1+2*w)*(-x^3 - x^4),?_⟩
  linear_combination (1 + x + x^3 + x^4)*hs - (1 + x + x^3 + x^4)*((-2*x - 3*x^2 - 6*x^3 - 10*x^4 - 8*x^5 - 10*x^6 - 6*x^7 - 3*x^8 - 2*x^9) + (-4*x - 6*x^2 - 12*x^3 - 21*x^4 - 18*x^5 - 24*x^6 - 20*x^7 - 10*x^8 - 10*x^9 - 5*x^10)*w + (-3*x^4 - 6*x^5 - 12*x^6 - 24*x^7 - 12*x^8 - 18*x^9 - 16*x^10)*w^2 + (-2*x^4 - 4*x^5 - 8*x^6 - 16*x^7 - 8*x^8 - 12*x^9 - 14*x^10)*w^3 + (-5*x^10)*w^4 + (-2*x^10)*w^5)*hw - (1+2*w)*(-2 + x + 2*x^2 + 4*x^3 + 4*x^4 + x^5 + 2*x^6 - x^8)*hx

set_option maxHeartbeats 2500000 in
private theorem row2220 :
    ¬ (3:R) ∣ expr x w 2 2 2 0 - expr x (-1-w) 2 2 2 0 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x + x^2 + x^4 + x^5)*s-(1+2*w)*(1 + 2*x + x^2 + x^3 - x^4),?_⟩
  linear_combination (1 - x + x^2 + x^4 + x^5)*hs - (1 - x + x^2 + x^4 + x^5)*((-2*x - 4*x^2 - 8*x^3 - 6*x^4 - 4*x^5 - x^6) + (-4*x - 8*x^2 - 16*x^3 - 14*x^4 - 10*x^5 - 5*x^6)*w + (-6*x^4 - 6*x^5 - 9*x^6)*w^2 + (-4*x^4 - 4*x^5 - 6*x^6)*w^3)*hw - (1+2*w)*(-5 + 2*x^2 + 3*x^3 + 2*x^4)*hx

set_option maxHeartbeats 2500000 in
private theorem row2221 :
    ¬ (3:R) ∣ expr x w 2 2 2 1 - expr x (-1-w) 2 2 2 1 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x - x^2 - x^3 - x^4 + x^5)*s-(1+2*w)*(-3 + 2*x^2 + 5*x^3 + 5*x^4 + 2*x^5),?_⟩
  linear_combination (1 - x - x^2 - x^3 - x^4 + x^5)*hs - (1 - x - x^2 - x^3 - x^4 + x^5)*((-2*x - 4*x^2 - 9*x^3 - 10*x^4 - 10*x^5 - 9*x^6 - 4*x^7 - 2*x^8) + (-4*x - 8*x^2 - 18*x^3 - 22*x^4 - 23*x^5 - 25*x^6 - 15*x^7 - 10*x^8 - 5*x^9)*w + (-6*x^4 - 9*x^5 - 21*x^6 - 21*x^7 - 18*x^8 - 16*x^9)*w^2 + (-4*x^4 - 6*x^5 - 14*x^6 - 14*x^7 - 12*x^8 - 14*x^9)*w^3 + (-5*x^9)*w^4 + (-2*x^9)*w^5)*hw - (1+2*w)*(7 - 6*x - 5*x^2 - 7*x^3 - 3*x^4 + 2*x^5 + x^6 + 2*x^7 - x^8)*hx

set_option maxHeartbeats 2500000 in
private theorem row2222 :
    ¬ (3:R) ∣ expr x w 2 2 2 2 - expr x (-1-w) 2 2 2 2 := by
  rintro ⟨s,hs⟩
  unfold expr at hs
  apply hn
  refine ⟨(1 - x^2 + x^3 - x^4 - x^5)*s-(1+2*w)*(-2 - 4*x - 4*x^2 - 6*x^3 - 3*x^4 - 2*x^5),?_⟩
  linear_combination (1 - x^2 + x^3 - x^4 - x^5)*hs - (1 - x^2 + x^3 - x^4 - x^5)*((-2*x - 4*x^2 - 10*x^3 - 14*x^4 - 16*x^5 - 19*x^6 - 12*x^7 - 9*x^8 - 4*x^9 - x^10) + (-4*x - 8*x^2 - 20*x^3 - 30*x^4 - 36*x^5 - 49*x^6 - 40*x^7 - 35*x^8 - 30*x^9 - 15*x^10 - 10*x^11 - 6*x^12)*w + (-6*x^4 - 12*x^5 - 33*x^6 - 48*x^7 - 51*x^8 - 68*x^9 - 41*x^10 - 32*x^11 - 22*x^12)*w^2 + (-4*x^4 - 8*x^5 - 22*x^6 - 32*x^7 - 34*x^8 - 52*x^9 - 34*x^10 - 28*x^11 - 28*x^12)*w^3 + (-10*x^9 - 10*x^10 - 10*x^11 - 20*x^12)*w^4 + (-4*x^9 - 4*x^10 - 4*x^11 - 8*x^12)*w^5)*hw - (1+2*w)*(4 + 8*x + 2*x^2 + 7*x^3 - 5*x^4 - 4*x^5 - 7*x^6 - 3*x^7 + 2*x^10 + x^11)*hx

set_option maxHeartbeats 1600000 in
theorem distinguish (i j k l : Fin 3)
    (h : (3:R) ∣ expr x w i.val j.val k.val l.val - expr x (-1-w) i.val j.val k.val l.val) :
    i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact (row0001 x w hx hw hn h).elim
  · exact (row0002 x w hx hw hn h).elim
  · exact (row0010 x w hx hw hn h).elim
  · exact (row0011 x w hx hw hn h).elim
  · exact (row0012 x w hx hw hn h).elim
  · exact (row0020 x w hx hw hn h).elim
  · exact (row0021 x w hx hw hn h).elim
  · exact (row0022 x w hx hw hn h).elim
  · exact (row0100 x w hx hw hn h).elim
  · exact (row0101 x w hx hw hn h).elim
  · exact (row0102 x w hx hw hn h).elim
  · exact (row0110 x w hx hw hn h).elim
  · exact (row0111 x w hx hw hn h).elim
  · exact (row0112 x w hx hw hn h).elim
  · exact (row0120 x w hx hw hn h).elim
  · exact (row0121 x w hx hw hn h).elim
  · exact (row0122 x w hx hw hn h).elim
  · exact (row0200 x w hx hw hn h).elim
  · exact (row0201 x w hx hw hn h).elim
  · exact (row0202 x w hx hw hn h).elim
  · exact (row0210 x w hx hw hn h).elim
  · exact (row0211 x w hx hw hn h).elim
  · exact (row0212 x w hx hw hn h).elim
  · exact (row0220 x w hx hw hn h).elim
  · exact (row0221 x w hx hw hn h).elim
  · exact (row0222 x w hx hw hn h).elim
  · exact (row1000 x w hx hw hn h).elim
  · exact (row1001 x w hx hw hn h).elim
  · exact (row1002 x w hx hw hn h).elim
  · exact (row1010 x w hx hw hn h).elim
  · exact (row1011 x w hx hw hn h).elim
  · exact (row1012 x w hx hw hn h).elim
  · exact (row1020 x w hx hw hn h).elim
  · exact (row1021 x w hx hw hn h).elim
  · exact (row1022 x w hx hw hn h).elim
  · exact (row1100 x w hx hw hn h).elim
  · exact (row1101 x w hx hw hn h).elim
  · exact (row1102 x w hx hw hn h).elim
  · exact (row1110 x w hx hw hn h).elim
  · exact (row1111 x w hx hw hn h).elim
  · exact (row1112 x w hx hw hn h).elim
  · exact (row1120 x w hx hw hn h).elim
  · exact (row1121 x w hx hw hn h).elim
  · exact (row1122 x w hx hw hn h).elim
  · exact (row1200 x w hx hw hn h).elim
  · exact (row1201 x w hx hw hn h).elim
  · exact (row1202 x w hx hw hn h).elim
  · exact (row1210 x w hx hw hn h).elim
  · exact (row1211 x w hx hw hn h).elim
  · exact (row1212 x w hx hw hn h).elim
  · exact (row1220 x w hx hw hn h).elim
  · exact (row1221 x w hx hw hn h).elim
  · exact (row1222 x w hx hw hn h).elim
  · exact (row2000 x w hx hw hn h).elim
  · exact (row2001 x w hx hw hn h).elim
  · exact (row2002 x w hx hw hn h).elim
  · exact (row2010 x w hx hw hn h).elim
  · exact (row2011 x w hx hw hn h).elim
  · exact (row2012 x w hx hw hn h).elim
  · exact (row2020 x w hx hw hn h).elim
  · exact (row2021 x w hx hw hn h).elim
  · exact (row2022 x w hx hw hn h).elim
  · exact (row2100 x w hx hw hn h).elim
  · exact (row2101 x w hx hw hn h).elim
  · exact (row2102 x w hx hw hn h).elim
  · exact (row2110 x w hx hw hn h).elim
  · exact (row2111 x w hx hw hn h).elim
  · exact (row2112 x w hx hw hn h).elim
  · exact (row2120 x w hx hw hn h).elim
  · exact (row2121 x w hx hw hn h).elim
  · exact (row2122 x w hx hw hn h).elim
  · exact (row2200 x w hx hw hn h).elim
  · exact (row2201 x w hx hw hn h).elim
  · exact (row2202 x w hx hw hn h).elim
  · exact (row2210 x w hx hw hn h).elim
  · exact (row2211 x w hx hw hn h).elim
  · exact (row2212 x w hx hw hn h).elim
  · exact (row2220 x w hx hw hn h).elim
  · exact (row2221 x w hx hw hn h).elim
  · exact (row2222 x w hx hw hn h).elim

end CyclotomicForms.Section6.TwentyOneData
