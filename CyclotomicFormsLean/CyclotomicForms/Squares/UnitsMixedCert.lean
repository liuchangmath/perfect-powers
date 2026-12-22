import CyclotomicForms.Squares.UnitsMixedMarks

/-! Explicit polynomial identities for the two places above two at conductor 17. -/

namespace CyclotomicForms.Squares.Units
open SquareDescent

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
variable {R : Type*} [CommRing R]

theorem sq151 (t : R) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0) :
    SquareAt (qMinus t) (ref151 t) := by
  refine ⟨t^3 + t, 13*t^7 - 45*t^6 - 109*t^5 + 134*t^4 + 175*t^3 - 106*t^2 - 63*t + 10, ?_⟩
  simp only [ref151,qMinus,qPlus]
  linear_combination (-13*t^13 + 32*t^12 + 219*t^11 - 172*t^10 - 1202*t^9 + 126*t^8 + 2843*t^7 + 377*t^6 - 2942*t^5 - 169*t^4 + 1150*t^3 - 581*t^2 + 119*t - 10)*ht

theorem sq151x (t : R) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0) :
    SquareAt (qPlus t) (ref151 t*((1+2*alpha17 t)*(1+2*beta17 t))) := by
  refine ⟨t^2 + t, -8*t^7 - 12*t^6 + 45*t^5 + 68*t^4 - 57*t^3 - 94*t^2 - 8*t + 5, ?_⟩
  simp only [ref151,alpha17,beta17,qPlus]
  linear_combination (12*t^13 + 36*t^12 - 85*t^11 - 341*t^10 + 118*t^9 + 1173*t^8 + 355*t^7 - 1796*t^6 - 1111*t^5 + 1219*t^4 + 1058*t^3 - 252*t^2 - 388*t - 80)*ht

theorem certV1 (t : R) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0)
    (hn : ¬IsUnit (qMinus t)) :
    Witness (qMinus t) (qPlus t * ref149 t) (eFirst t) := by
  refine Witness.of_data (l := t^3 + t + 1) (j := t^3 + t^2) (h := t^2 + 1) hn
    ⟨3*t^7 - 5*t^6 - 14*t^5 + 26*t^4 + 26*t^3 - 24*t^2 - 10*t + 3, ?_⟩
    ⟨-150*t^7 - 76*t^6 + 396*t^5 - 235*t^4 - 513*t^3 + 382*t^2 + 172*t - 64, ?_⟩
    ⟨-t^7 + 4*t^6 + 10*t^5 - 7*t^4 - 9*t^3 + 8*t^2 - 3, ?_⟩
  · simp only [qMinus,qPlus]
    linear_combination (-3*t^6 + 5*t^5 + 11*t^4 - 18*t^3 - 26*t^2 + 14*t - 3)*ht
  · simp only [qMinus,qPlus,ref149]
    linear_combination (150*t^13 + 226*t^12 - 1070*t^11 - 1441*t^10 + 3172*t^9 + 2838*t^8 - 6673*t^7 - 2040*t^6 + 9112*t^5 + 314*t^4 - 4311*t^3 + 2393*t^2 - 578*t + 63)*ht
  · simp only [qMinus,qPlus,eFirst]
    linear_combination (t^6 - 4*t^5 - 9*t^4 + 2*t^3 + 6*t^2 - 8*t + 2)*ht

theorem certK1 (t : R) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0)
    (hn : ¬IsUnit (qMinus t)) :
    Witness (qMinus t) ((4*(alpha17 t)^2-1)*((alpha17 t)^2-(beta17 t)^2)) (kFirst t) := by
  refine Witness.of_data (l := t + 1) (j := t^3) (h := t^3 + t^2 + t) hn
    ⟨-t^7 - t^6 + 5*t^5 + 8*t^4 + t^3 - 4*t^2 - 3*t - 1, ?_⟩
    ⟨-676*t^7 + 667*t^6 + 3438*t^5 - 2819*t^4 - 4806*t^3 + 2741*t^2 + 1566*t - 358, ?_⟩
    ⟨-5*t^7 + 7*t^6 + 28*t^5 - 25*t^4 - 40*t^3 + 23*t^2 + 13*t - 3, ?_⟩
  · simp only [qMinus,qPlus]
    linear_combination (t^6 + t^5 - 4*t^4 - 8*t^3 - 4*t^2 - t)*ht
  · simp only [qMinus,qPlus,alpha17,beta17]
    linear_combination (-8*t^19 + 4*t^18 + 132*t^17 - 48*t^16 - 916*t^15 + 208*t^14 + 4132*t^13 - 315*t^12 - 15125*t^11 - 1576*t^10 + 42777*t^9 + 10700*t^8 - 78996*t^7 - 20293*t^6 + 79198*t^5 + 5913*t^4 - 33312*t^3 + 16939*t^2 - 3714*t + 358)*ht
  · simp only [qMinus,qPlus,kFirst]
    linear_combination (5*t^6 - 7*t^5 - 23*t^4 + 13*t^3 + 34*t^2 - 16*t + 3)*ht

theorem sq53 (t : R) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0) :
    SquareAt (qPlus t) (ref53 t) := by
  refine ⟨t^3, -14*t^7 + 8*t^6 + 80*t^5 - 43*t^4 - 114*t^3 + 41*t^2 + 40*t - 8, ?_⟩
  simp only [ref53,qPlus]
  linear_combination (14*t^13 + 6*t^12 - 158*t^11 - 81*t^10 + 689*t^9 + 388*t^8 - 1473*t^7 - 867*t^6 + 1639*t^5 + 996*t^4 - 908*t^3 - 570*t^2 + 196*t + 129)*ht

theorem sq53x (t : R) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0) :
    SquareAt (qMinus t) (ref53 t*((1+2*alpha17 t)*(1+2*beta17 t))) := by
  refine ⟨t^3 + t^2 + t, 19*t^7 + 9*t^6 - 102*t^5 - 84*t^4 + 77*t^3 + 67*t^2 - 4*t - 7, ?_⟩
  simp only [ref53,alpha17,beta17,qMinus,qPlus]
  linear_combination (-11*t^13 - 8*t^12 + 128*t^11 + 173*t^10 - 427*t^9 - 839*t^8 + 349*t^7 + 1273*t^6 + 142*t^5 - 423*t^4 + 233*t^3 + 59*t^2 - 52*t + 6)*ht

theorem certV2 (t : R) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0)
    (hn : ¬IsUnit (qPlus t)) :
    Witness (qPlus t) (qMinus t * ref247 t) (eSecond t) := by
  refine Witness.of_data (l := t^3 + t + 1) (j := t^3 + 1) (h := t^3 + t^2 + t) hn
    ⟨5*t^7 - t^6 - 27*t^5 + 6*t^4 + 33*t^3 - 2*t, ?_⟩
    ⟨108*t^7 - 137*t^6 - 646*t^5 + 756*t^4 + 994*t^3 - 899*t^2 - 442*t + 105, ?_⟩
    ⟨4*t^7 - 2*t^6 - 23*t^5 + 12*t^4 + 33*t^3 - 12*t^2 - 10*t + 2, ?_⟩
  · simp only [qPlus]
    linear_combination (5*t^6 - t^5 - 22*t^4 + 22*t^2 + 5*t - 1)*ht
  · simp only [qMinus,qPlus,ref247]
    linear_combination (-108*t^13 + 29*t^12 + 1323*t^11 - 147*t^10 - 6450*t^9 - 125*t^8 + 15898*t^7 + 2023*t^6 - 21043*t^5 - 4849*t^4 + 14367*t^3 + 4831*t^2 - 3950*t - 1664)*ht
  · simp only [qPlus,eSecond]
    linear_combination (4*t^6 - 2*t^5 - 19*t^4 + 6*t^3 + 24*t^2 - 3*t - 8)*ht

theorem certK2 (t : R) (ht : t^8 + t^7 - 7*t^6 - 6*t^5 + 15*t^4 + 10*t^3 - 10*t^2 - 4*t + 1 = 0)
    (hn : ¬IsUnit (qPlus t)) :
    Witness (qPlus t) ((4*(alpha17 t)^2-1)*((alpha17 t)^2-(beta17 t)^2)) (kSecond t) := by
  refine Witness.of_data (l := t^3 + t^2 + 1) (j := t^3 + t^2 + t) (h := t^3 + t^2) hn
    ⟨t^7 + t^6 - 5*t^5 - 4*t^4 + 6*t^3 + 6*t^2 + 3*t - 1, ?_⟩
    ⟨-12*t^7 - 65*t^6 + 50*t^5 + 361*t^4 - 18*t^3 - 471*t^2 - 132*t + 40, ?_⟩
    ⟨4*t^7 - t^6 - 21*t^5 + 6*t^4 + 25*t^3 - 2*t, ?_⟩
  · simp only [qPlus]
    linear_combination (t^6 + t^5 - 4*t^4 - 4*t^3 + 3*t^2 + 5*t + 3)*ht
  · simp only [qPlus,alpha17,beta17]
    linear_combination (-8*t^19 + 4*t^18 + 132*t^17 - 48*t^16 - 916*t^15 + 208*t^14 + 3468*t^13 - 247*t^12 - 7685*t^11 - 1044*t^10 + 9493*t^9 + 4440*t^8 - 4286*t^7 - 6593*t^6 - 3716*t^5 + 3831*t^4 + 5484*t^3 + 3*t^2 - 2048*t - 640)*ht
  · simp only [qPlus,kSecond]
    linear_combination (4*t^6 - t^5 - 17*t^4 + t^3 + 17*t^2 + 4*t - 1)*ht

end CyclotomicForms.Squares.Units
