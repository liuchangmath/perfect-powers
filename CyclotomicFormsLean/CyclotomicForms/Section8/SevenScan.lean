import CyclotomicForms.Section8.SevenReconstruct
import CyclotomicForms.Section8.SevenBases
import CyclotomicForms.Section8.SevenRational

/-! Exhaustion of all bases and six slopes at each prime power. -/
namespace CyclotomicForms.Section8

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan11 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 11) (hy : |y| < x)
    (hx : x < 330000) (hl : 29 ≤ |z|) (hu : |z|^11 < 7*(330000:ℤ)^6) : False := by
  have hz := bases11 hs hl (by
    by_contra! hb
    have hn : (1222:ℤ)^11 ≤ |z|^11 := pow_le_pow_left₀ (by decide) (by omega) _
    exact (by decide : ¬ (1222:ℤ)^11 < 7 * 330000^6) (hn.trans_lt hu))
  rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact base_certificate (ℓ := 29) (k := 1) (u := 3440828276081012) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 43) (k := 1) (u := 405811581574712258) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 71) (k := 1) (u := 161085915851452474029) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 113) (k := 1) (u := 1025757203890860137383) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 127) (k := 1) (u := 80631406887911922924253) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 197) (k := 1) (u := 1968789358108431825434342) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 211) (k := 1) (u := 3217547347478427822741850) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 239) (k := 1) (u := 74072042350159403205328326) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 281) (k := 1) (u := 400574308476466067879032226) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 337) (k := 1) (u := 5677190978076865856858832826) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 379) (k := 1) (u := 2881309264593359158145005566) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 421) (k := 1) (u := 67486281191366758991368410066) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 449) (k := 1) (u := 103356774104288064605731803582) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 463) (k := 1) (u := 46567906643642455120117188260) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 491) (k := 1) (u := 58462040530545157523268732195) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 547) (k := 1) (u := 1176929697939308158682475605466) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 617) (k := 1) (u := 2937628022268232424987318905440) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 631) (k := 1) (u := 1664271291853769616253569273255) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 659) (k := 1) (u := 7061061813713687078564289191825) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 673) (k := 1) (u := 1945323699100864869417943387910) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 701) (k := 1) (u := 11974650181571763748675038071736) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 743) (k := 1) (u := 7091829982395578253030014097799) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 757) (k := 1) (u := 12889481422917532440227323419587) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 827) (k := 1) (u := 79417910324269203427513604607393) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 29) (k := 2) (u := 48292266116286025880113095883420) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 883) (k := 1) (u := 226495101183893965365873537867426) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 911) (k := 1) (u := 206742028628948300942464993481240) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 953) (k := 1) (u := 32049896316368953059788767042809) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 967) (k := 1) (u := 121862989631730608417334451004370) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1009) (k := 1) (u := 69204797094581245884985897769391) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1051) (k := 1) (u := 681656191793449771196423988833625) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1093) (k := 1) (u := 732144331823004265748582407670884) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1163) (k := 1) (u := 4642017558871118194021564407917206) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan13 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 13) (hy : |y| < x)
    (hx : x < 330000) (hl : 29 ≤ |z|) (hu : |z|^13 < 7*(330000:ℤ)^6) : False := by
  have hz := bases13 hs hl (by
    by_contra! hb
    have hn : (410:ℤ)^13 ≤ |z|^13 := pow_le_pow_left₀ (by decide) (by omega) _
    exact (by decide : ¬ (410:ℤ)^13 < 7 * 330000^6) (hn.trans_lt hu))
  rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact base_certificate (ℓ := 29) (k := 1) (u := 369456121247255882) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 43) (k := 1) (u := 360971782496409122574) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 71) (k := 1) (u := 200775235477488411129257) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 113) (k := 1) (u := 270505954098370040227749107) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 127) (k := 1) (u := 337493393001229173639199835) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 197) (k := 1) (u := 30265800902839254582568423827) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 211) (k := 1) (u := 907062929595861797263068057797) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 239) (k := 1) (u := 6658263739791806358502205330194) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 281) (k := 1) (u := 22072304894353257239261825155016) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 337) (k := 1) (u := 111439386990478414507542709834552) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 379) (k := 1) (u := 1850714971807158530790778212451790) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan17 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 17) (hy : |y| < x)
    (hx : x < 330000) (hl : 29 ≤ |z|) (hu : |z|^17 < 7*(330000:ℤ)^6) : False := by
  have hz := bases17 hs hl (by
    by_contra! hb
    have hn : (100:ℤ)^17 ≤ |z|^17 := pow_le_pow_left₀ (by decide) (by omega) _
    exact (by decide : ¬ (100:ℤ)^17 < 7 * 330000^6) (hn.trans_lt hu))
  rcases hz with hz | hz | hz
  · exact base_certificate (ℓ := 29) (k := 1) (u := 4673932221411736674991351) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 43) (k := 1) (u := 2051776115249017358486218388) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 71) (k := 1) (u := 13808828995482927481024615363459) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan19 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 19) (hy : |y| < x)
    (hx : x < 330000) (hl : 29 ≤ |z|) (hu : |z|^19 < 7*(330000:ℤ)^6) : False := by
  have hz := bases19 hs hl (by
    by_contra! hb
    have hn : (62:ℤ)^19 ≤ |z|^19 := pow_le_pow_left₀ (by decide) (by omega) _
    exact (by decide : ¬ (62:ℤ)^19 < 7 * 330000^6) (hn.trans_lt hu))
  rcases hz with hz | hz
  · exact base_certificate (ℓ := 29) (k := 1) (u := 3263133266013214565237302292) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 43) (k := 1) (u := 2833514073380971466458431074314) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan23 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 23) (hy : |y| < x)
    (hx : x < 330000) (hl : 29 ≤ |z|) (hu : |z|^23 < 7*(330000:ℤ)^6) : False := by
  have hz := bases23 hs hl (by
    by_contra! hb
    have hn : (30:ℤ)^23 ≤ |z|^23 := pow_le_pow_left₀ (by decide) (by omega) _
    exact (by decide : ¬ (30:ℤ)^23 < 7 * 330000^6) (hn.trans_lt hu))
  · exact base_certificate (ℓ := 29) (k := 1) (u := 2727636159891785469788207258273758) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)


theorem seven_large_prime {q ε : ℕ} {x y z : ℤ}
    (hs : IsSolution 7 x y z ε q) (hp : q.Prime) (hq : 11 ≤ q) :
    IsTrivialSolution x y z ε q := by
  apply hs.trivial_of_abs_eq
  by_contra hn
  obtain ⟨hu,hb⟩ := seven_rational_box (by omega) hs hn
  obtain ⟨X,Y,h,_,he,_,hy,_⟩ := hs.normalization hn
  have hl := seven_base hs hn
  have hf : 0 < F 7 x y := lt_trans (by decide : (0:ℤ) < 7) (hs.index_lt_F (by decide) hn)
  have hv : F 7 x y < (7:ℤ) * (max |x| |y|)^6 := (hs.size_bounds hn).2
  rw [← abs_of_pos hf, hs.heq, abs_mul, abs_pow, abs_pow] at hv
  have hz : |z|^q < 7 * (330000:ℤ)^6 := calc
    _ ≤ |(7:ℤ)|^ε * |z|^q := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    _ < 7 * (max |x| |y|)^6 := hv
    _ ≤ 7 * (330000:ℤ)^6 := by gcongr
  rw [← he] at hb
  have hh : q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 := by
    interval_cases q <;> first | exact absurd hp (by decide) | decide
  rcases hh with rfl|rfl|rfl|rfl|rfl
  · exact scan11 h hy hb hl hz
  · exact scan13 h hy hb hl hz
  · exact scan17 h hy hb hl hz
  · exact scan19 h hy hb hl hz
  · exact scan23 h hy hb hl hz

end CyclotomicForms.Section8
