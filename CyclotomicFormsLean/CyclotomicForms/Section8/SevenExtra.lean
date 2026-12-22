import CyclotomicForms.Section8.SevenScan

/-! Composite exponents in the height interval, with no primality assumption. -/
namespace CyclotomicForms.Section8

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2500000 in
theorem bases12 {q ε : ℕ} {x y z : ℤ} (hs : IsSolution 7 x y z ε q)
    (hl : 29 ≤ |z|) (hu : |z| ≤ 675) :
    |z| = 29 ∨ |z| = 43 ∨ |z| = 71 ∨ |z| = 113 ∨ |z| = 127 ∨ |z| = 197 ∨ |z| = 211 ∨ |z| = 239 ∨ |z| = 281 ∨ |z| = 337 ∨ |z| = 379 ∨ |z| = 421 ∨ |z| = 449 ∨ |z| = 463 ∨ |z| = 491 ∨ |z| = 547 ∨ |z| = 617 ∨ |z| = 631 ∨ |z| = 659 ∨ |z| = 673 := by
  have hnd (l : ℕ) (hp : l.Prime) (hn : ¬ l ≡ 1 [MOD 14]) : ¬ l ∣ z.natAbs := by
    intro hd
    apply hn
    apply hs.prime_factor_modEq_one hp
    rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have h3 := hnd 3 (by decide) (by decide)
  have h5 := hnd 5 (by decide) (by decide)
  have h11 := hnd 11 (by decide) (by decide)
  have h13 := hnd 13 (by decide) (by decide)
  have h17 := hnd 17 (by decide) (by decide)
  have h19 := hnd 19 (by decide) (by decide)
  have h23 := hnd 23 (by decide) (by decide)
  have h31 := hnd 31 (by decide) (by decide)
  have hm : z.natAbs % 14 = 1 := hs.natAbs_modEq_one
  let i := z.natAbs / 14
  have hi : z.natAbs = 14 * i + 1 := by dsimp [i]; omega
  rw [← Int.natCast_natAbs] at hl hu ⊢
  have hlo : 2 ≤ i := by omega
  have hhi : i ≤ 48 := by omega
  rw [hi] at h3 h5 h11 h13 h17 h19 h23 h31 ⊢
  revert h3 h5 h11 h13 h17 h19 h23 h31
  interval_cases i <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan12 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 12) (hy : |y| < x)
    (hx : x < 330000) (hl : 29 ≤ |z|) (hu : |z|^12 < 7*(330000:ℤ)^6) : False := by
  have hz := bases12 hs hl (by
    by_contra! hb
    have hn : (676:ℤ)^12 ≤ |z|^12 := pow_le_pow_left₀ (by decide) (by omega) _
    exact (by decide : ¬ (676:ℤ)^12 < 7 * 330000^6) (hn.trans_lt hu))
  rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact base_certificate (ℓ := 29) (k := 1) (u := 15641338041786841) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 43) (k := 1) (u := 1335105321045934965) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 71) (k := 1) (u := 3859042589798677518365) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 113) (k := 1) (u := 1765521886485462452722485) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 127) (k := 1) (u := 2991752193034652471832136) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 197) (k := 1) (u := 2932964564245394219490514699) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 211) (k := 1) (u := 3730809642269557859908015761) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 239) (k := 1) (u := 23764042265068254235413854483) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 281) (k := 1) (u := 16788467316716045383654138765) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 337) (k := 1) (u := 2011254758504222812441880148421) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 379) (k := 1) (u := 6167595495705684665469642425180) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 421) (k := 1) (u := 19802518885034294274510518744494) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 449) (k := 1) (u := 28363317581656859643848673376443) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 463) (k := 1) (u := 57057718401699647616355226059924) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 491) (k := 1) (u := 58436469693606189618559090532281) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 547) (k := 1) (u := 170396387803187894689518324208053) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 617) (k := 1) (u := 2745847868795645439619888367199788) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 631) (k := 1) (u := 1700202131505004039335659856468194) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 659) (k := 1) (u := 5412538781552552130944951235788354) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 673) (k := 1) (u := 8019570032389495243956516438248535) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2500000 in
theorem bases14 {q ε : ℕ} {x y z : ℤ} (hs : IsSolution 7 x y z ε q)
    (hl : 29 ≤ |z|) (hu : |z| ≤ 266) :
    |z| = 29 ∨ |z| = 43 ∨ |z| = 71 ∨ |z| = 113 ∨ |z| = 127 ∨ |z| = 197 ∨ |z| = 211 ∨ |z| = 239 := by
  have hnd (l : ℕ) (hp : l.Prime) (hn : ¬ l ≡ 1 [MOD 14]) : ¬ l ∣ z.natAbs := by
    intro hd
    apply hn
    apply hs.prime_factor_modEq_one hp
    rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have h3 := hnd 3 (by decide) (by decide)
  have h5 := hnd 5 (by decide) (by decide)
  have h11 := hnd 11 (by decide) (by decide)
  have h13 := hnd 13 (by decide) (by decide)
  have h17 := hnd 17 (by decide) (by decide)
  have h19 := hnd 19 (by decide) (by decide)
  have h23 := hnd 23 (by decide) (by decide)
  have h31 := hnd 31 (by decide) (by decide)
  have hm : z.natAbs % 14 = 1 := hs.natAbs_modEq_one
  let i := z.natAbs / 14
  have hi : z.natAbs = 14 * i + 1 := by dsimp [i]; omega
  rw [← Int.natCast_natAbs] at hl hu ⊢
  have hlo : 2 ≤ i := by omega
  have hhi : i ≤ 19 := by omega
  rw [hi] at h3 h5 h11 h13 h17 h19 h23 h31 ⊢
  revert h3 h5 h11 h13 h17 h19 h23 h31
  interval_cases i <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan14 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 14) (hy : |y| < x)
    (hx : x < 330000) (hl : 29 ≤ |z|) (hu : |z|^14 < 7*(330000:ℤ)^6) : False := by
  have hz := bases14 hs hl (by
    by_contra! hb
    have hn : (267:ℤ)^14 ≤ |z|^14 := pow_le_pow_left₀ (by decide) (by omega) _
    exact (by decide : ¬ (267:ℤ)^14 < 7 * 330000^6) (hn.trans_lt hu))
  rcases hz with hz | hz | hz | hz | hz | hz | hz | hz
  · exact base_certificate (ℓ := 29) (k := 1) (u := 185060772954502095284) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 43) (k := 1) (u := 53627159635247423465107) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 71) (k := 1) (u := 11851649981332464316440367) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 113) (k := 1) (u := 5658318167636636655943202190) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 127) (k := 1) (u := 58470357495562192799673312577) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 197) (k := 1) (u := 703336895740713066023361936104) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 211) (k := 1) (u := 25554012581777925915461357135762) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 239) (k := 1) (u := 1135704222736698064688804771437578) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2500000 in
theorem bases15 {q ε : ℕ} {x y z : ℤ} (hs : IsSolution 7 x y z ε q)
    (hl : 29 ≤ |z|) (hu : |z| ≤ 183) :
    |z| = 29 ∨ |z| = 43 ∨ |z| = 71 ∨ |z| = 113 ∨ |z| = 127 := by
  have hnd (l : ℕ) (hp : l.Prime) (hn : ¬ l ≡ 1 [MOD 14]) : ¬ l ∣ z.natAbs := by
    intro hd
    apply hn
    apply hs.prime_factor_modEq_one hp
    rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have h3 := hnd 3 (by decide) (by decide)
  have h5 := hnd 5 (by decide) (by decide)
  have h11 := hnd 11 (by decide) (by decide)
  have h13 := hnd 13 (by decide) (by decide)
  have h17 := hnd 17 (by decide) (by decide)
  have h19 := hnd 19 (by decide) (by decide)
  have h23 := hnd 23 (by decide) (by decide)
  have h31 := hnd 31 (by decide) (by decide)
  have hm : z.natAbs % 14 = 1 := hs.natAbs_modEq_one
  let i := z.natAbs / 14
  have hi : z.natAbs = 14 * i + 1 := by dsimp [i]; omega
  rw [← Int.natCast_natAbs] at hl hu ⊢
  have hlo : 2 ≤ i := by omega
  have hhi : i ≤ 13 := by omega
  rw [hi] at h3 h5 h11 h13 h17 h19 h23 h31 ⊢
  revert h3 h5 h11 h13 h17 h19 h23 h31
  interval_cases i <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan15 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 15) (hy : |y| < x)
    (hx : x < 330000) (hl : 29 ≤ |z|) (hu : |z|^15 < 7*(330000:ℤ)^6) : False := by
  have hz := bases15 hs hl (by
    by_contra! hb
    have hn : (184:ℤ)^15 ≤ |z|^15 := pow_le_pow_left₀ (by decide) (by omega) _
    exact (by decide : ¬ (184:ℤ)^15 < 7 * 330000^6) (hn.trans_lt hu))
  rcases hz with hz | hz | hz | hz | hz
  · exact base_certificate (ℓ := 29) (k := 1) (u := 5541108961118892437942) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 43) (k := 1) (u := 2565729309335956551490373) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 71) (k := 1) (u := 921784967632606082521238058) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 113) (k := 1) (u := 946566251095546652000432781503) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 127) (k := 1) (u := 14256304474851797539927235463027) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2500000 in
theorem bases16 {q ε : ℕ} {x y z : ℤ} (hs : IsSolution 7 x y z ε q)
    (hl : 29 ≤ |z|) (hu : |z| ≤ 132) :
    |z| = 29 ∨ |z| = 43 ∨ |z| = 71 ∨ |z| = 113 ∨ |z| = 127 := by
  have hnd (l : ℕ) (hp : l.Prime) (hn : ¬ l ≡ 1 [MOD 14]) : ¬ l ∣ z.natAbs := by
    intro hd
    apply hn
    apply hs.prime_factor_modEq_one hp
    rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have h3 := hnd 3 (by decide) (by decide)
  have h5 := hnd 5 (by decide) (by decide)
  have h11 := hnd 11 (by decide) (by decide)
  have h13 := hnd 13 (by decide) (by decide)
  have h17 := hnd 17 (by decide) (by decide)
  have h19 := hnd 19 (by decide) (by decide)
  have h23 := hnd 23 (by decide) (by decide)
  have h31 := hnd 31 (by decide) (by decide)
  have hm : z.natAbs % 14 = 1 := hs.natAbs_modEq_one
  let i := z.natAbs / 14
  have hi : z.natAbs = 14 * i + 1 := by dsimp [i]; omega
  rw [← Int.natCast_natAbs] at hl hu ⊢
  have hlo : 2 ≤ i := by omega
  have hhi : i ≤ 9 := by omega
  rw [hi] at h3 h5 h11 h13 h17 h19 h23 h31 ⊢
  revert h3 h5 h11 h13 h17 h19 h23 h31
  interval_cases i <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan16 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 16) (hy : |y| < x)
    (hx : x < 330000) (hl : 29 ≤ |z|) (hu : |z|^16 < 7*(330000:ℤ)^6) : False := by
  have hz := bases16 hs hl (by
    by_contra! hb
    have hn : (133:ℤ)^16 ≤ |z|^16 := pow_le_pow_left₀ (by decide) (by omega) _
    exact (by decide : ¬ (133:ℤ)^16 < 7 * 330000^6) (hn.trans_lt hu))
  rcases hz with hz | hz | hz | hz | hz
  · exact base_certificate (ℓ := 29) (k := 1) (u := 169495695165484396815973) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 43) (k := 1) (u := 2565729309335956551490373) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 71) (k := 1) (u := 47907432642716552913459882466) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 113) (k := 1) (u := 651390685531613105494849934904231) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 127) (k := 1) (u := 2538631210540790442259207785813037) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2500000 in
theorem bases18 {q ε : ℕ} {x y z : ℤ} (hs : IsSolution 7 x y z ε q)
    (hl : 29 ≤ |z|) (hu : |z| ≤ 76) :
    |z| = 29 ∨ |z| = 43 ∨ |z| = 71 := by
  have hnd (l : ℕ) (hp : l.Prime) (hn : ¬ l ≡ 1 [MOD 14]) : ¬ l ∣ z.natAbs := by
    intro hd
    apply hn
    apply hs.prime_factor_modEq_one hp
    rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have h3 := hnd 3 (by decide) (by decide)
  have h5 := hnd 5 (by decide) (by decide)
  have h11 := hnd 11 (by decide) (by decide)
  have h13 := hnd 13 (by decide) (by decide)
  have h17 := hnd 17 (by decide) (by decide)
  have h19 := hnd 19 (by decide) (by decide)
  have h23 := hnd 23 (by decide) (by decide)
  have h31 := hnd 31 (by decide) (by decide)
  have hm : z.natAbs % 14 = 1 := hs.natAbs_modEq_one
  let i := z.natAbs / 14
  have hi : z.natAbs = 14 * i + 1 := by dsimp [i]; omega
  rw [← Int.natCast_natAbs] at hl hu ⊢
  have hlo : 2 ≤ i := by omega
  have hhi : i ≤ 5 := by omega
  rw [hi] at h3 h5 h11 h13 h17 h19 h23 h31 ⊢
  revert h3 h5 h11 h13 h17 h19 h23 h31
  interval_cases i <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan18 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 18) (hy : |y| < x)
    (hx : x < 330000) (hl : 29 ≤ |z|) (hu : |z|^18 < 7*(330000:ℤ)^6) : False := by
  have hz := bases18 hs hl (by
    by_contra! hb
    have hn : (77:ℤ)^18 ≤ |z|^18 := pow_le_pow_left₀ (by decide) (by omega) _
    exact (by decide : ¬ (77:ℤ)^18 < 7 * 330000^6) (hn.trans_lt hu))
  rcases hz with hz | hz | hz
  · exact base_certificate (ℓ := 29) (k := 1) (u := 106274000535632760282724877) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 43) (k := 1) (u := 54921404072492797528402201175) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 71) (k := 1) (u := 1849432365953743791285427840434101) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2500000 in
theorem bases20 {q ε : ℕ} {x y z : ℤ} (hs : IsSolution 7 x y z ε q)
    (hl : 29 ≤ |z|) (hu : |z| ≤ 49) :
    |z| = 29 ∨ |z| = 43 := by
  have hnd (l : ℕ) (hp : l.Prime) (hn : ¬ l ≡ 1 [MOD 14]) : ¬ l ∣ z.natAbs := by
    intro hd
    apply hn
    apply hs.prime_factor_modEq_one hp
    rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have h3 := hnd 3 (by decide) (by decide)
  have h5 := hnd 5 (by decide) (by decide)
  have h11 := hnd 11 (by decide) (by decide)
  have h13 := hnd 13 (by decide) (by decide)
  have h17 := hnd 17 (by decide) (by decide)
  have h19 := hnd 19 (by decide) (by decide)
  have h23 := hnd 23 (by decide) (by decide)
  have h31 := hnd 31 (by decide) (by decide)
  have hm : z.natAbs % 14 = 1 := hs.natAbs_modEq_one
  let i := z.natAbs / 14
  have hi : z.natAbs = 14 * i + 1 := by dsimp [i]; omega
  rw [← Int.natCast_natAbs] at hl hu ⊢
  have hlo : 2 ≤ i := by omega
  have hhi : i ≤ 3 := by omega
  rw [hi] at h3 h5 h11 h13 h17 h19 h23 h31 ⊢
  revert h3 h5 h11 h13 h17 h19 h23 h31
  interval_cases i <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan20 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 20) (hy : |y| < x)
    (hx : x < 330000) (hl : 29 ≤ |z|) (hu : |z|^20 < 7*(330000:ℤ)^6) : False := by
  have hz := bases20 hs hl (by
    by_contra! hb
    have hn : (50:ℤ)^20 ≤ |z|^20 := pow_le_pow_left₀ (by decide) (by omega) _
    exact (by decide : ¬ (50:ℤ)^20 < 7 * 330000^6) (hn.trans_lt hu))
  rcases hz with hz | hz
  · exact base_certificate (ℓ := 29) (k := 1) (u := 149741403184173010315129694348) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 43) (k := 1) (u := 393857282445155969603157039766966) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2500000 in
theorem bases21 {q ε : ℕ} {x y z : ℤ} (hs : IsSolution 7 x y z ε q)
    (hl : 29 ≤ |z|) (hu : |z| ≤ 41) :
    |z| = 29 := by
  have hnd (l : ℕ) (hp : l.Prime) (hn : ¬ l ≡ 1 [MOD 14]) : ¬ l ∣ z.natAbs := by
    intro hd
    apply hn
    apply hs.prime_factor_modEq_one hp
    rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have h3 := hnd 3 (by decide) (by decide)
  have h5 := hnd 5 (by decide) (by decide)
  have h11 := hnd 11 (by decide) (by decide)
  have h13 := hnd 13 (by decide) (by decide)
  have h17 := hnd 17 (by decide) (by decide)
  have h19 := hnd 19 (by decide) (by decide)
  have h23 := hnd 23 (by decide) (by decide)
  have h31 := hnd 31 (by decide) (by decide)
  have hm : z.natAbs % 14 = 1 := hs.natAbs_modEq_one
  let i := z.natAbs / 14
  have hi : z.natAbs = 14 * i + 1 := by dsimp [i]; omega
  rw [← Int.natCast_natAbs] at hl hu ⊢
  have hlo : 2 ≤ i := by omega
  have hhi : i ≤ 2 := by omega
  rw [hi] at h3 h5 h11 h13 h17 h19 h23 h31 ⊢
  revert h3 h5 h11 h13 h17 h19 h23 h31
  interval_cases i <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan21 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 21) (hy : |y| < x)
    (hx : x < 330000) (hl : 29 ≤ |z|) (hu : |z|^21 < 7*(330000:ℤ)^6) : False := by
  have hz := bases21 hs hl (by
    by_contra! hb
    have hn : (42:ℤ)^21 ≤ |z|^21 := pow_le_pow_left₀ (by decide) (by omega) _
    exact (by decide : ¬ (42:ℤ)^21 < 7 * 330000^6) (hn.trans_lt hu))
  · exact base_certificate (ℓ := 29) (k := 1) (u := 2096681740846380295490782738759) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2500000 in
theorem bases22 {q ε : ℕ} {x y z : ℤ} (hs : IsSolution 7 x y z ε q)
    (hl : 29 ≤ |z|) (hu : |z| ≤ 34) :
    |z| = 29 := by
  have hnd (l : ℕ) (hp : l.Prime) (hn : ¬ l ≡ 1 [MOD 14]) : ¬ l ∣ z.natAbs := by
    intro hd
    apply hn
    apply hs.prime_factor_modEq_one hp
    rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have h3 := hnd 3 (by decide) (by decide)
  have h5 := hnd 5 (by decide) (by decide)
  have h11 := hnd 11 (by decide) (by decide)
  have h13 := hnd 13 (by decide) (by decide)
  have h17 := hnd 17 (by decide) (by decide)
  have h19 := hnd 19 (by decide) (by decide)
  have h23 := hnd 23 (by decide) (by decide)
  have h31 := hnd 31 (by decide) (by decide)
  have hm : z.natAbs % 14 = 1 := hs.natAbs_modEq_one
  let i := z.natAbs / 14
  have hi : z.natAbs = 14 * i + 1 := by dsimp [i]; omega
  rw [← Int.natCast_natAbs] at hl hu ⊢
  have hlo : 2 ≤ i := by omega
  have hhi : i ≤ 2 := by omega
  rw [hi] at h3 h5 h11 h13 h17 h19 h23 h31 ⊢
  revert h3 h5 h11 h13 h17 h19 h23 h31
  interval_cases i <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan22 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 7 x y z ε 22) (hy : |y| < x)
    (hx : x < 330000) (hl : 29 ≤ |z|) (hu : |z|^22 < 7*(330000:ℤ)^6) : False := by
  have hz := bases22 hs hl (by
    by_contra! hb
    have hn : (35:ℤ)^22 ≤ |z|^22 := pow_le_pow_left₀ (by decide) (by omega) _
    exact (by decide : ¬ (35:ℤ)^22 < 7 * 330000^6) (hn.trans_lt hu))
  · exact base_certificate (ℓ := 29) (k := 1) (u := 48292266116286025880113095883420) hs hy hx
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seven_all_ge_eleven {q ε : ℕ} {x y z : ℤ}
    (hs : IsSolution 7 x y z ε q) (hq : 11 ≤ q) :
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
  interval_cases q
  · exact scan11 h hy hb hl hz
  · exact scan12 h hy hb hl hz
  · exact scan13 h hy hb hl hz
  · exact scan14 h hy hb hl hz
  · exact scan15 h hy hb hl hz
  · exact scan16 h hy hb hl hz
  · exact scan17 h hy hb hl hz
  · exact scan18 h hy hb hl hz
  · exact scan19 h hy hb hl hz
  · exact scan20 h hy hb hl hz
  · exact scan21 h hy hb hl hz
  · exact scan22 h hy hb hl hz
  · exact scan23 h hy hb hl hz

end CyclotomicForms.Section8
