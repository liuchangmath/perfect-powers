import CyclotomicForms.Section9.PowerBase
import CyclotomicForms.Section9.SmallBases
import CyclotomicForms.Section9.Scan29
import CyclotomicForms.Section9.Scan31
import CyclotomicForms.Section9.Scan37
import CyclotomicForms.Section9.Scan41
import CyclotomicForms.Section9.Scan43
import CyclotomicForms.Section9.Scan47
import CyclotomicForms.Section9.Scan53
import CyclotomicForms.Section9.Scan59
import CyclotomicForms.Section9.Scan61

/-! The complete q ≥ 29 part of the finite check in §9. -/
namespace CyclotomicForms.Section9

variable {q ε : ℕ} {x y z : ℤ}

private theorem candidates31 (h : IsSolution 5 x y z ε q) (hl : 11 ≤ |z|) (hu : |z| ≤ 200) :
    |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 ∨ |z| = 101 ∨
    |z| = 121 ∨ |z| = 131 ∨ |z| = 151 ∨ |z| = 181 ∨ |z| = 191 := by
  have := small_bases h hl (by omega)
  omega

private theorem candidates37 (h : IsSolution 5 x y z ε q) (hl : 11 ≤ |z|) (hu : |z| ≤ 85) :
    |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by
  have := candidates31 h hl (by omega)
  omega

private theorem q_list (hq : q.Prime) (hlo : 29 ≤ q) (hhi : q < 67) :
    q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 ∨ q = 53 ∨ q = 59 ∨ q = 61 := by
  interval_cases q <;> first | exact absurd hq (by decide) | decide

theorem exclude_upper (hs : IsSolution 5 x y z ε q) (hy : |y| < x)
    (hq : q.Prime) (hlo : 29 ≤ q) (hhi : q < 67) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap q) :
    False := by
  rcases q_list hq hlo hhi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact scan29 hs hy (small_bases hs hl (by simpa [zCap] using hu))
  · exact scan31 hs hy (candidates31 hs hl (by simpa [zCap] using hu))
  · exact scan37 hs hy (candidates37 hs hl (by simpa [zCap] using hu))
  · exact scan41 hs hy (candidates37 hs hl (by simpa [zCap] using hu))
  · exact scan43 hs hy (candidates37 hs hl (by simpa [zCap] using hu))
  · exact scan47 hs hy (candidates37 hs hl (by simpa [zCap] using hu))
  · exact scan53 hs hy (candidates37 hs hl (by simpa [zCap] using hu))
  · exact scan59 hs hy (candidates37 hs hl (by simpa [zCap] using hu))
  · have h14 : |z| ≤ 14 := by simpa [zCap] using hu
    have := candidates37 hs hl (by omega)
    exact scan61 hs hy (by omega)

end CyclotomicForms.Section9
