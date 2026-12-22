import CyclotomicForms.Squares.LocalPrimeRoot
import CyclotomicForms.Squares.Unified17

/-! The five explicit dyadic reductions give the local parameters (L). -/
noncomputable section
namespace CyclotomicForms.SquareDescent
open NumberField
variable {K k : Type*} [Field K] [Field k] {v : Place K k} {r : k}

theorem Place.char_two [CharZero K] (p : Place K k) : CharP k 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using p.two_zero)

namespace LocalParams
variable [NumberField K] {t α β : 𝓞 K}
local notation "ι" => algebraMap (𝓞 K) K

private theorem red_param (hr : v.Red (t:K) r) (h0 : r ≠ 0) (ha : α^2*(2+t)=1) :
    v.Red ((ι (4*α^2-1)+1)/4) (1/r) := by
  have he : (ι α)^2*(2+ι t)=1 := by
    simpa only [map_mul,map_pow,map_add,map_ofNat,map_one] using congrArg ι ha
  have hs := v.two.add hr
  rw [zero_add] at hs
  have hh := v.one.div hs h0
  change v.Red (1/(2+ι t)) _ at hh
  rw [map_sub,map_mul,map_pow,map_ofNat,map_one,sub_add_cancel,
    mul_div_cancel_left₀ _ (by norm_num : (4:K)≠0)]
  rwa [← (eq_div_iff (hs.ne h0)).mpr he] at hh

def ofInert (hr : v.Red (t:K) r) (hi : InertRoot r) (ha : α^2*(2+t)=1)
    (hb : β^2*(2+(t^2-2))=1) : LocalParams (ι (4*α^2-1)) (ι (4*β^2-1)) v := by
  have h0 : r ≠ 0 := by intro hz; exact not_small v.two_zero hi (by rw [hz]; ring)
  have hs : v.Red (ι (t^2-2)) (r^2) := by
    rw [map_sub,map_pow,map_ofNat]
    simpa using (hr.pow 2).sub v.two
  have h := inert_leading v.two_zero hi
  exact ⟨1/r,1/r^2,red_param hr h0 ha,red_param hs (pow_ne_zero 2 h0) hb,
    div_ne_zero one_ne_zero h0,div_ne_zero one_ne_zero (pow_ne_zero 2 h0),
    h.1,h.2.1,h.2.2.2.1,h.2.2.2.2⟩

private def ofPivot (hr : v.Red (t:K) r) (hi : Unified17.Pivot (1/r) (1/(r^3+r)))
    (ha : α^2*(2+t)=1) (hb : β^2*(2+(t^3-3*t))=1) :
    LocalParams (ι (4*α^2-1)) (ι (4*β^2-1)) v := by
  have h0 : r ≠ 0 := by intro hz; exact hi.1 (by rw [hz,div_zero])
  have h1 : r^3+r ≠ 0 := by intro hz; exact hi.2.1 (by rw [hz,div_zero])
  have h3 : v.Red 3 1 := by
    have hh := v.two.add v.one
    norm_num at hh
    exact hh
  have hs : v.Red (ι (t^3-3*t)) (r^3+r) := by
    rw [map_sub,map_mul,map_pow,map_ofNat]
    simpa only [one_mul,sub_eq_add_neg,v.neg_eq] using (hr.pow 3).sub (h3.mul hr)
  exact ⟨1/r,1/(r^3+r),red_param hr h0 ha,red_param hs h1 hb,
    hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.2.1,hi.2.2.2.2.2.2⟩

def ofFirst (hr : v.Red (t:K) r) (hi : r^4+r+1=0) (ha : α^2*(2+t)=1)
    (hb : β^2*(2+(t^3-3*t))=1) : LocalParams (ι (4*α^2-1)) (ι (4*β^2-1)) v := by
  let : CharP k 2 := v.char_two
  exact ofPivot hr (Unified17.pivot_one hi rfl rfl).2.2.2 ha hb

def ofSecond (hr : v.Red (t:K) r) (hi : r^4+r^3+r^2+r+1=0) (ha : α^2*(2+t)=1)
    (hb : β^2*(2+(t^3-3*t))=1) : LocalParams (ι (4*α^2-1)) (ι (4*β^2-1)) v := by
  let : CharP k 2 := v.char_two
  exact ofPivot hr (Unified17.pivot_two hi rfl rfl).2.2.2 ha hb

end LocalParams
end CyclotomicForms.SquareDescent
