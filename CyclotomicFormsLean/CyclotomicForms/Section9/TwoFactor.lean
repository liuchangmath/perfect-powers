import CyclotomicForms.Section9.Composite

/-!
# §9. The remaining bases requiring two prime powers

The product of the two selected prime powers is larger than twice the
square of the radius for the *full* base. Thus even at 13981 and 20801
the third factor may safely be omitted from the reconstruction modulus.
Each pair of local lifts is checked on all sixteen possible slopes.
-/
namespace CyclotomicForms.Section9

private theorem combine_factors {t n m u v c : ℤ} {i j : ℕ}
    (h₁ : -t ≡ u ^ i [ZMOD n]) (h₂ : -t ≡ v ^ j [ZMOD m])
    (hc : c ≡ 1 [ZMOD n]) (hc' : c ≡ 0 [ZMOD m]) :
    IsCoprime n m ∧ crtSlope (n * m) u v c i j ≡ t [ZMOD n * m] := by
  have hcop : IsCoprime n m := by
    obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp hc
    obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp hc'
    exact ⟨a, -b, by linear_combination hb - ha⟩
  have h₃ : -t ≡ u ^ i * c + v ^ j * (1 - c) [ZMOD n] := by
    apply h₁.trans
    simpa using ((Int.ModEq.refl (u ^ i)).mul hc).symm.add
      ((Int.ModEq.refl (v ^ j)).mul ((Int.ModEq.refl 1).sub hc)).symm
  have h₄ : -t ≡ u ^ i * c + v ^ j * (1 - c) [ZMOD m] := by
    apply h₂.trans
    simpa using ((Int.ModEq.refl (u ^ i)).mul hc').symm.add
      ((Int.ModEq.refl (v ^ j)).mul ((Int.ModEq.refl 1).sub hc')).symm
  have he : -t ≡ u ^ i * c + v ^ j * (1 - c) [ZMOD n * m] :=
    Int.modEq_iff_dvd.mpr (hcop.mul_dvd (Int.modEq_iff_dvd.mp h₃) (Int.modEq_iff_dvd.mp h₄))
  refine ⟨hcop, (Int.mod_modEq _ _).trans ?_⟩
  simpa only [neg_neg] using he.neg.symm

def twoFactorReject (n B u v c : ℤ) : Bool :=
  decide (2 * B ^ 2 < n ∧ ∀ i j : Fin 4,
    B < |(reconstruct n (crtSlope n u v c (i.val + 1) (j.val + 1)) B).1|)

/-- An arbitrary product of two prime powers dividing the full modulus
suffices whenever the size test and all sixteen reconstructions pass. -/
theorem exclude_two_factors {x y z Z u v c : ℤ} {q ε p r k l : ℕ}
    (hs : IsSolution 5 x y z ε q) (hy : |y| < x) (hz : |z| = Z)
    (hp : p.Prime) (hp5 : p ≠ 5) (hr : r.Prime) (hr5 : r ≠ 5)
    (hk : 0 < k) (hl : 0 < l)
    (hd : (p : ℤ) ∣ Z) (hd' : (r : ℤ) ∣ Z)
    (hM : (p : ℤ) ^ k ∣ Z ^ q) (hN : (r : ℤ) ^ l ∣ Z ^ q)
    (hu : u ^ 5 ≡ 1 [ZMOD (p : ℤ) ^ k]) (hu' : ¬ (p : ℤ) ∣ u - 1)
    (hv : v ^ 5 ≡ 1 [ZMOD (r : ℤ) ^ l]) (hv' : ¬ (r : ℤ) ∣ v - 1)
    (hc : c ≡ 1 [ZMOD (p : ℤ) ^ k]) (hc' : c ≡ 0 [ZMOD (r : ℤ) ^ l])
    (hcheck : twoFactorReject ((p : ℤ) ^ k * (r : ℤ) ^ l) (radius (Z ^ q)) u v c) :
    False := by
  subst Z
  have hx := (abs_nonneg _).trans_lt hy
  have hnt : |x| ≠ |y| := by rw [abs_of_pos hx]; exact hy.ne'
  obtain ⟨hX, hY⟩ := max_le_iff.mp (solution_box hs hnt).1
  obtain ⟨s, b, hsb⟩ := coprime_power hs
  have hpos : 0 < |z| ^ q := pow_pos (abs_pos.mpr hs.z_ne_zero) _
  let t := s * y % (|z| ^ q)
  have hxy : x * t ≡ y [ZMOD |z| ^ q] := by
    refine ((Int.mod_modEq _ _).mul_left x).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨b * y, by linear_combination -y * hsb⟩
  have ht := slope_of_congruence hs (Int.emod_nonneg _ hpos.ne') (Int.emod_lt_of_pos _ hpos) hxy
  obtain ⟨i, hi, hi', hu''⟩ := ht.local_powers hp hp5 hk ((dvd_abs _ _).mp hd) hM hu hu'
  obtain ⟨j, hj, hj', hv''⟩ := ht.local_powers hr hr5 hl ((dvd_abs _ _).mp hd') hN hv hv'
  obtain ⟨hcop, he⟩ := combine_factors hu'' hv'' hc hc'
  have hcrt := (he.mul_left x).trans (hxy.of_dvd (hcop.mul_dvd hM hN))
  unfold twoFactorReject at hcheck
  obtain ⟨hbig, bad⟩ := of_decide_eq_true hcheck
  rw [pow_two, ← mul_assoc] at hbig
  have hn := lt_of_le_of_lt (by nlinarith only [sq_nonneg (radius (|z| ^ q))] :
    0 ≤ 2 * radius (|z| ^ q) * radius (|z| ^ q)) hbig
  have hrec := reconstruct_eq hbig hX hY hs.y_ne_zero hx hs.hcop
    (Int.emod_nonneg _ hn.ne') hcrt
  have hbad := bad ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩
  dsimp only at hbad
  rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, crtSlope, hrec] at hbad
  exact not_lt.mpr hX hbad

-- Generated certificates

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem troublesome17 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 17)
    (hy : |y| < x) (hz : |z| = 4331 ∨ |z| = 7171 ∨ |z| = 12221 ∨ |z| = 13231 ∨
      |z| = 13981 ∨ |z| = 15851 ∨ |z| = 18271 ∨ |z| = 19781 ∨
      |z| = 20801) : False := by
  rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz
  · apply exclude_two_primes (p := 71) (r := 61)
      (u := 11841336211976007559863235197925)
      (v := 158893243550176929999364616793)
      (c := 46226584963468272155616720080034227802797632040233523074119010)
      hs hy (by norm_num [hz]) <;> decide +kernel
  · apply exclude_two_primes (p := 101) (r := 71)
      (u := 4155079736595171867944553037651846)
      (v := 11841336211976007559863235197925)
      (c := 239085559356697433458732486753536832223259229034866260081834005156)
      hs hy (by norm_num [hz]) <;> decide +kernel
  · apply exclude_two_factors (p := 11) (r := 101) (k := 34) (l := 17)
      (u := 30846356545034998599477084342031668)
      (v := 4155079736595171867944553037651846)
      (c := 2079822648278688561955327116961576460203519898838498359213929026931097)
      hs hy hz <;> decide +kernel
  · apply exclude_two_primes (p := 131) (r := 101)
      (u := 362766390679951299835868454533156869)
      (v := 4155079736595171867944553037651846)
      (c := 1495576424433810818681424594614423943844981374540645134839663674981403)
      hs hy (by norm_num [hz]) <;> decide +kernel
  · apply exclude_two_factors (p := 41) (r := 31) (k := 17) (l := 17)
      (u := 2028590232056533092420815975)
      (v := 12419777053697598351460238)
      (c := 37076180530698041882070207150474242729259406691718884)
      hs hy hz <;> decide +kernel
  · apply exclude_two_factors (p := 131) (r := 11) (k := 17) (l := 34)
      (u := 362766390679951299835868454533156869)
      (v := 30846356545034998599477084342031668)
      (c := 85118567935917072772171104139788919263779022255139185858264271234510048)
      hs hy hz <;> decide +kernel
  · apply exclude_two_factors (p := 151) (r := 11) (k := 17) (l := 34)
      (u := 10763685747638125682750325014903735038)
      (v := 30846356545034998599477084342031668)
      (c := 1420968430823544449174105688731026496288416415717126050838089683556350021)
      hs hy hz <;> decide +kernel
  · apply exclude_two_primes (p := 151) (r := 131)
      (u := 10763685747638125682750325014903735038)
      (v := 362766390679951299835868454533156869)
      (c := 1927766195143286399160194469911483105051268115643198018601537280933054348)
      hs hy (by norm_num [hz]) <;> decide +kernel
  · apply exclude_two_factors (p := 61) (r := 31) (k := 17) (l := 17)
      (u := 158893243550176929999364616793)
      (v := 12419777053697598351460238)
      (c := 23288232502587598713957213483813401037681909571970321202)
      hs hy hz <;> decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem troublesome18 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 18)
    (hy : |y| < x) (hz : |z| = 1271 ∨ |z| = 4331 ∨ |z| = 12221 ∨ |z| = 13231 ∨
      |z| = 13981 ∨ |z| = 15851 ∨ |z| = 18271 ∨ |z| = 19781 ∨
      |z| = 20801 ∨ |z| = 21901 ∨ |z| = 23711) : False := by
  rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · apply exclude_two_primes (p := 41) (r := 31)
      (u := 46468634779569711971884366752)
      (v := 34969893827860341530143149)
      (c := 36172639881659539679923119590973156032915658007127121367)
      hs hy (by norm_num [hz]) <;> decide +kernel
  · apply exclude_two_primes (p := 71) (r := 61)
      (u := 781618948484795079477838781195291)
      (v := 158893243550176929999364616793)
      (c := 155959159122832499363369228798098875400226313404598402226808260849)
      hs hy (by norm_num [hz]) <;> decide +kernel
  · apply exclude_two_factors (p := 11) (r := 101) (k := 36) (l := 18)
      (u := 29155189999084346407415693900913681942)
      (v := 134428567187618077497563858532630557)
      (c := 15777672215638503654640880203769456255372036347231677908074254901638406271)
      hs hy hz <;> decide +kernel
  · apply exclude_two_primes (p := 131) (r := 101)
      (u := 7260557944371830057566630443436381146)
      (v := 134428567187618077497563858532630557)
      (c := 64829020935263524232791227887256382888530743986932409507104236719896454008)
      hs hy (by norm_num [hz]) <;> decide +kernel
  · apply exclude_two_factors (p := 41) (r := 31) (k := 18) (l := 18)
      (u := 46468634779569711971884366752)
      (v := 34969893827860341530143149)
      (c := 36172639881659539679923119590973156032915658007127121367)
      hs hy hz <;> decide +kernel
  · apply exclude_two_factors (p := 131) (r := 11) (k := 18) (l := 36)
      (u := 7260557944371830057566630443436381146)
      (v := 29155189999084346407415693900913681942)
      (c := 2011539098716778214012985988578456545389247235486358828190582975604504823538)
      hs hy hz <;> decide +kernel
  · apply exclude_two_factors (p := 151) (r := 11) (k := 18) (l := 36)
      (u := 1566110402055497081934109133552555554729)
      (v := 29155189999084346407415693900913681942)
      (c := 20742780216469430517712606378782229403864357352316695721784969641171445883781)
      hs hy hz <;> decide +kernel
  · apply exclude_two_primes (p := 151) (r := 131)
      (u := 1566110402055497081934109133552555554729)
      (v := 7260557944371830057566630443436381146)
      (c := 210494914980004808011880093256238989455235958112873464674455260730191935324613)
      hs hy (by norm_num [hz]) <;> decide +kernel
  · apply exclude_two_factors (p := 61) (r := 31) (k := 18) (l := 18)
      (u := 158893243550176929999364616793)
      (v := 34969893827860341530143149)
      (c := 86672937259925799608453686103769704805856484173790223072136)
      hs hy hz <;> decide +kernel
  · apply exclude_two_factors (p := 181) (r := 11) (k := 18) (l := 36)
      (u := 26848689039352013054558017907951487372327)
      (v := 29155189999084346407415693900913681942)
      (c := 130612557568889384910381748148832705430073562299063867189138358788297906444276)
      hs hy hz <;> decide +kernel
  · apply exclude_two_primes (p := 181) (r := 131)
      (u := 26848689039352013054558017907951487372327)
      (v := 7260557944371830057566630443436381146)
      (c := 2435491643306855040731940860902834044526476599150638956369551809523772499355064)
      hs hy (by norm_num [hz]) <;> decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem troublesome19 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 19)
    (hy : |y| < x) (hz : |z| = 1271 ∨ |z| = 4331) : False := by
  rcases hz with hz | hz
  · apply exclude_two_primes (p := 41) (r := 31)
      (u := 582363289617228633753650714357)
      (v := 8423613333816400804000186041)
      (c := 5205916197834837815070725713248176043989778579474638316076)
      hs hy (by norm_num [hz]) <;> decide +kernel
  · apply exclude_two_primes (p := 71) (r := 61)
      (u := 34414979238558736067894001098618667)
      (v := 3008726055735606306627693539190175)
      (c := 259738247993445620328826833247801649241233738816719768294203363892672)
      hs hy (by norm_num [hz]) <;> decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem troublesome21 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 21)
    (hy : |y| < x) (hz : |z| = 2501 ∨ |z| = 4331 ∨ |z| = 6161 ∨ |z| = 7171) : False := by
  rcases hz with hz | hz | hz | hz
  · apply exclude_two_primes (p := 61) (r := 41)
      (u := 13617048642437970689200484532954159487)
      (v := 7361095447484862519306314435069032)
      (c := 107811736572118635724340555229639839394721520039205862838316459571329767)
      hs hy (by norm_num [hz]) <;> decide +kernel
  · apply exclude_two_primes (p := 71) (r := 61)
      (u := 163908758822587576959502092872454340305)
      (v := 13617048642437970689200484532954159487)
      (c := 2843558207616021284586815714891845297651255938653130932923612755657509598122)
      hs hy (by norm_num [hz]) <;> decide +kernel
  · apply exclude_two_primes (p := 101) (r := 61)
      (u := 466252439713850717026226877175398341001352)
      (v := 13617048642437970689200484532954159487)
      (c := 22933199117782578851965822257930788411327774378787641095772300999921534542881316)
      hs hy (by norm_num [hz]) <;> decide +kernel
  · apply exclude_two_primes (p := 101) (r := 71)
      (u := 466252439713850717026226877175398341001352)
      (v := 163908758822587576959502092872454340305)
      (c := 674800574769342991727682502965842729085868108600305892951602197649905418934969154)
      hs hy (by norm_num [hz]) <;> decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem troublesome22 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 22)
    (hy : |y| < x) (hz : |z| = 4331) : False := by
  · apply exclude_two_primes (p := 71) (r := 61)
      (u := 14458736426374614550021709864912144379254)
      (v := 1037948423306852059251568966691215389100)
      (c := 89867086857941447736947655181459779392116198057128493845332833042067563419092610)
      hs hy (by norm_num [hz]) <;> decide +kernel

end CyclotomicForms.Section9
