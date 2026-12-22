import Mathlib.Data.Nat.Sqrt

/-!
# Section 3.2. Kernel computation for the remaining square cases

The bit with index i in a mask records that i is a quadratic residue.
All masks are checked on every possible square input. They only speed up
rejection. A survivor still undergoes an exact integer square root test.
The two quotients are for y = b and y = -b respectively.
-/

namespace CyclotomicForms.Section3.SquareCheck

def below : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && below n f

theorem below_spec {n : ℕ} {f : ℕ → Bool} (h : below n f = true)
    {k : ℕ} (hk : k < n) : f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [below, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h' | h'
    · exact ih h.2 h'
    · exact h' ▸ h.1

def masked (m bits n : ℕ) : Bool := ((bits >>> (n % m)) &&& 1) == 1

theorem mask_correct {m bits : ℕ} (hm : 0 < m)
    (hc : below m (fun i => masked m bits (i^2)) = true) (a : ℕ) :
    masked m bits (a^2) = true := by
  have h := below_spec hc (Nat.mod_lt a hm)
  unfold masked
  rw [Nat.pow_mod]
  exact h

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def pass960 := masked 960 0x200000200001002000002000202000200001200010002000002000203000200000210000002010002000202000211000200000002001002000212000200000200001002010003000202000201001200000002000002010202000200000210000002000003000202000210000200010002001002010213

private theorem pass960_sq (a : ℕ) : pass960 (a^2) = true := by
  unfold pass960
  apply mask_correct (by decide) _ a
  decide +kernel

def pass1001 := masked 1001 0x91000042002418a0100488110018014064010200108800c00301280c18228042020058004020411100102002400a100400a81021800408408032010085040030608001902a402000008184240401120140000014013044828002000100c0088324108050800807200809002442060010190260010122041002c14213

private theorem pass1001_sq (a : ℕ) : pass1001 (a^2) = true := by
  unfold pass1001
  apply mask_correct (by decide) _ a
  decide +kernel

def pass323 := masked 323 0x20853400e2003c1816880a4221020401898041b02232116400bc8857020aa301500828c58460b0213

private theorem pass323_sq (a : ℕ) : pass323 (a^2) = true := by
  unfold pass323
  apply mask_correct (by decide) _ a
  decide +kernel

def pass667 := masked 667 0x5000b0a6224144150209298011590a448a0448240812d002319080038044408081a205231d0226380081780900884230200663c100d38289078430480866a204c53c000a384011708640814c52001823812253

private theorem pass667_sq (a : ℕ) : pass667 (a^2) = true := by
  unfold pass667
  apply mask_correct (by decide) _ a
  decide +kernel

def pass1147 := masked 1147 0x10180432240a842240741e00108a30b100d459120000a6e484402d0104a211801907100408896800700ec88022113000001a1202a000e48511884106a098021d07252010892a08100e4c9068043820c04022432056200611a0c108a0d9920847a62438022c0065021080aa2d1001445970002866c08401c1400e211a921041002418870840240c9c002835212010693

private theorem pass1147_sq (a : ℕ) : pass1147 (a^2) = true := by
  unfold pass1147
  apply mask_correct (by decide) _ a
  decide +kernel

def pass1763 := masked 1763 0x24802800c536300600c4a2102040731498040819328a088000ce430100046d82002006079941080191e420a50008366016a006431822502068981488001c0e029018832304420a003000800522088118018840c0a50185803016a026b100035022540000a8109ac40814109b4001220e43230034050249400a83994ca00141c52030002026e1302100435c84142028ba840ac41c1f6201480223a20221003459c048020a8ca00d0041d07000a0803a38211031050414a01020c80a9418c40505620a488382a40323104058820960008d014da44050a020b1082a10613

private theorem pass1763_sq (a : ℕ) : pass1763 (a^2) = true := by
  unfold pass1763
  apply mask_correct (by decide) _ a
  decide +kernel

def pass2491 := masked 2491 0x350004029b084a2606203410504c1003002080902a8098015090351c0080a324e03ae00406498425c2020012a9290430190153490860004c06ba00502c0440740020d9301200025192610190042204a25800004280c4b2c0020511a12d8401102241190828100087280054408c0e38000888020070425090703100868304ea01800d4688945400008990a1aa80240305030d0002300aa5380090088147680120c0080eb84251a20420708222446033010c4280c08180180490a14c04000b24419a0062064ca72c100020184d3820a819009668435180440cb00603240260610842c95033020a8192a98180151204135c08402204a5ba0044041d072c0100103a8c38421010011560822140c80aa10c42880460401a009120230024130643810808360ca71c00c068944538202001188628430130302d3

private theorem pass2491_sq (a : ℕ) : pass2491 (a^2) = true := by
  unfold pass2491
  apply mask_correct (by decide) _ a
  decide +kernel

def pass3599 := masked 3599 0x60000212108a442441000432446021086040a40a211181000a050859009401824029238046c0305081013602500206940008d01b1081308010ca01400038210292440c4207cd201420a40060386840a51521080931480520b001804798002046c020607400000a18060712e48400591001b09c14800242101c4090a100044006ce22452804806071600a6900a10c033989510204208105980b9050002048e620748280020e066402c0100041f218909a2020100e119080412402064c0246208d0800b1e44261142100051d011980b2000124b9099446801028670066825882010a2406511300800258901a280210205282914544410502125408ac0040280402e415310c0900811d22b20183420128b014c4001850216688c8820c92800a10431001e29400582222181e30801245004104c92002002c886021cc080411a004113c4940a096218381b10a0404c0105c4700500840800e826482814b1041731084900a40103a38923000404301cd40512000806088ee02cd0010000435411c2000218323b909b0420420781504468a50000788e4a25052004132441512220008187212b805240002cf105540a98000906c0aec0581081431c05520362100a59923b

private theorem pass3599_sq (a : ℕ) : pass3599 (a^2) = true := by
  unfold pass3599
  apply mask_correct (by decide) _ a
  decide +kernel

def reject (n : ℕ) : Bool :=
  !(pass960 n &&
    pass1001 n &&
    pass323 n &&
    pass667 n &&
    pass1147 n &&
    pass1763 n &&
    pass2491 n &&
    pass3599 n) || (Nat.sqrt n)^2 != n

def test (p n : ℕ) : Bool := reject n && (n % p != 0 || reject (n / p))

def testPair (p a b : ℕ) : Bool :=
  test p ((a^p + b^p) / (a + b)) && test p ((a^p - b^p) / (a - b))

/-- Test all lower ≤ a < upper and 1 ≤ b < a. -/
def run (p lower upper : ℕ) : Bool :=
  below (upper - lower) fun i =>
    below (lower + i - 1) fun j => testPair p (lower + i) (j + 1)

theorem square_survives (a : ℕ) : reject (a^2) = false := by
  simp [reject, pass960_sq, pass1001_sq, pass323_sq, pass667_sq, pass1147_sq, pass1763_sq, pass2491_sq, pass3599_sq]

theorem test_false {p ε : ℕ} (hp : 0 < p) (he : ε = 0 ∨ ε = 1) (a : ℕ) :
    test p (p^ε * a^2) = false := by
  rcases he with rfl | rfl
  · simp [test, square_survives]
  · simp [test, Nat.mul_div_cancel_left _ hp, square_survives]

theorem run_spec {p lower upper a b : ℕ} (h : run p lower upper = true)
    (hl : lower ≤ a) (hu : a < upper) (hb : 0 < b) (hba : b < a) :
    test p ((a^p + b^p) / (a + b)) = true ∧ test p ((a^p - b^p) / (a - b)) = true := by
  unfold run at h
  have hh := below_spec h (show a - lower < upper - lower by omega)
  rw [Nat.add_sub_of_le hl] at hh
  have hv := below_spec hh (show b - 1 < a - 1 by omega)
  rw [Nat.sub_add_cancel hb, testPair, Bool.and_eq_true] at hv
  exact hv

end CyclotomicForms.Section3.SquareCheck
