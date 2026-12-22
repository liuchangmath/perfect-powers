import CyclotomicForms.Section8.CubeTwistBlock0
import CyclotomicForms.Section8.CubeTwistBlock32768
import CyclotomicForms.Section8.CubeTwistBlock65536
import CyclotomicForms.Section8.CubeTwistBlock98304

namespace CyclotomicForms.Section8.CubeSplit.Twist
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem all_clear : c.Clear 0 98415 :=
  (Sieve.join (Sieve.join part0 part32768) (Sieve.join part65536 part98304))

end CyclotomicForms.Section8.CubeSplit.Twist
