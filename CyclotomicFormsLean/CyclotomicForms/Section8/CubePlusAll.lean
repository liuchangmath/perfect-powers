import CyclotomicForms.Section8.CubePlusBlock0
import CyclotomicForms.Section8.CubePlusBlock32768
import CyclotomicForms.Section8.CubePlusBlock65536

namespace CyclotomicForms.Section8.CubeSplit.Plus
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem all_clear : c.Clear 0 91125 :=
  (Sieve.join part0 (Sieve.join part32768 part65536))

end CyclotomicForms.Section8.CubeSplit.Plus
