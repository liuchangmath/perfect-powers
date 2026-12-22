import CyclotomicForms.Section8.CubeAxisBlock0
import CyclotomicForms.Section8.CubeAxisBlock32768
import CyclotomicForms.Section8.CubeAxisBlock65536
import CyclotomicForms.Section8.CubeAxisBlock98304
import CyclotomicForms.Section8.CubeAxisBlock131072
import CyclotomicForms.Section8.CubeAxisBlock163840
import CyclotomicForms.Section8.CubeAxisBlock196608
import CyclotomicForms.Section8.CubeAxisBlock229376
import CyclotomicForms.Section8.CubeAxisBlock262144
import CyclotomicForms.Section8.CubeAxisBlock294912
import CyclotomicForms.Section8.CubeAxisBlock327680
import CyclotomicForms.Section8.CubeAxisBlock360448
import CyclotomicForms.Section8.CubeAxisBlock393216
import CyclotomicForms.Section8.CubeAxisBlock425984
import CyclotomicForms.Section8.CubeAxisBlock458752
import CyclotomicForms.Section8.CubeAxisBlock491520
import CyclotomicForms.Section8.CubeAxisBlock524288
import CyclotomicForms.Section8.CubeAxisBlock557056
import CyclotomicForms.Section8.CubeAxisBlock589824
import CyclotomicForms.Section8.CubeAxisBlock622592
import CyclotomicForms.Section8.CubeAxisBlock655360
import CyclotomicForms.Section8.CubeAxisBlock688128
import CyclotomicForms.Section8.CubeAxisBlock720896
import CyclotomicForms.Section8.CubeAxisBlock753664

namespace CyclotomicForms.Section8.CubeSplit.Axis
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem all_clear : c.Clear 0 786432 :=
  (Sieve.join (Sieve.join (Sieve.join (Sieve.join part0 (Sieve.join part32768 part65536)) (Sieve.join part98304 (Sieve.join part131072 part163840))) (Sieve.join (Sieve.join part196608 (Sieve.join part229376 part262144)) (Sieve.join part294912 (Sieve.join part327680 part360448)))) (Sieve.join (Sieve.join (Sieve.join part393216 (Sieve.join part425984 part458752)) (Sieve.join part491520 (Sieve.join part524288 part557056))) (Sieve.join (Sieve.join part589824 (Sieve.join part622592 part655360)) (Sieve.join part688128 (Sieve.join part720896 part753664)))))

end CyclotomicForms.Section8.CubeSplit.Axis
