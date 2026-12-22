import CyclotomicForms.Section8.SevenCubeMask1

/-! Exhaustive simultaneous sieve of both signs for 0 ≤ X < 97000. -/
namespace CyclotomicForms.Section8.SevenMask
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

private theorem run0 : Rows list3_1 0 200 :=
  run_rows (by decide +kernel)

private theorem run200 : Rows list3_1 200 400 :=
  run_rows (by decide +kernel)

private theorem run400 : Rows list3_1 400 600 :=
  run_rows (by decide +kernel)

private theorem run600 : Rows list3_1 600 800 :=
  run_rows (by decide +kernel)

private theorem run800 : Rows list3_1 800 1000 :=
  run_rows (by decide +kernel)

private theorem run1000 : Rows list3_1 1000 1200 :=
  run_rows (by decide +kernel)

private theorem run1200 : Rows list3_1 1200 1400 :=
  run_rows (by decide +kernel)

private theorem run1400 : Rows list3_1 1400 1600 :=
  run_rows (by decide +kernel)

private theorem run1600 : Rows list3_1 1600 1800 :=
  run_rows (by decide +kernel)

private theorem run1800 : Rows list3_1 1800 2000 :=
  run_rows (by decide +kernel)

private theorem run2000 : Rows list3_1 2000 2200 :=
  run_rows (by decide +kernel)

private theorem run2200 : Rows list3_1 2200 2400 :=
  run_rows (by decide +kernel)

private theorem run2400 : Rows list3_1 2400 2600 :=
  run_rows (by decide +kernel)

private theorem run2600 : Rows list3_1 2600 2800 :=
  run_rows (by decide +kernel)

private theorem run2800 : Rows list3_1 2800 3000 :=
  run_rows (by decide +kernel)

private theorem run3000 : Rows list3_1 3000 3200 :=
  run_rows (by decide +kernel)

private theorem run3200 : Rows list3_1 3200 3400 :=
  run_rows (by decide +kernel)

private theorem run3400 : Rows list3_1 3400 3600 :=
  run_rows (by decide +kernel)

private theorem run3600 : Rows list3_1 3600 3800 :=
  run_rows (by decide +kernel)

private theorem run3800 : Rows list3_1 3800 4000 :=
  run_rows (by decide +kernel)

private theorem run4000 : Rows list3_1 4000 4200 :=
  run_rows (by decide +kernel)

private theorem run4200 : Rows list3_1 4200 4400 :=
  run_rows (by decide +kernel)

private theorem run4400 : Rows list3_1 4400 4600 :=
  run_rows (by decide +kernel)

private theorem run4600 : Rows list3_1 4600 4800 :=
  run_rows (by decide +kernel)

private theorem run4800 : Rows list3_1 4800 5000 :=
  run_rows (by decide +kernel)

private theorem run5000 : Rows list3_1 5000 5200 :=
  run_rows (by decide +kernel)

private theorem run5200 : Rows list3_1 5200 5400 :=
  run_rows (by decide +kernel)

private theorem run5400 : Rows list3_1 5400 5600 :=
  run_rows (by decide +kernel)

private theorem run5600 : Rows list3_1 5600 5800 :=
  run_rows (by decide +kernel)

private theorem run5800 : Rows list3_1 5800 6000 :=
  run_rows (by decide +kernel)

private theorem run6000 : Rows list3_1 6000 6200 :=
  run_rows (by decide +kernel)

private theorem run6200 : Rows list3_1 6200 6400 :=
  run_rows (by decide +kernel)

private theorem run6400 : Rows list3_1 6400 6600 :=
  run_rows (by decide +kernel)

private theorem run6600 : Rows list3_1 6600 6800 :=
  run_rows (by decide +kernel)

private theorem run6800 : Rows list3_1 6800 7000 :=
  run_rows (by decide +kernel)

private theorem run7000 : Rows list3_1 7000 7200 :=
  run_rows (by decide +kernel)

private theorem run7200 : Rows list3_1 7200 7400 :=
  run_rows (by decide +kernel)

private theorem run7400 : Rows list3_1 7400 7600 :=
  run_rows (by decide +kernel)

private theorem run7600 : Rows list3_1 7600 7800 :=
  run_rows (by decide +kernel)

private theorem run7800 : Rows list3_1 7800 8000 :=
  run_rows (by decide +kernel)

private theorem run8000 : Rows list3_1 8000 8200 :=
  run_rows (by decide +kernel)

private theorem run8200 : Rows list3_1 8200 8400 :=
  run_rows (by decide +kernel)

private theorem run8400 : Rows list3_1 8400 8600 :=
  run_rows (by decide +kernel)

private theorem run8600 : Rows list3_1 8600 8800 :=
  run_rows (by decide +kernel)

private theorem run8800 : Rows list3_1 8800 9000 :=
  run_rows (by decide +kernel)

private theorem run9000 : Rows list3_1 9000 9200 :=
  run_rows (by decide +kernel)

private theorem run9200 : Rows list3_1 9200 9400 :=
  run_rows (by decide +kernel)

private theorem run9400 : Rows list3_1 9400 9600 :=
  run_rows (by decide +kernel)

private theorem run9600 : Rows list3_1 9600 9800 :=
  run_rows (by decide +kernel)

private theorem run9800 : Rows list3_1 9800 10000 :=
  run_rows (by decide +kernel)

private theorem block0 : Rows list3_1 0 10000 :=
  (Rows.join (Rows.join (Rows.join (Rows.join (Rows.join run0 (Rows.join run200 run400)) (Rows.join run600 (Rows.join run800 run1000))) (Rows.join (Rows.join run1200 (Rows.join run1400 run1600)) (Rows.join run1800 (Rows.join run2000 run2200)))) (Rows.join (Rows.join (Rows.join run2400 (Rows.join run2600 run2800)) (Rows.join run3000 (Rows.join run3200 run3400))) (Rows.join (Rows.join run3600 (Rows.join run3800 run4000)) (Rows.join (Rows.join run4200 run4400) (Rows.join run4600 run4800))))) (Rows.join (Rows.join (Rows.join (Rows.join run5000 (Rows.join run5200 run5400)) (Rows.join run5600 (Rows.join run5800 run6000))) (Rows.join (Rows.join run6200 (Rows.join run6400 run6600)) (Rows.join run6800 (Rows.join run7000 run7200)))) (Rows.join (Rows.join (Rows.join run7400 (Rows.join run7600 run7800)) (Rows.join run8000 (Rows.join run8200 run8400))) (Rows.join (Rows.join run8600 (Rows.join run8800 run9000)) (Rows.join (Rows.join run9200 run9400) (Rows.join run9600 run9800))))))

private theorem run10000 : Rows list3_1 10000 10200 :=
  run_rows (by decide +kernel)

private theorem run10200 : Rows list3_1 10200 10400 :=
  run_rows (by decide +kernel)

private theorem run10400 : Rows list3_1 10400 10600 :=
  run_rows (by decide +kernel)

private theorem run10600 : Rows list3_1 10600 10800 :=
  run_rows (by decide +kernel)

private theorem run10800 : Rows list3_1 10800 11000 :=
  run_rows (by decide +kernel)

private theorem run11000 : Rows list3_1 11000 11200 :=
  run_rows (by decide +kernel)

private theorem run11200 : Rows list3_1 11200 11400 :=
  run_rows (by decide +kernel)

private theorem run11400 : Rows list3_1 11400 11600 :=
  run_rows (by decide +kernel)

private theorem run11600 : Rows list3_1 11600 11800 :=
  run_rows (by decide +kernel)

private theorem run11800 : Rows list3_1 11800 12000 :=
  run_rows (by decide +kernel)

private theorem run12000 : Rows list3_1 12000 12200 :=
  run_rows (by decide +kernel)

private theorem run12200 : Rows list3_1 12200 12400 :=
  run_rows (by decide +kernel)

private theorem run12400 : Rows list3_1 12400 12600 :=
  run_rows (by decide +kernel)

private theorem run12600 : Rows list3_1 12600 12800 :=
  run_rows (by decide +kernel)

private theorem run12800 : Rows list3_1 12800 13000 :=
  run_rows (by decide +kernel)

private theorem run13000 : Rows list3_1 13000 13200 :=
  run_rows (by decide +kernel)

private theorem run13200 : Rows list3_1 13200 13400 :=
  run_rows (by decide +kernel)

private theorem run13400 : Rows list3_1 13400 13600 :=
  run_rows (by decide +kernel)

private theorem run13600 : Rows list3_1 13600 13800 :=
  run_rows (by decide +kernel)

private theorem run13800 : Rows list3_1 13800 14000 :=
  run_rows (by decide +kernel)

private theorem run14000 : Rows list3_1 14000 14200 :=
  run_rows (by decide +kernel)

private theorem run14200 : Rows list3_1 14200 14400 :=
  run_rows (by decide +kernel)

private theorem run14400 : Rows list3_1 14400 14600 :=
  run_rows (by decide +kernel)

private theorem run14600 : Rows list3_1 14600 14800 :=
  run_rows (by decide +kernel)

private theorem run14800 : Rows list3_1 14800 15000 :=
  run_rows (by decide +kernel)

private theorem run15000 : Rows list3_1 15000 15200 :=
  run_rows (by decide +kernel)

private theorem run15200 : Rows list3_1 15200 15400 :=
  run_rows (by decide +kernel)

private theorem run15400 : Rows list3_1 15400 15600 :=
  run_rows (by decide +kernel)

private theorem run15600 : Rows list3_1 15600 15800 :=
  run_rows (by decide +kernel)

private theorem run15800 : Rows list3_1 15800 16000 :=
  run_rows (by decide +kernel)

private theorem run16000 : Rows list3_1 16000 16200 :=
  run_rows (by decide +kernel)

private theorem run16200 : Rows list3_1 16200 16400 :=
  run_rows (by decide +kernel)

private theorem run16400 : Rows list3_1 16400 16600 :=
  run_rows (by decide +kernel)

private theorem run16600 : Rows list3_1 16600 16800 :=
  run_rows (by decide +kernel)

private theorem run16800 : Rows list3_1 16800 17000 :=
  run_rows (by decide +kernel)

private theorem run17000 : Rows list3_1 17000 17200 :=
  run_rows (by decide +kernel)

private theorem run17200 : Rows list3_1 17200 17400 :=
  run_rows (by decide +kernel)

private theorem run17400 : Rows list3_1 17400 17600 :=
  run_rows (by decide +kernel)

private theorem run17600 : Rows list3_1 17600 17800 :=
  run_rows (by decide +kernel)

private theorem run17800 : Rows list3_1 17800 18000 :=
  run_rows (by decide +kernel)

private theorem run18000 : Rows list3_1 18000 18200 :=
  run_rows (by decide +kernel)

private theorem run18200 : Rows list3_1 18200 18400 :=
  run_rows (by decide +kernel)

private theorem run18400 : Rows list3_1 18400 18600 :=
  run_rows (by decide +kernel)

private theorem run18600 : Rows list3_1 18600 18800 :=
  run_rows (by decide +kernel)

private theorem run18800 : Rows list3_1 18800 19000 :=
  run_rows (by decide +kernel)

private theorem run19000 : Rows list3_1 19000 19200 :=
  run_rows (by decide +kernel)

private theorem run19200 : Rows list3_1 19200 19400 :=
  run_rows (by decide +kernel)

private theorem run19400 : Rows list3_1 19400 19600 :=
  run_rows (by decide +kernel)

private theorem run19600 : Rows list3_1 19600 19800 :=
  run_rows (by decide +kernel)

private theorem run19800 : Rows list3_1 19800 20000 :=
  run_rows (by decide +kernel)

private theorem block10000 : Rows list3_1 10000 20000 :=
  (Rows.join (Rows.join (Rows.join (Rows.join (Rows.join run10000 (Rows.join run10200 run10400)) (Rows.join run10600 (Rows.join run10800 run11000))) (Rows.join (Rows.join run11200 (Rows.join run11400 run11600)) (Rows.join run11800 (Rows.join run12000 run12200)))) (Rows.join (Rows.join (Rows.join run12400 (Rows.join run12600 run12800)) (Rows.join run13000 (Rows.join run13200 run13400))) (Rows.join (Rows.join run13600 (Rows.join run13800 run14000)) (Rows.join (Rows.join run14200 run14400) (Rows.join run14600 run14800))))) (Rows.join (Rows.join (Rows.join (Rows.join run15000 (Rows.join run15200 run15400)) (Rows.join run15600 (Rows.join run15800 run16000))) (Rows.join (Rows.join run16200 (Rows.join run16400 run16600)) (Rows.join run16800 (Rows.join run17000 run17200)))) (Rows.join (Rows.join (Rows.join run17400 (Rows.join run17600 run17800)) (Rows.join run18000 (Rows.join run18200 run18400))) (Rows.join (Rows.join run18600 (Rows.join run18800 run19000)) (Rows.join (Rows.join run19200 run19400) (Rows.join run19600 run19800))))))

private theorem run20000 : Rows list3_1 20000 20200 :=
  run_rows (by decide +kernel)

private theorem run20200 : Rows list3_1 20200 20400 :=
  run_rows (by decide +kernel)

private theorem run20400 : Rows list3_1 20400 20600 :=
  run_rows (by decide +kernel)

private theorem run20600 : Rows list3_1 20600 20800 :=
  run_rows (by decide +kernel)

private theorem run20800 : Rows list3_1 20800 21000 :=
  run_rows (by decide +kernel)

private theorem run21000 : Rows list3_1 21000 21200 :=
  run_rows (by decide +kernel)

private theorem run21200 : Rows list3_1 21200 21400 :=
  run_rows (by decide +kernel)

private theorem run21400 : Rows list3_1 21400 21600 :=
  run_rows (by decide +kernel)

private theorem run21600 : Rows list3_1 21600 21800 :=
  run_rows (by decide +kernel)

private theorem run21800 : Rows list3_1 21800 22000 :=
  run_rows (by decide +kernel)

private theorem run22000 : Rows list3_1 22000 22200 :=
  run_rows (by decide +kernel)

private theorem run22200 : Rows list3_1 22200 22400 :=
  run_rows (by decide +kernel)

private theorem run22400 : Rows list3_1 22400 22600 :=
  run_rows (by decide +kernel)

private theorem run22600 : Rows list3_1 22600 22800 :=
  run_rows (by decide +kernel)

private theorem run22800 : Rows list3_1 22800 23000 :=
  run_rows (by decide +kernel)

private theorem run23000 : Rows list3_1 23000 23200 :=
  run_rows (by decide +kernel)

private theorem run23200 : Rows list3_1 23200 23400 :=
  run_rows (by decide +kernel)

private theorem run23400 : Rows list3_1 23400 23600 :=
  run_rows (by decide +kernel)

private theorem run23600 : Rows list3_1 23600 23800 :=
  run_rows (by decide +kernel)

private theorem run23800 : Rows list3_1 23800 24000 :=
  run_rows (by decide +kernel)

private theorem run24000 : Rows list3_1 24000 24200 :=
  run_rows (by decide +kernel)

private theorem run24200 : Rows list3_1 24200 24400 :=
  run_rows (by decide +kernel)

private theorem run24400 : Rows list3_1 24400 24600 :=
  run_rows (by decide +kernel)

private theorem run24600 : Rows list3_1 24600 24800 :=
  run_rows (by decide +kernel)

private theorem run24800 : Rows list3_1 24800 25000 :=
  run_rows (by decide +kernel)

private theorem run25000 : Rows list3_1 25000 25200 :=
  run_rows (by decide +kernel)

private theorem run25200 : Rows list3_1 25200 25400 :=
  run_rows (by decide +kernel)

private theorem run25400 : Rows list3_1 25400 25600 :=
  run_rows (by decide +kernel)

private theorem run25600 : Rows list3_1 25600 25800 :=
  run_rows (by decide +kernel)

private theorem run25800 : Rows list3_1 25800 26000 :=
  run_rows (by decide +kernel)

private theorem run26000 : Rows list3_1 26000 26200 :=
  run_rows (by decide +kernel)

private theorem run26200 : Rows list3_1 26200 26400 :=
  run_rows (by decide +kernel)

private theorem run26400 : Rows list3_1 26400 26600 :=
  run_rows (by decide +kernel)

private theorem run26600 : Rows list3_1 26600 26800 :=
  run_rows (by decide +kernel)

private theorem run26800 : Rows list3_1 26800 27000 :=
  run_rows (by decide +kernel)

private theorem run27000 : Rows list3_1 27000 27200 :=
  run_rows (by decide +kernel)

private theorem run27200 : Rows list3_1 27200 27400 :=
  run_rows (by decide +kernel)

private theorem run27400 : Rows list3_1 27400 27600 :=
  run_rows (by decide +kernel)

private theorem run27600 : Rows list3_1 27600 27800 :=
  run_rows (by decide +kernel)

private theorem run27800 : Rows list3_1 27800 28000 :=
  run_rows (by decide +kernel)

private theorem run28000 : Rows list3_1 28000 28200 :=
  run_rows (by decide +kernel)

private theorem run28200 : Rows list3_1 28200 28400 :=
  run_rows (by decide +kernel)

private theorem run28400 : Rows list3_1 28400 28600 :=
  run_rows (by decide +kernel)

private theorem run28600 : Rows list3_1 28600 28800 :=
  run_rows (by decide +kernel)

private theorem run28800 : Rows list3_1 28800 29000 :=
  run_rows (by decide +kernel)

private theorem run29000 : Rows list3_1 29000 29200 :=
  run_rows (by decide +kernel)

private theorem run29200 : Rows list3_1 29200 29400 :=
  run_rows (by decide +kernel)

private theorem run29400 : Rows list3_1 29400 29600 :=
  run_rows (by decide +kernel)

private theorem run29600 : Rows list3_1 29600 29800 :=
  run_rows (by decide +kernel)

private theorem run29800 : Rows list3_1 29800 30000 :=
  run_rows (by decide +kernel)

private theorem block20000 : Rows list3_1 20000 30000 :=
  (Rows.join (Rows.join (Rows.join (Rows.join (Rows.join run20000 (Rows.join run20200 run20400)) (Rows.join run20600 (Rows.join run20800 run21000))) (Rows.join (Rows.join run21200 (Rows.join run21400 run21600)) (Rows.join run21800 (Rows.join run22000 run22200)))) (Rows.join (Rows.join (Rows.join run22400 (Rows.join run22600 run22800)) (Rows.join run23000 (Rows.join run23200 run23400))) (Rows.join (Rows.join run23600 (Rows.join run23800 run24000)) (Rows.join (Rows.join run24200 run24400) (Rows.join run24600 run24800))))) (Rows.join (Rows.join (Rows.join (Rows.join run25000 (Rows.join run25200 run25400)) (Rows.join run25600 (Rows.join run25800 run26000))) (Rows.join (Rows.join run26200 (Rows.join run26400 run26600)) (Rows.join run26800 (Rows.join run27000 run27200)))) (Rows.join (Rows.join (Rows.join run27400 (Rows.join run27600 run27800)) (Rows.join run28000 (Rows.join run28200 run28400))) (Rows.join (Rows.join run28600 (Rows.join run28800 run29000)) (Rows.join (Rows.join run29200 run29400) (Rows.join run29600 run29800))))))

private theorem run30000 : Rows list3_1 30000 30200 :=
  run_rows (by decide +kernel)

private theorem run30200 : Rows list3_1 30200 30400 :=
  run_rows (by decide +kernel)

private theorem run30400 : Rows list3_1 30400 30600 :=
  run_rows (by decide +kernel)

private theorem run30600 : Rows list3_1 30600 30800 :=
  run_rows (by decide +kernel)

private theorem run30800 : Rows list3_1 30800 31000 :=
  run_rows (by decide +kernel)

private theorem run31000 : Rows list3_1 31000 31200 :=
  run_rows (by decide +kernel)

private theorem run31200 : Rows list3_1 31200 31400 :=
  run_rows (by decide +kernel)

private theorem run31400 : Rows list3_1 31400 31600 :=
  run_rows (by decide +kernel)

private theorem run31600 : Rows list3_1 31600 31800 :=
  run_rows (by decide +kernel)

private theorem run31800 : Rows list3_1 31800 32000 :=
  run_rows (by decide +kernel)

private theorem run32000 : Rows list3_1 32000 32200 :=
  run_rows (by decide +kernel)

private theorem run32200 : Rows list3_1 32200 32400 :=
  run_rows (by decide +kernel)

private theorem run32400 : Rows list3_1 32400 32600 :=
  run_rows (by decide +kernel)

private theorem run32600 : Rows list3_1 32600 32800 :=
  run_rows (by decide +kernel)

private theorem run32800 : Rows list3_1 32800 33000 :=
  run_rows (by decide +kernel)

private theorem run33000 : Rows list3_1 33000 33200 :=
  run_rows (by decide +kernel)

private theorem run33200 : Rows list3_1 33200 33400 :=
  run_rows (by decide +kernel)

private theorem run33400 : Rows list3_1 33400 33600 :=
  run_rows (by decide +kernel)

private theorem run33600 : Rows list3_1 33600 33800 :=
  run_rows (by decide +kernel)

private theorem run33800 : Rows list3_1 33800 34000 :=
  run_rows (by decide +kernel)

private theorem run34000 : Rows list3_1 34000 34200 :=
  run_rows (by decide +kernel)

private theorem run34200 : Rows list3_1 34200 34400 :=
  run_rows (by decide +kernel)

private theorem run34400 : Rows list3_1 34400 34600 :=
  run_rows (by decide +kernel)

private theorem run34600 : Rows list3_1 34600 34800 :=
  run_rows (by decide +kernel)

private theorem run34800 : Rows list3_1 34800 35000 :=
  run_rows (by decide +kernel)

private theorem run35000 : Rows list3_1 35000 35200 :=
  run_rows (by decide +kernel)

private theorem run35200 : Rows list3_1 35200 35400 :=
  run_rows (by decide +kernel)

private theorem run35400 : Rows list3_1 35400 35600 :=
  run_rows (by decide +kernel)

private theorem run35600 : Rows list3_1 35600 35800 :=
  run_rows (by decide +kernel)

private theorem run35800 : Rows list3_1 35800 36000 :=
  run_rows (by decide +kernel)

private theorem run36000 : Rows list3_1 36000 36200 :=
  run_rows (by decide +kernel)

private theorem run36200 : Rows list3_1 36200 36400 :=
  run_rows (by decide +kernel)

private theorem run36400 : Rows list3_1 36400 36600 :=
  run_rows (by decide +kernel)

private theorem run36600 : Rows list3_1 36600 36800 :=
  run_rows (by decide +kernel)

private theorem run36800 : Rows list3_1 36800 37000 :=
  run_rows (by decide +kernel)

private theorem run37000 : Rows list3_1 37000 37200 :=
  run_rows (by decide +kernel)

private theorem run37200 : Rows list3_1 37200 37400 :=
  run_rows (by decide +kernel)

private theorem run37400 : Rows list3_1 37400 37600 :=
  run_rows (by decide +kernel)

private theorem run37600 : Rows list3_1 37600 37800 :=
  run_rows (by decide +kernel)

private theorem run37800 : Rows list3_1 37800 38000 :=
  run_rows (by decide +kernel)

private theorem run38000 : Rows list3_1 38000 38200 :=
  run_rows (by decide +kernel)

private theorem run38200 : Rows list3_1 38200 38400 :=
  run_rows (by decide +kernel)

private theorem run38400 : Rows list3_1 38400 38600 :=
  run_rows (by decide +kernel)

private theorem run38600 : Rows list3_1 38600 38800 :=
  run_rows (by decide +kernel)

private theorem run38800 : Rows list3_1 38800 39000 :=
  run_rows (by decide +kernel)

private theorem run39000 : Rows list3_1 39000 39200 :=
  run_rows (by decide +kernel)

private theorem run39200 : Rows list3_1 39200 39400 :=
  run_rows (by decide +kernel)

private theorem run39400 : Rows list3_1 39400 39600 :=
  run_rows (by decide +kernel)

private theorem run39600 : Rows list3_1 39600 39800 :=
  run_rows (by decide +kernel)

private theorem run39800 : Rows list3_1 39800 40000 :=
  run_rows (by decide +kernel)

private theorem block30000 : Rows list3_1 30000 40000 :=
  (Rows.join (Rows.join (Rows.join (Rows.join (Rows.join run30000 (Rows.join run30200 run30400)) (Rows.join run30600 (Rows.join run30800 run31000))) (Rows.join (Rows.join run31200 (Rows.join run31400 run31600)) (Rows.join run31800 (Rows.join run32000 run32200)))) (Rows.join (Rows.join (Rows.join run32400 (Rows.join run32600 run32800)) (Rows.join run33000 (Rows.join run33200 run33400))) (Rows.join (Rows.join run33600 (Rows.join run33800 run34000)) (Rows.join (Rows.join run34200 run34400) (Rows.join run34600 run34800))))) (Rows.join (Rows.join (Rows.join (Rows.join run35000 (Rows.join run35200 run35400)) (Rows.join run35600 (Rows.join run35800 run36000))) (Rows.join (Rows.join run36200 (Rows.join run36400 run36600)) (Rows.join run36800 (Rows.join run37000 run37200)))) (Rows.join (Rows.join (Rows.join run37400 (Rows.join run37600 run37800)) (Rows.join run38000 (Rows.join run38200 run38400))) (Rows.join (Rows.join run38600 (Rows.join run38800 run39000)) (Rows.join (Rows.join run39200 run39400) (Rows.join run39600 run39800))))))

private theorem run40000 : Rows list3_1 40000 40200 :=
  run_rows (by decide +kernel)

private theorem run40200 : Rows list3_1 40200 40400 :=
  run_rows (by decide +kernel)

private theorem run40400 : Rows list3_1 40400 40600 :=
  run_rows (by decide +kernel)

private theorem run40600 : Rows list3_1 40600 40800 :=
  run_rows (by decide +kernel)

private theorem run40800 : Rows list3_1 40800 41000 :=
  run_rows (by decide +kernel)

private theorem run41000 : Rows list3_1 41000 41200 :=
  run_rows (by decide +kernel)

private theorem run41200 : Rows list3_1 41200 41400 :=
  run_rows (by decide +kernel)

private theorem run41400 : Rows list3_1 41400 41600 :=
  run_rows (by decide +kernel)

private theorem run41600 : Rows list3_1 41600 41800 :=
  run_rows (by decide +kernel)

private theorem run41800 : Rows list3_1 41800 42000 :=
  run_rows (by decide +kernel)

private theorem run42000 : Rows list3_1 42000 42200 :=
  run_rows (by decide +kernel)

private theorem run42200 : Rows list3_1 42200 42400 :=
  run_rows (by decide +kernel)

private theorem run42400 : Rows list3_1 42400 42600 :=
  run_rows (by decide +kernel)

private theorem run42600 : Rows list3_1 42600 42800 :=
  run_rows (by decide +kernel)

private theorem run42800 : Rows list3_1 42800 43000 :=
  run_rows (by decide +kernel)

private theorem run43000 : Rows list3_1 43000 43200 :=
  run_rows (by decide +kernel)

private theorem run43200 : Rows list3_1 43200 43400 :=
  run_rows (by decide +kernel)

private theorem run43400 : Rows list3_1 43400 43600 :=
  run_rows (by decide +kernel)

private theorem run43600 : Rows list3_1 43600 43800 :=
  run_rows (by decide +kernel)

private theorem run43800 : Rows list3_1 43800 44000 :=
  run_rows (by decide +kernel)

private theorem run44000 : Rows list3_1 44000 44200 :=
  run_rows (by decide +kernel)

private theorem run44200 : Rows list3_1 44200 44400 :=
  run_rows (by decide +kernel)

private theorem run44400 : Rows list3_1 44400 44600 :=
  run_rows (by decide +kernel)

private theorem run44600 : Rows list3_1 44600 44800 :=
  run_rows (by decide +kernel)

private theorem run44800 : Rows list3_1 44800 45000 :=
  run_rows (by decide +kernel)

private theorem run45000 : Rows list3_1 45000 45200 :=
  run_rows (by decide +kernel)

private theorem run45200 : Rows list3_1 45200 45400 :=
  run_rows (by decide +kernel)

private theorem run45400 : Rows list3_1 45400 45600 :=
  run_rows (by decide +kernel)

private theorem run45600 : Rows list3_1 45600 45800 :=
  run_rows (by decide +kernel)

private theorem run45800 : Rows list3_1 45800 46000 :=
  run_rows (by decide +kernel)

private theorem run46000 : Rows list3_1 46000 46200 :=
  run_rows (by decide +kernel)

private theorem run46200 : Rows list3_1 46200 46400 :=
  run_rows (by decide +kernel)

private theorem run46400 : Rows list3_1 46400 46600 :=
  run_rows (by decide +kernel)

private theorem run46600 : Rows list3_1 46600 46800 :=
  run_rows (by decide +kernel)

private theorem run46800 : Rows list3_1 46800 47000 :=
  run_rows (by decide +kernel)

private theorem run47000 : Rows list3_1 47000 47200 :=
  run_rows (by decide +kernel)

private theorem run47200 : Rows list3_1 47200 47400 :=
  run_rows (by decide +kernel)

private theorem run47400 : Rows list3_1 47400 47600 :=
  run_rows (by decide +kernel)

private theorem run47600 : Rows list3_1 47600 47800 :=
  run_rows (by decide +kernel)

private theorem run47800 : Rows list3_1 47800 48000 :=
  run_rows (by decide +kernel)

private theorem run48000 : Rows list3_1 48000 48200 :=
  run_rows (by decide +kernel)

private theorem run48200 : Rows list3_1 48200 48400 :=
  run_rows (by decide +kernel)

private theorem run48400 : Rows list3_1 48400 48600 :=
  run_rows (by decide +kernel)

private theorem run48600 : Rows list3_1 48600 48800 :=
  run_rows (by decide +kernel)

private theorem run48800 : Rows list3_1 48800 49000 :=
  run_rows (by decide +kernel)

private theorem run49000 : Rows list3_1 49000 49200 :=
  run_rows (by decide +kernel)

private theorem run49200 : Rows list3_1 49200 49400 :=
  run_rows (by decide +kernel)

private theorem run49400 : Rows list3_1 49400 49600 :=
  run_rows (by decide +kernel)

private theorem run49600 : Rows list3_1 49600 49800 :=
  run_rows (by decide +kernel)

private theorem run49800 : Rows list3_1 49800 50000 :=
  run_rows (by decide +kernel)

private theorem block40000 : Rows list3_1 40000 50000 :=
  (Rows.join (Rows.join (Rows.join (Rows.join (Rows.join run40000 (Rows.join run40200 run40400)) (Rows.join run40600 (Rows.join run40800 run41000))) (Rows.join (Rows.join run41200 (Rows.join run41400 run41600)) (Rows.join run41800 (Rows.join run42000 run42200)))) (Rows.join (Rows.join (Rows.join run42400 (Rows.join run42600 run42800)) (Rows.join run43000 (Rows.join run43200 run43400))) (Rows.join (Rows.join run43600 (Rows.join run43800 run44000)) (Rows.join (Rows.join run44200 run44400) (Rows.join run44600 run44800))))) (Rows.join (Rows.join (Rows.join (Rows.join run45000 (Rows.join run45200 run45400)) (Rows.join run45600 (Rows.join run45800 run46000))) (Rows.join (Rows.join run46200 (Rows.join run46400 run46600)) (Rows.join run46800 (Rows.join run47000 run47200)))) (Rows.join (Rows.join (Rows.join run47400 (Rows.join run47600 run47800)) (Rows.join run48000 (Rows.join run48200 run48400))) (Rows.join (Rows.join run48600 (Rows.join run48800 run49000)) (Rows.join (Rows.join run49200 run49400) (Rows.join run49600 run49800))))))

private theorem run50000 : Rows list3_1 50000 50200 :=
  run_rows (by decide +kernel)

private theorem run50200 : Rows list3_1 50200 50400 :=
  run_rows (by decide +kernel)

private theorem run50400 : Rows list3_1 50400 50600 :=
  run_rows (by decide +kernel)

private theorem run50600 : Rows list3_1 50600 50800 :=
  run_rows (by decide +kernel)

private theorem run50800 : Rows list3_1 50800 51000 :=
  run_rows (by decide +kernel)

private theorem run51000 : Rows list3_1 51000 51200 :=
  run_rows (by decide +kernel)

private theorem run51200 : Rows list3_1 51200 51400 :=
  run_rows (by decide +kernel)

private theorem run51400 : Rows list3_1 51400 51600 :=
  run_rows (by decide +kernel)

private theorem run51600 : Rows list3_1 51600 51800 :=
  run_rows (by decide +kernel)

private theorem run51800 : Rows list3_1 51800 52000 :=
  run_rows (by decide +kernel)

private theorem run52000 : Rows list3_1 52000 52200 :=
  run_rows (by decide +kernel)

private theorem run52200 : Rows list3_1 52200 52400 :=
  run_rows (by decide +kernel)

private theorem run52400 : Rows list3_1 52400 52600 :=
  run_rows (by decide +kernel)

private theorem run52600 : Rows list3_1 52600 52800 :=
  run_rows (by decide +kernel)

private theorem run52800 : Rows list3_1 52800 53000 :=
  run_rows (by decide +kernel)

private theorem run53000 : Rows list3_1 53000 53200 :=
  run_rows (by decide +kernel)

private theorem run53200 : Rows list3_1 53200 53400 :=
  run_rows (by decide +kernel)

private theorem run53400 : Rows list3_1 53400 53600 :=
  run_rows (by decide +kernel)

private theorem run53600 : Rows list3_1 53600 53800 :=
  run_rows (by decide +kernel)

private theorem run53800 : Rows list3_1 53800 54000 :=
  run_rows (by decide +kernel)

private theorem run54000 : Rows list3_1 54000 54200 :=
  run_rows (by decide +kernel)

private theorem run54200 : Rows list3_1 54200 54400 :=
  run_rows (by decide +kernel)

private theorem run54400 : Rows list3_1 54400 54600 :=
  run_rows (by decide +kernel)

private theorem run54600 : Rows list3_1 54600 54800 :=
  run_rows (by decide +kernel)

private theorem run54800 : Rows list3_1 54800 55000 :=
  run_rows (by decide +kernel)

private theorem run55000 : Rows list3_1 55000 55200 :=
  run_rows (by decide +kernel)

private theorem run55200 : Rows list3_1 55200 55400 :=
  run_rows (by decide +kernel)

private theorem run55400 : Rows list3_1 55400 55600 :=
  run_rows (by decide +kernel)

private theorem run55600 : Rows list3_1 55600 55800 :=
  run_rows (by decide +kernel)

private theorem run55800 : Rows list3_1 55800 56000 :=
  run_rows (by decide +kernel)

private theorem run56000 : Rows list3_1 56000 56200 :=
  run_rows (by decide +kernel)

private theorem run56200 : Rows list3_1 56200 56400 :=
  run_rows (by decide +kernel)

private theorem run56400 : Rows list3_1 56400 56600 :=
  run_rows (by decide +kernel)

private theorem run56600 : Rows list3_1 56600 56800 :=
  run_rows (by decide +kernel)

private theorem run56800 : Rows list3_1 56800 57000 :=
  run_rows (by decide +kernel)

private theorem run57000 : Rows list3_1 57000 57200 :=
  run_rows (by decide +kernel)

private theorem run57200 : Rows list3_1 57200 57400 :=
  run_rows (by decide +kernel)

private theorem run57400 : Rows list3_1 57400 57600 :=
  run_rows (by decide +kernel)

private theorem run57600 : Rows list3_1 57600 57800 :=
  run_rows (by decide +kernel)

private theorem run57800 : Rows list3_1 57800 58000 :=
  run_rows (by decide +kernel)

private theorem run58000 : Rows list3_1 58000 58200 :=
  run_rows (by decide +kernel)

private theorem run58200 : Rows list3_1 58200 58400 :=
  run_rows (by decide +kernel)

private theorem run58400 : Rows list3_1 58400 58600 :=
  run_rows (by decide +kernel)

private theorem run58600 : Rows list3_1 58600 58800 :=
  run_rows (by decide +kernel)

private theorem run58800 : Rows list3_1 58800 59000 :=
  run_rows (by decide +kernel)

private theorem run59000 : Rows list3_1 59000 59200 :=
  run_rows (by decide +kernel)

private theorem run59200 : Rows list3_1 59200 59400 :=
  run_rows (by decide +kernel)

private theorem run59400 : Rows list3_1 59400 59600 :=
  run_rows (by decide +kernel)

private theorem run59600 : Rows list3_1 59600 59800 :=
  run_rows (by decide +kernel)

private theorem run59800 : Rows list3_1 59800 60000 :=
  run_rows (by decide +kernel)

private theorem block50000 : Rows list3_1 50000 60000 :=
  (Rows.join (Rows.join (Rows.join (Rows.join (Rows.join run50000 (Rows.join run50200 run50400)) (Rows.join run50600 (Rows.join run50800 run51000))) (Rows.join (Rows.join run51200 (Rows.join run51400 run51600)) (Rows.join run51800 (Rows.join run52000 run52200)))) (Rows.join (Rows.join (Rows.join run52400 (Rows.join run52600 run52800)) (Rows.join run53000 (Rows.join run53200 run53400))) (Rows.join (Rows.join run53600 (Rows.join run53800 run54000)) (Rows.join (Rows.join run54200 run54400) (Rows.join run54600 run54800))))) (Rows.join (Rows.join (Rows.join (Rows.join run55000 (Rows.join run55200 run55400)) (Rows.join run55600 (Rows.join run55800 run56000))) (Rows.join (Rows.join run56200 (Rows.join run56400 run56600)) (Rows.join run56800 (Rows.join run57000 run57200)))) (Rows.join (Rows.join (Rows.join run57400 (Rows.join run57600 run57800)) (Rows.join run58000 (Rows.join run58200 run58400))) (Rows.join (Rows.join run58600 (Rows.join run58800 run59000)) (Rows.join (Rows.join run59200 run59400) (Rows.join run59600 run59800))))))

private theorem run60000 : Rows list3_1 60000 60200 :=
  run_rows (by decide +kernel)

private theorem run60200 : Rows list3_1 60200 60400 :=
  run_rows (by decide +kernel)

private theorem run60400 : Rows list3_1 60400 60600 :=
  run_rows (by decide +kernel)

private theorem run60600 : Rows list3_1 60600 60800 :=
  run_rows (by decide +kernel)

private theorem run60800 : Rows list3_1 60800 61000 :=
  run_rows (by decide +kernel)

private theorem run61000 : Rows list3_1 61000 61200 :=
  run_rows (by decide +kernel)

private theorem run61200 : Rows list3_1 61200 61400 :=
  run_rows (by decide +kernel)

private theorem run61400 : Rows list3_1 61400 61600 :=
  run_rows (by decide +kernel)

private theorem run61600 : Rows list3_1 61600 61800 :=
  run_rows (by decide +kernel)

private theorem run61800 : Rows list3_1 61800 62000 :=
  run_rows (by decide +kernel)

private theorem run62000 : Rows list3_1 62000 62200 :=
  run_rows (by decide +kernel)

private theorem run62200 : Rows list3_1 62200 62400 :=
  run_rows (by decide +kernel)

private theorem run62400 : Rows list3_1 62400 62600 :=
  run_rows (by decide +kernel)

private theorem run62600 : Rows list3_1 62600 62800 :=
  run_rows (by decide +kernel)

private theorem run62800 : Rows list3_1 62800 63000 :=
  run_rows (by decide +kernel)

private theorem run63000 : Rows list3_1 63000 63200 :=
  run_rows (by decide +kernel)

private theorem run63200 : Rows list3_1 63200 63400 :=
  run_rows (by decide +kernel)

private theorem run63400 : Rows list3_1 63400 63600 :=
  run_rows (by decide +kernel)

private theorem run63600 : Rows list3_1 63600 63800 :=
  run_rows (by decide +kernel)

private theorem run63800 : Rows list3_1 63800 64000 :=
  run_rows (by decide +kernel)

private theorem run64000 : Rows list3_1 64000 64200 :=
  run_rows (by decide +kernel)

private theorem run64200 : Rows list3_1 64200 64400 :=
  run_rows (by decide +kernel)

private theorem run64400 : Rows list3_1 64400 64600 :=
  run_rows (by decide +kernel)

private theorem run64600 : Rows list3_1 64600 64800 :=
  run_rows (by decide +kernel)

private theorem run64800 : Rows list3_1 64800 65000 :=
  run_rows (by decide +kernel)

private theorem run65000 : Rows list3_1 65000 65200 :=
  run_rows (by decide +kernel)

private theorem run65200 : Rows list3_1 65200 65400 :=
  run_rows (by decide +kernel)

private theorem run65400 : Rows list3_1 65400 65600 :=
  run_rows (by decide +kernel)

private theorem run65600 : Rows list3_1 65600 65800 :=
  run_rows (by decide +kernel)

private theorem run65800 : Rows list3_1 65800 66000 :=
  run_rows (by decide +kernel)

private theorem run66000 : Rows list3_1 66000 66200 :=
  run_rows (by decide +kernel)

private theorem run66200 : Rows list3_1 66200 66400 :=
  run_rows (by decide +kernel)

private theorem run66400 : Rows list3_1 66400 66600 :=
  run_rows (by decide +kernel)

private theorem run66600 : Rows list3_1 66600 66800 :=
  run_rows (by decide +kernel)

private theorem run66800 : Rows list3_1 66800 67000 :=
  run_rows (by decide +kernel)

private theorem run67000 : Rows list3_1 67000 67200 :=
  run_rows (by decide +kernel)

private theorem run67200 : Rows list3_1 67200 67400 :=
  run_rows (by decide +kernel)

private theorem run67400 : Rows list3_1 67400 67600 :=
  run_rows (by decide +kernel)

private theorem run67600 : Rows list3_1 67600 67800 :=
  run_rows (by decide +kernel)

private theorem run67800 : Rows list3_1 67800 68000 :=
  run_rows (by decide +kernel)

private theorem run68000 : Rows list3_1 68000 68200 :=
  run_rows (by decide +kernel)

private theorem run68200 : Rows list3_1 68200 68400 :=
  run_rows (by decide +kernel)

private theorem run68400 : Rows list3_1 68400 68600 :=
  run_rows (by decide +kernel)

private theorem run68600 : Rows list3_1 68600 68800 :=
  run_rows (by decide +kernel)

private theorem run68800 : Rows list3_1 68800 69000 :=
  run_rows (by decide +kernel)

private theorem run69000 : Rows list3_1 69000 69200 :=
  run_rows (by decide +kernel)

private theorem run69200 : Rows list3_1 69200 69400 :=
  run_rows (by decide +kernel)

private theorem run69400 : Rows list3_1 69400 69600 :=
  run_rows (by decide +kernel)

private theorem run69600 : Rows list3_1 69600 69800 :=
  run_rows (by decide +kernel)

private theorem run69800 : Rows list3_1 69800 70000 :=
  run_rows (by decide +kernel)

private theorem block60000 : Rows list3_1 60000 70000 :=
  (Rows.join (Rows.join (Rows.join (Rows.join (Rows.join run60000 (Rows.join run60200 run60400)) (Rows.join run60600 (Rows.join run60800 run61000))) (Rows.join (Rows.join run61200 (Rows.join run61400 run61600)) (Rows.join run61800 (Rows.join run62000 run62200)))) (Rows.join (Rows.join (Rows.join run62400 (Rows.join run62600 run62800)) (Rows.join run63000 (Rows.join run63200 run63400))) (Rows.join (Rows.join run63600 (Rows.join run63800 run64000)) (Rows.join (Rows.join run64200 run64400) (Rows.join run64600 run64800))))) (Rows.join (Rows.join (Rows.join (Rows.join run65000 (Rows.join run65200 run65400)) (Rows.join run65600 (Rows.join run65800 run66000))) (Rows.join (Rows.join run66200 (Rows.join run66400 run66600)) (Rows.join run66800 (Rows.join run67000 run67200)))) (Rows.join (Rows.join (Rows.join run67400 (Rows.join run67600 run67800)) (Rows.join run68000 (Rows.join run68200 run68400))) (Rows.join (Rows.join run68600 (Rows.join run68800 run69000)) (Rows.join (Rows.join run69200 run69400) (Rows.join run69600 run69800))))))

private theorem run70000 : Rows list3_1 70000 70200 :=
  run_rows (by decide +kernel)

private theorem run70200 : Rows list3_1 70200 70400 :=
  run_rows (by decide +kernel)

private theorem run70400 : Rows list3_1 70400 70600 :=
  run_rows (by decide +kernel)

private theorem run70600 : Rows list3_1 70600 70800 :=
  run_rows (by decide +kernel)

private theorem run70800 : Rows list3_1 70800 71000 :=
  run_rows (by decide +kernel)

private theorem run71000 : Rows list3_1 71000 71200 :=
  run_rows (by decide +kernel)

private theorem run71200 : Rows list3_1 71200 71400 :=
  run_rows (by decide +kernel)

private theorem run71400 : Rows list3_1 71400 71600 :=
  run_rows (by decide +kernel)

private theorem run71600 : Rows list3_1 71600 71800 :=
  run_rows (by decide +kernel)

private theorem run71800 : Rows list3_1 71800 72000 :=
  run_rows (by decide +kernel)

private theorem run72000 : Rows list3_1 72000 72200 :=
  run_rows (by decide +kernel)

private theorem run72200 : Rows list3_1 72200 72400 :=
  run_rows (by decide +kernel)

private theorem run72400 : Rows list3_1 72400 72600 :=
  run_rows (by decide +kernel)

private theorem run72600 : Rows list3_1 72600 72800 :=
  run_rows (by decide +kernel)

private theorem run72800 : Rows list3_1 72800 73000 :=
  run_rows (by decide +kernel)

private theorem run73000 : Rows list3_1 73000 73200 :=
  run_rows (by decide +kernel)

private theorem run73200 : Rows list3_1 73200 73400 :=
  run_rows (by decide +kernel)

private theorem run73400 : Rows list3_1 73400 73600 :=
  run_rows (by decide +kernel)

private theorem run73600 : Rows list3_1 73600 73800 :=
  run_rows (by decide +kernel)

private theorem run73800 : Rows list3_1 73800 74000 :=
  run_rows (by decide +kernel)

private theorem run74000 : Rows list3_1 74000 74200 :=
  run_rows (by decide +kernel)

private theorem run74200 : Rows list3_1 74200 74400 :=
  run_rows (by decide +kernel)

private theorem run74400 : Rows list3_1 74400 74600 :=
  run_rows (by decide +kernel)

private theorem run74600 : Rows list3_1 74600 74800 :=
  run_rows (by decide +kernel)

private theorem run74800 : Rows list3_1 74800 75000 :=
  run_rows (by decide +kernel)

private theorem run75000 : Rows list3_1 75000 75200 :=
  run_rows (by decide +kernel)

private theorem run75200 : Rows list3_1 75200 75400 :=
  run_rows (by decide +kernel)

private theorem run75400 : Rows list3_1 75400 75600 :=
  run_rows (by decide +kernel)

private theorem run75600 : Rows list3_1 75600 75800 :=
  run_rows (by decide +kernel)

private theorem run75800 : Rows list3_1 75800 76000 :=
  run_rows (by decide +kernel)

private theorem run76000 : Rows list3_1 76000 76200 :=
  run_rows (by decide +kernel)

private theorem run76200 : Rows list3_1 76200 76400 :=
  run_rows (by decide +kernel)

private theorem run76400 : Rows list3_1 76400 76600 :=
  run_rows (by decide +kernel)

private theorem run76600 : Rows list3_1 76600 76800 :=
  run_rows (by decide +kernel)

private theorem run76800 : Rows list3_1 76800 77000 :=
  run_rows (by decide +kernel)

private theorem run77000 : Rows list3_1 77000 77200 :=
  run_rows (by decide +kernel)

private theorem run77200 : Rows list3_1 77200 77400 :=
  run_rows (by decide +kernel)

private theorem run77400 : Rows list3_1 77400 77600 :=
  run_rows (by decide +kernel)

private theorem run77600 : Rows list3_1 77600 77800 :=
  run_rows (by decide +kernel)

private theorem run77800 : Rows list3_1 77800 78000 :=
  run_rows (by decide +kernel)

private theorem run78000 : Rows list3_1 78000 78200 :=
  run_rows (by decide +kernel)

private theorem run78200 : Rows list3_1 78200 78400 :=
  run_rows (by decide +kernel)

private theorem run78400 : Rows list3_1 78400 78600 :=
  run_rows (by decide +kernel)

private theorem run78600 : Rows list3_1 78600 78800 :=
  run_rows (by decide +kernel)

private theorem run78800 : Rows list3_1 78800 79000 :=
  run_rows (by decide +kernel)

private theorem run79000 : Rows list3_1 79000 79200 :=
  run_rows (by decide +kernel)

private theorem run79200 : Rows list3_1 79200 79400 :=
  run_rows (by decide +kernel)

private theorem run79400 : Rows list3_1 79400 79600 :=
  run_rows (by decide +kernel)

private theorem run79600 : Rows list3_1 79600 79800 :=
  run_rows (by decide +kernel)

private theorem run79800 : Rows list3_1 79800 80000 :=
  run_rows (by decide +kernel)

private theorem block70000 : Rows list3_1 70000 80000 :=
  (Rows.join (Rows.join (Rows.join (Rows.join (Rows.join run70000 (Rows.join run70200 run70400)) (Rows.join run70600 (Rows.join run70800 run71000))) (Rows.join (Rows.join run71200 (Rows.join run71400 run71600)) (Rows.join run71800 (Rows.join run72000 run72200)))) (Rows.join (Rows.join (Rows.join run72400 (Rows.join run72600 run72800)) (Rows.join run73000 (Rows.join run73200 run73400))) (Rows.join (Rows.join run73600 (Rows.join run73800 run74000)) (Rows.join (Rows.join run74200 run74400) (Rows.join run74600 run74800))))) (Rows.join (Rows.join (Rows.join (Rows.join run75000 (Rows.join run75200 run75400)) (Rows.join run75600 (Rows.join run75800 run76000))) (Rows.join (Rows.join run76200 (Rows.join run76400 run76600)) (Rows.join run76800 (Rows.join run77000 run77200)))) (Rows.join (Rows.join (Rows.join run77400 (Rows.join run77600 run77800)) (Rows.join run78000 (Rows.join run78200 run78400))) (Rows.join (Rows.join run78600 (Rows.join run78800 run79000)) (Rows.join (Rows.join run79200 run79400) (Rows.join run79600 run79800))))))

private theorem run80000 : Rows list3_1 80000 80200 :=
  run_rows (by decide +kernel)

private theorem run80200 : Rows list3_1 80200 80400 :=
  run_rows (by decide +kernel)

private theorem run80400 : Rows list3_1 80400 80600 :=
  run_rows (by decide +kernel)

private theorem run80600 : Rows list3_1 80600 80800 :=
  run_rows (by decide +kernel)

private theorem run80800 : Rows list3_1 80800 81000 :=
  run_rows (by decide +kernel)

private theorem run81000 : Rows list3_1 81000 81200 :=
  run_rows (by decide +kernel)

private theorem run81200 : Rows list3_1 81200 81400 :=
  run_rows (by decide +kernel)

private theorem run81400 : Rows list3_1 81400 81600 :=
  run_rows (by decide +kernel)

private theorem run81600 : Rows list3_1 81600 81800 :=
  run_rows (by decide +kernel)

private theorem run81800 : Rows list3_1 81800 82000 :=
  run_rows (by decide +kernel)

private theorem run82000 : Rows list3_1 82000 82200 :=
  run_rows (by decide +kernel)

private theorem run82200 : Rows list3_1 82200 82400 :=
  run_rows (by decide +kernel)

private theorem run82400 : Rows list3_1 82400 82600 :=
  run_rows (by decide +kernel)

private theorem run82600 : Rows list3_1 82600 82800 :=
  run_rows (by decide +kernel)

private theorem run82800 : Rows list3_1 82800 83000 :=
  run_rows (by decide +kernel)

private theorem run83000 : Rows list3_1 83000 83200 :=
  run_rows (by decide +kernel)

private theorem run83200 : Rows list3_1 83200 83400 :=
  run_rows (by decide +kernel)

private theorem run83400 : Rows list3_1 83400 83600 :=
  run_rows (by decide +kernel)

private theorem run83600 : Rows list3_1 83600 83800 :=
  run_rows (by decide +kernel)

private theorem run83800 : Rows list3_1 83800 84000 :=
  run_rows (by decide +kernel)

private theorem run84000 : Rows list3_1 84000 84200 :=
  run_rows (by decide +kernel)

private theorem run84200 : Rows list3_1 84200 84400 :=
  run_rows (by decide +kernel)

private theorem run84400 : Rows list3_1 84400 84600 :=
  run_rows (by decide +kernel)

private theorem run84600 : Rows list3_1 84600 84800 :=
  run_rows (by decide +kernel)

private theorem run84800 : Rows list3_1 84800 85000 :=
  run_rows (by decide +kernel)

private theorem run85000 : Rows list3_1 85000 85200 :=
  run_rows (by decide +kernel)

private theorem run85200 : Rows list3_1 85200 85400 :=
  run_rows (by decide +kernel)

private theorem run85400 : Rows list3_1 85400 85600 :=
  run_rows (by decide +kernel)

private theorem run85600 : Rows list3_1 85600 85800 :=
  run_rows (by decide +kernel)

private theorem run85800 : Rows list3_1 85800 86000 :=
  run_rows (by decide +kernel)

private theorem run86000 : Rows list3_1 86000 86200 :=
  run_rows (by decide +kernel)

private theorem run86200 : Rows list3_1 86200 86400 :=
  run_rows (by decide +kernel)

private theorem run86400 : Rows list3_1 86400 86600 :=
  run_rows (by decide +kernel)

private theorem run86600 : Rows list3_1 86600 86800 :=
  run_rows (by decide +kernel)

private theorem run86800 : Rows list3_1 86800 87000 :=
  run_rows (by decide +kernel)

private theorem run87000 : Rows list3_1 87000 87200 :=
  run_rows (by decide +kernel)

private theorem run87200 : Rows list3_1 87200 87400 :=
  run_rows (by decide +kernel)

private theorem run87400 : Rows list3_1 87400 87600 :=
  run_rows (by decide +kernel)

private theorem run87600 : Rows list3_1 87600 87800 :=
  run_rows (by decide +kernel)

private theorem run87800 : Rows list3_1 87800 88000 :=
  run_rows (by decide +kernel)

private theorem run88000 : Rows list3_1 88000 88200 :=
  run_rows (by decide +kernel)

private theorem run88200 : Rows list3_1 88200 88400 :=
  run_rows (by decide +kernel)

private theorem run88400 : Rows list3_1 88400 88600 :=
  run_rows (by decide +kernel)

private theorem run88600 : Rows list3_1 88600 88800 :=
  run_rows (by decide +kernel)

private theorem run88800 : Rows list3_1 88800 89000 :=
  run_rows (by decide +kernel)

private theorem run89000 : Rows list3_1 89000 89200 :=
  run_rows (by decide +kernel)

private theorem run89200 : Rows list3_1 89200 89400 :=
  run_rows (by decide +kernel)

private theorem run89400 : Rows list3_1 89400 89600 :=
  run_rows (by decide +kernel)

private theorem run89600 : Rows list3_1 89600 89800 :=
  run_rows (by decide +kernel)

private theorem run89800 : Rows list3_1 89800 90000 :=
  run_rows (by decide +kernel)

private theorem block80000 : Rows list3_1 80000 90000 :=
  (Rows.join (Rows.join (Rows.join (Rows.join (Rows.join run80000 (Rows.join run80200 run80400)) (Rows.join run80600 (Rows.join run80800 run81000))) (Rows.join (Rows.join run81200 (Rows.join run81400 run81600)) (Rows.join run81800 (Rows.join run82000 run82200)))) (Rows.join (Rows.join (Rows.join run82400 (Rows.join run82600 run82800)) (Rows.join run83000 (Rows.join run83200 run83400))) (Rows.join (Rows.join run83600 (Rows.join run83800 run84000)) (Rows.join (Rows.join run84200 run84400) (Rows.join run84600 run84800))))) (Rows.join (Rows.join (Rows.join (Rows.join run85000 (Rows.join run85200 run85400)) (Rows.join run85600 (Rows.join run85800 run86000))) (Rows.join (Rows.join run86200 (Rows.join run86400 run86600)) (Rows.join run86800 (Rows.join run87000 run87200)))) (Rows.join (Rows.join (Rows.join run87400 (Rows.join run87600 run87800)) (Rows.join run88000 (Rows.join run88200 run88400))) (Rows.join (Rows.join run88600 (Rows.join run88800 run89000)) (Rows.join (Rows.join run89200 run89400) (Rows.join run89600 run89800))))))

private theorem run90000 : Rows list3_1 90000 90200 :=
  run_rows (by decide +kernel)

private theorem run90200 : Rows list3_1 90200 90400 :=
  run_rows (by decide +kernel)

private theorem run90400 : Rows list3_1 90400 90600 :=
  run_rows (by decide +kernel)

private theorem run90600 : Rows list3_1 90600 90800 :=
  run_rows (by decide +kernel)

private theorem run90800 : Rows list3_1 90800 91000 :=
  run_rows (by decide +kernel)

private theorem run91000 : Rows list3_1 91000 91200 :=
  run_rows (by decide +kernel)

private theorem run91200 : Rows list3_1 91200 91400 :=
  run_rows (by decide +kernel)

private theorem run91400 : Rows list3_1 91400 91600 :=
  run_rows (by decide +kernel)

private theorem run91600 : Rows list3_1 91600 91800 :=
  run_rows (by decide +kernel)

private theorem run91800 : Rows list3_1 91800 92000 :=
  run_rows (by decide +kernel)

private theorem run92000 : Rows list3_1 92000 92200 :=
  run_rows (by decide +kernel)

private theorem run92200 : Rows list3_1 92200 92400 :=
  run_rows (by decide +kernel)

private theorem run92400 : Rows list3_1 92400 92600 :=
  run_rows (by decide +kernel)

private theorem run92600 : Rows list3_1 92600 92800 :=
  run_rows (by decide +kernel)

private theorem run92800 : Rows list3_1 92800 93000 :=
  run_rows (by decide +kernel)

private theorem run93000 : Rows list3_1 93000 93200 :=
  run_rows (by decide +kernel)

private theorem run93200 : Rows list3_1 93200 93400 :=
  run_rows (by decide +kernel)

private theorem run93400 : Rows list3_1 93400 93600 :=
  run_rows (by decide +kernel)

private theorem run93600 : Rows list3_1 93600 93800 :=
  run_rows (by decide +kernel)

private theorem run93800 : Rows list3_1 93800 94000 :=
  run_rows (by decide +kernel)

private theorem run94000 : Rows list3_1 94000 94200 :=
  run_rows (by decide +kernel)

private theorem run94200 : Rows list3_1 94200 94400 :=
  run_rows (by decide +kernel)

private theorem run94400 : Rows list3_1 94400 94600 :=
  run_rows (by decide +kernel)

private theorem run94600 : Rows list3_1 94600 94800 :=
  run_rows (by decide +kernel)

private theorem run94800 : Rows list3_1 94800 95000 :=
  run_rows (by decide +kernel)

private theorem run95000 : Rows list3_1 95000 95200 :=
  run_rows (by decide +kernel)

private theorem run95200 : Rows list3_1 95200 95400 :=
  run_rows (by decide +kernel)

private theorem run95400 : Rows list3_1 95400 95600 :=
  run_rows (by decide +kernel)

private theorem run95600 : Rows list3_1 95600 95800 :=
  run_rows (by decide +kernel)

private theorem run95800 : Rows list3_1 95800 96000 :=
  run_rows (by decide +kernel)

private theorem run96000 : Rows list3_1 96000 96200 :=
  run_rows (by decide +kernel)

private theorem run96200 : Rows list3_1 96200 96400 :=
  run_rows (by decide +kernel)

private theorem run96400 : Rows list3_1 96400 96600 :=
  run_rows (by decide +kernel)

private theorem run96600 : Rows list3_1 96600 96800 :=
  run_rows (by decide +kernel)

private theorem run96800 : Rows list3_1 96800 97000 :=
  run_rows (by decide +kernel)

private theorem block90000 : Rows list3_1 90000 97000 :=
  (Rows.join (Rows.join (Rows.join (Rows.join (Rows.join run90000 run90200) (Rows.join run90400 run90600)) (Rows.join (Rows.join run90800 run91000) (Rows.join run91200 run91400))) (Rows.join (Rows.join (Rows.join run91600 run91800) (Rows.join run92000 run92200)) (Rows.join (Rows.join run92400 run92600) (Rows.join run92800 (Rows.join run93000 run93200))))) (Rows.join (Rows.join (Rows.join (Rows.join run93400 run93600) (Rows.join run93800 run94000)) (Rows.join (Rows.join run94200 run94400) (Rows.join run94600 (Rows.join run94800 run95000)))) (Rows.join (Rows.join (Rows.join run95200 run95400) (Rows.join run95600 run95800)) (Rows.join (Rows.join run96000 run96200) (Rows.join run96400 (Rows.join run96600 run96800))))))

theorem full3_1 : Rows list3_1 0 97000 :=
  (Rows.join (Rows.join (Rows.join block0 block10000) (Rows.join block20000 (Rows.join block30000 block40000))) (Rows.join (Rows.join block50000 block60000) (Rows.join block70000 (Rows.join block80000 block90000))))

end CyclotomicForms.Section8.SevenMask
