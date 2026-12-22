import CyclotomicForms.Section9.FifthComplete

/-! Composite exponents in the interval left by the prime-exponent scans.
The lifted roots and reconstruction inequalities are checked in the kernel. -/
namespace CyclotomicForms.Section9

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check25 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 25)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 25) : False := by
  have hb : |z| ≤ 1400 := by simpa [zCap] using hu
  rcases bases1400 hs hl hb with hz | hz
  · rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 80714474595052259709870642) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 9372099183335657719479492554669229611) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 8694430545135363199213217205876734837601) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 95624606678163811650095030909674176842445442) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 279708561598451181951271817104727386361196330) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 101) (k := 1) (u := 121311445126579641369503147245135470355180043145718) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 11) (k := 2) (u := 5387995632651792000218033916163186901904161380470694) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 131) (k := 1) (u := 80445116270779777212663331203929576519031375747105744) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 151) (k := 1) (u := 770452614026759850340083667289513592982546933850967244) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 181) (k := 1) (u := 152732044899574355496278115541384164928542068108720551967) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 191) (k := 1) (u := 574065443767849544813233948560439413206421125670237138769) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 211) (k := 1) (u := 5730648674554942829173117953688375642883427303055570625235) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 241) (k := 1) (u := 47123823413757135762462808803072096435717182286632033548253) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 251) (k := 1) (u := 485439292174032717722610258174757940823012476824668265314472) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 271) (k := 1) (u := 2765769812453255643659330238221096546539725429303094448767820) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 281) (k := 1) (u := 9598729449692452693853520698498868987277932735423762016715114) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 311) (k := 1) (u := 208399010065722597923491030499494472650518898176310196130987535) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 331) (k := 1) (u := 638468147624538710409182362658603416660608639183263083395122654) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 401) (k := 1) (u := 19308281344742157605834431769885911421187741876120069974512306022) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 421) (k := 1) (u := 333113775278563586530050486175006270101682303862933632396904796989) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 431) (k := 1) (u := 212050015254718215876429991657283810640465199470050246068917198498) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 461) (k := 1) (u := 2378320851042864969830635277838763082138818308242921770721314640235) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 491) (k := 1) (u := 13286494406386896836548809271213489699613592509388868928282523302050) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 521) (k := 1) (u := 76617988380342623068648374006253565084400776661772367373985971668653) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 541) (k := 1) (u := 96100146573968249369483151196126298739871428602204631290488672462930) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 571) (k := 1) (u := 817740521625240088327393827053553411833318022533119449435478252612829) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 601) (k := 1) (u := 2412445900038252114217655484938022266910354091514771439553672373936131) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 631) (k := 1) (u := 9810867928884903958708177309874730675102428562604324965528888470726543) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 641) (k := 1) (u := 10390402058496997176208390706892557996254885628704954162114110230745334) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 661) (k := 1) (u := 14006718637496474211816817329020225165873061112825459340321862217316005) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 691) (k := 1) (u := 6074957184058117074581176324429187925297671720557998700499407668214652) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 701) (k := 1) (u := 102341252825007556866263209638431212696958489957908343392026903878520520) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 751) (k := 1) (u := 668369860784512638126360669918045501358364455396864863000466327970654589) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 761) (k := 1) (u := 476457977153015132770266784802451584372918784020589129398558394722535027) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 811) (k := 1) (u := 3422984705820725585633010773194769501796984666996329608128032767918978686) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 821) (k := 1) (u := 2021215638587850907510971825783250817776736428888554811780401422285962636) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 881) (k := 1) (u := 38905771723435052327320265903495130236436908603199056999874969647851112675) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 911) (k := 1) (u := 84321837222143071597024957789851059491048208814539623253041657661095036762) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 941) (k := 1) (u := 51683734256841953082623644785283140661088757008664135276712302559382808629) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 2) (u := 46719308223438279389345759910543338802048038114537428507080281908948012722) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 971) (k := 1) (u := 203922634288722085670746484455452267875605778159324143594262837933701738736) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 991) (k := 1) (u := 475941149719148150072259066779921980023068539825264059662085841882861784005) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1021) (k := 1) (u := 1677394122443060743013699494414414387190957650341791463221638236666228155009) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1031) (k := 1) (u := 878462832218298363588620235410764768393890937042893086757285067182633566767) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1051) (k := 1) (u := 1818391223893556205548019281743412486508843483956233850058946860605004980274) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1061) (k := 1) (u := 3405610028245009227596967798789036399233508514349232755270088012891647214755) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1091) (k := 1) (u := 6637116541587649730091681178136175717289447495728623617686474147437355923635) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1151) (k := 1) (u := 15297310490465777739335744561605555336167593945106528165519739465674078105611) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1171) (k := 1) (u := 46030045806454625987939268955952669266453001261443455494382999780466996837248) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1181) (k := 1) (u := 17810894721057572471499789764802428932271972392915952897546555020834086494502) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1201) (k := 1) (u := 66426304132859835720082531693082331746400515717201728134394510423998475892132) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1231) (k := 1) (u := 159614613155673881675800697020227785811299609248226154597576193946789855816561) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1291) (k := 1) (u := 118170941464211046661024373776184158969387274238160541855386741650821866569726) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1301) (k := 1) (u := 211420633421817719735070812926106778604510089159995783815143317192344728898137) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1321) (k := 1) (u := 660021570283091978533707414777496562362133135118457595575291849031402361446513) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 11) (k := 3) (u := 1256568226017657067275234714817677271587643835848267408841198965900036656689872) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1361) (k := 1) (u := 1136977483571144675723864422341697904458702916936395919042450621330563283455498) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1381) (k := 1) (u := 2540108286583275402354195019245251725208383079487064601140051529155718310777576) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rcases hz with hz | hz | hz | hz | hz | hz
    · apply exclude_two_primes (p := 11) (r := 31)
        (u := 80714474595052259709870642)
        (v := 9372099183335657719479492554669229611)
        (c := 153627655299029405912006166180864080866373819788319703553581115)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 41)
        (u := 80714474595052259709870642)
        (v := 8694430545135363199213217205876734837601)
        (c := 88051807317375121550538235540942002701034813381500410544359587211)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 61)
        (u := 80714474595052259709870642)
        (v := 95624606678163811650095030909674176842445442)
        (c := 3327536864978510006361054907291646107133675625139165031571095187194740)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 71)
        (u := 80714474595052259709870642)
        (v := 279708561598451181951271817104727386361196330)
        (c := 1012896693865378948203558202517227833801922774747221609933042502216101501)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 101)
        (u := 80714474595052259709870642)
        (v := 121311445126579641369503147245135470355180043145718)
        (c := 10262129386007704825315388494820462408289652575302802616461150985809375984794)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 31) (r := 41)
        (u := 9372099183335657719479492554669229611)
        (v := 8694430545135363199213217205876734837601)
        (c := 291455935125134559928735355147655029958819407269569580775536363821067130154571)
        hs hy (by norm_num [hz]) <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check26 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 26)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 26) : False := by
  have hb : |z| ≤ 1400 := by simpa [zCap] using hu
  rcases bases1400 hs hl hb with hz | hz
  · rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 189061534028935981751700893) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 9372099183335657719479492554669229611) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 300924198808064047486751200571433746371615) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 6972099440576299970871657497515551423720549458) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 975334215536762355260134075501234172283262655631) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 101) (k := 1) (u := 9483065008752385020596592961123382297532593162328291) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 11) (k := 2) (u := 780167624638640880944216907452528098499186278696188760) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 131) (k := 1) (u := 2217041062479670248312500956322910860018756954088937019) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 151) (k := 1) (u := 770452614026759850340083667289513592982546933850967244) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 181) (k := 1) (u := 31139936268108283347393474565848361449612191992500708896079) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 191) (k := 1) (u := 102457931033973550473007808597298182645574206789284320474865) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 211) (k := 1) (u := 2654424283672762363209748805218290427527104460667632788922192) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 241) (k := 1) (u := 52255886303401352624480589859753774852714605655337609140990400) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 251) (k := 1) (u := 106475903077544064458737942996553960323377162812282457790989580) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 271) (k := 1) (u := 523153292019539974053542852981181524246020471858274922330354398) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 281) (k := 1) (u := 2815723122435904778458664156431047722911968654756041215808305284) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 311) (k := 1) (u := 33352546279164763454353690456067151637163578770544418409135389944) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 331) (k := 1) (u := 101633501316469654997051485833576827956614353426081611145929504256) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 401) (k := 1) (u := 40885455434088605379403607716310267701744935622493777608826083716363) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 421) (k := 1) (u := 61431444246081118636200922957288293665154752964438863723933219702640) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 431) (k := 1) (u := 164664441402692268824028233477764543792723109882144676196266317448224) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 461) (k := 1) (u := 1782847791844869070324595075854547592045765989857400444266101087273190) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 491) (k := 1) (u := 5160903264966974866792437256943762528254314088575337681765162205194322) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 521) (k := 1) (u := 12830268543061411065898031540851750252180193941662473475002609860217806) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 541) (k := 1) (u := 85814883897616531445603812262136935321747804811895009172992169900556831) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 571) (k := 1) (u := 257891234453519926567678525441263037203999922182473796217045685824499141) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 601) (k := 1) (u := 1021989945271374673545676927293135300813949106812515767575839168731096475) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 631) (k := 1) (u := 1682635644360509551650746046466220597956034992497935883115344094969246960) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 641) (k := 1) (u := 307201908828253297780358410662287347691591137228964384982442618032665354) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 661) (k := 1) (u := 13706428105112346866502001823552501129065024381814012696979484853793818433) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 691) (k := 1) (u := 19511132764646149877730775971338963967561666354481125573187951783434712103) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 701) (k := 1) (u := 21227210867540985446789826028389864676571400293303157537627594319025180672) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 751) (k := 1) (u := 323552367655745628495364195119974908300924989284774655316951815366759686254) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 761) (k := 1) (u := 564703819043573637933357680552221362469028842969932173423423638876544114548) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 811) (k := 1) (u := 582782111915612524708819546069653550506712831440139533836492626749459856045) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 821) (k := 1) (u := 3612368109387655516135250014642403694304105865894488865331653283536356213136) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 881) (k := 1) (u := 25010852722493831986453037146044286966890117080690601990066209660644074719268) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 911) (k := 1) (u := 73908938443670195888252556193473930741561535599939453564292283667866655874771) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 941) (k := 1) (u := 191585160361463893740688640272723838732215970948000867929701573662821312675505) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 2) (u := 12993230051850040318386275057661439144252778171445937159470412248927393652757) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 971) (k := 1) (u := 301595695502431678797507658761866071995405021435085042321535066365285531422615) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 991) (k := 1) (u := 741542261553013124919368703801839794578509811759448155390324608899692153447684) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1021) (k := 1) (u := 756578207270880247603094967552261393302155475522658111150125873624462643084958) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1031) (k := 1) (u := 1637661705290309677500265934761943848127944984148784730896573069770114502024780) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1051) (k := 1) (u := 3081323057394916782304996846358490353212179861985611043059780190476114534291162) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1061) (k := 1) (u := 2020365598999410828872425561814568164108385454567718839541715993430395658298714) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1091) (k := 1) (u := 3324104102461544911040603155782050581728543780842938951923331223610926579050011) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1151) (k := 1) (u := 32311712814856251416746271091894116948861609561732628382607954594833046985706571) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1171) (k := 1) (u := 53505259950229117783630898078913692096476560970635214942826551311410041543363531) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1181) (k := 1) (u := 61147306442175508880556332371935658664812798485699646811965849014254667665267957) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1201) (k := 1) (u := 67274937624056958065403397300870749060597556909795788985268458893288232576592822) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1231) (k := 1) (u := 16584135720057730341766202416189590880663234346490413156773994938921542064384902) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1291) (k := 1) (u := 162638098278632982530618073818332521021183688594897830649295031251108812351226500) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1301) (k := 1) (u := 593664465698009773093428393673338313287228106238711074659283840671827695530711462) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1321) (k := 1) (u := 1361581141947967370573208918149877852711218308555030405994732578786747100427123805) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 11) (k := 3) (u := 691895754893537872826122113908990960272248817736874302398007331827571621894355165) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1361) (k := 1) (u := 1460013380197198978286656932042775393875164968431763380609611222957708664207554155) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1381) (k := 1) (u := 2234556538005108717662737591117195207666218902636037438826370267365765575729019274) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rcases hz with hz | hz | hz | hz | hz | hz
    · apply exclude_two_primes (p := 11) (r := 31)
        (u := 189061534028935981751700893)
        (v := 9372099183335657719479492554669229611)
        (c := 510688672846904647049229794284577854748942978757095111534776263860)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 41)
        (u := 189061534028935981751700893)
        (v := 300924198808064047486751200571433746371615)
        (c := 753196952623109461155375116717332949883999111491176321099075668083794)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 61)
        (u := 189061534028935981751700893)
        (v := 6972099440576299970871657497515551423720549458)
        (c := 19793607330470353379010267619902115122205956441093578988960585719699063915)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 71)
        (u := 189061534028935981751700893)
        (v := 975334215536762355260134075501234172283262655631)
        (c := 346946155503510157632304257543157983469757780901372595523155298704179398168)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 101)
        (u := 189061534028935981751700893)
        (v := 9483065008752385020596592961123382297532593162328291)
        (c := 2108372936705106587371412812897466090261411610057600770715496543389969615105195)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 31) (r := 41)
        (u := 9372099183335657719479492554669229611)
        (v := 300924198808064047486751200571433746371615)
        (c := 54488117111662338907116606447915638307173515090974407101153760979290208840890956)
        hs hy (by norm_num [hz]) <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check27 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 27)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 27) : False := by
  have hb : |z| ≤ 1400 := by simpa [zCap] using hu
  rcases bases1400 hs hl hb with hz | hz
  · rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 8531785110437982578972630220) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 7163970905437800957906960300096317148983) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 24263765196368216159064865836547108692160763) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 1422666355869355081750610830310000529624750213752) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 975334215536762355260134075501234172283262655631) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 101) (k := 1) (u := 1214071437928439918268268574081101087060237270264820184) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 11) (k := 2) (u := 27768324701680594145826844335635905852471180031860368059) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 131) (k := 1) (u := 304502635532113494099517528158156382849559931777891225806) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 151) (k := 1) (u := 52223385923536537352623181616540961134768856611091349669760) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 181) (k := 1) (u := 6591297073201159166444486555219676382852594543396593884139290) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 191) (k := 1) (u := 1115990135603207346164943420988387190842566241255445253662070) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 211) (k := 1) (u := 172746619887688082358953674461297300455048602994558091546513735) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 241) (k := 1) (u := 9981154960388661349104779636365725518080827572679916629655634356) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 251) (k := 1) (u := 58486612191969276269808544411588809628202995135084296582919092817) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 271) (k := 1) (u := 61995597261456681300062091295976532560438528133352459821060338112) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 281) (k := 1) (u := 1143851927766935394371507487719067354054665914833563112455793376410) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 311) (k := 1) (u := 3015491985472440728813413017387959625822848072695690054228261055750) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 331) (k := 1) (u := 72204166004799816400029331277522450465205944700307823825986651742076) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 401) (k := 1) (u := 16956833851047290310608727052465412820393175026076873827239257191377515) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 421) (k := 1) (u := 23569317561416192663508905219823114592193587198250136787287355891149738) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 431) (k := 1) (u := 9887002500374166223140471801521477378397175391321152097968777223362335) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 461) (k := 1) (u := 286806661700082919939841808971956344699853844937764072144306698623623028) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 491) (k := 1) (u := 3814965065329496255130836199760476288085043861379149438829530782652743132) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 521) (k := 1) (u := 10479242799891490396360670448614625668738682714142009086383222505743356367) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 541) (k := 1) (u := 58139876551417919269499747374874423209851774149204479655169066961142945413) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 571) (k := 1) (u := 5903620658880899387325736069737940546639658805848863274459562167499386993) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 601) (k := 1) (u := 11709770360193000067969636619561621889304128590277427372423064459033190081) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 631) (k := 1) (u := 3813048609649139893230013410411169861791512167025109376332801795389828702203) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 641) (k := 1) (u := 1836279298759171314129840929347750068226648275848373712638747476902979237067) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 661) (k := 1) (u := 1578545446091165692867628425642279942562062892841575397140629060951861668347) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 691) (k := 1) (u := 3774574401011178999481472635612545122339745360623649896032722564383735136799) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 701) (k := 1) (u := 45810771894818022797243607206910197649825994696004877184016524938189881235142) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 751) (k := 1) (u := 428617893953592082834374532439868533955274019774707363143178398738064838042987) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 761) (k := 1) (u := 376372615388765298862057430570983393684061658761008884832493303348050819045564) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 811) (k := 1) (u := 1026516176752095369250940183489664892009285124872344313788428026582061910003563) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 821) (k := 1) (u := 2232611657534912039486419513137281332539215819764920395777817011717706416309832) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 881) (k := 1) (u := 2325209311988902974205365191323194930645974970975729595261481611838714438697890) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 911) (k := 1) (u := 46150585326858125505909409679998826008462814878055399574972868996546098909078491) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 941) (k := 1) (u := 193592294539162520501285238809310132472241297584213119525829892061797624331450045) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 2) (u := 325982830035231161498590871519689266207943826221216094643300435344232755407581994) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 971) (k := 1) (u := 225954909774451403569240935772215554786437480319359271195149122203334178873517300) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 991) (k := 1) (u := 359639402840592417069140295115566885564519914105530614495695705016898841399489098) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1021) (k := 1) (u := 237647479701677345179032338858007770603014116809985074171830377449726331843084856) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1031) (k := 1) (u := 492634020945516877226072975113611151168574567941540521718558770231469265113305162) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1051) (k := 1) (u := 888761430272953627123765057987813030254959137551392285241819169346665106898362805) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1061) (k := 1) (u := 1228204605691550660962100977544265668672485044457989102688147870210024233926057257) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1091) (k := 1) (u := 3324276194967733654940216045931155356035468104419734512150335978761669506735040156) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1151) (k := 1) (u := 26324588080222656339612007911785050676189012792523205719404005527595257610636196850) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1171) (k := 1) (u := 66956929338129462581084981200278726090611861092508778291883029725156257960765468315) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1181) (k := 1) (u := 47232890727094817566247330010314678567455115134425296993623726150079823518843932901) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1201) (k := 1) (u := 69671428773364869964500980669011761699935078866223691529581959383056864127055157417) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1231) (k := 1) (u := 196870064768472127083099547317136767274504622048950744577066069895011812666354475068) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1291) (k := 1) (u := 5522830008300509580707697839622915061984069239816800891820579948886042608007588787) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1301) (k := 1) (u := 72654689551074043234269762944203657842274362641358200078911196198120682892225564139) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1321) (k := 1) (u := 683180955762126958617900853776294699471591337339170204615971915444045256543873141095) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 11) (k := 3) (u := 1092607712620699739765811852415569750793886640140317621830987656007851047807178822410) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1361) (k := 1) (u := 3232102948229027576103171007736574842625297207668449135479804013035967642358849035064) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1381) (k := 1) (u := 3853044884894451140786582533937573457876369628625592728347132148601681470186737667506) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rcases hz with hz | hz | hz | hz | hz | hz
    · apply exclude_two_primes (p := 11) (r := 31)
        (u := 8531785110437982578972630220)
        (v := 7163970905437800957906960300096317148983)
        (c := 54514877371563848266821571822351420345172915605513188242546886655776)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 41)
        (u := 8531785110437982578972630220)
        (v := 24263765196368216159064865836547108692160763)
        (c := 387324221900198261033754778646189483445807119076832890751939820502955973)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 61)
        (u := 8531785110437982578972630220)
        (v := 1422666355869355081750610830310000529624750213752)
        (c := 17642176304297982087320926540756139704742777445040948263052471198799157459359)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 71)
        (u := 8531785110437982578972630220)
        (v := 975334215536762355260134075501234172283262655631)
        (c := 322290665622187233860052942525944628643257922536482144980068603422374440504087)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 101)
        (u := 8531785110437982578972630220)
        (v := 1214071437928439918268268574081101087060237270264820184)
        (c := 7365601935892562692737415729169909668367601954668808337857997013751386699688874392)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 31) (r := 41)
        (u := 7163970905437800957906960300096317148983)
        (v := 24263765196368216159064865836547108692160763)
        (c := 69448696001048810447333091759125712063242161938072332884304845569361023242552361812)
        hs hy (by norm_num [hz]) <;> decide +kernel

theorem exclude_Middle25 {x y z : ℤ} {ε q : ℕ} (hs : IsSolution 5 x y z ε q)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap q)
    (hq : q = 25 ∨ q = 26 ∨ q = 27) : False := by
  rcases hq with rfl | rfl | rfl
  · exact check25 hs hy hl hu
  · exact check26 hs hy hl hu
  · exact check27 hs hy hl hu

end CyclotomicForms.Section9
