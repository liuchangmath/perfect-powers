import CyclotomicForms.Section9.FifthComplete

/-! Composite exponents in the interval left by the prime-exponent scans.
The lifted roots and reconstruction inequalities are checked in the kernel. -/
namespace CyclotomicForms.Section9

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check24 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 24)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 24) : False := by
  have hb : |z| ≤ 1400 := by simpa [zCap] using hu
  rcases bases1400 hs hl hb with hz | hz
  · rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 1916613188591370952175914) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 65909268852742396654985781071872796) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 39541938045140842265228151496126482064) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 4032216472553391496529137399554910234437909) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 10430873949966259532552456794280149438550249) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 101) (k := 1) (u := 686653516047766823650233598257205255240500717623) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 11) (k := 2) (u := 52047774483823068096829552965081450132245971960239) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 131) (k := 1) (u := 200444092552745778990040245262493199805041049076661) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 151) (k := 1) (u := 416059608404820116764355907952441994818367612136805) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 181) (k := 1) (u := 1403452846611540273417892150480911614429926114106954588) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 191) (k := 1) (u := 1746608918853733534654040793206235145018315714289790186) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 211) (k := 1) (u := 30229651045281050301535322031609086638337733344503964981) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 241) (k := 1) (u := 1439129906555976755201061023709695288438396539473643328062) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 251) (k := 1) (u := 607600076279879597853682272477392813689965330025875570348) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 271) (k := 1) (u := 8488968135263758811806605558991905497912410093857779133148) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 281) (k := 1) (u := 23718437409584594635096297736770113722885892439448745456391) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 311) (k := 1) (u := 615522969508262638786348464954366258093397955191193804724825) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 331) (k := 1) (u := 1303818942469823226704706142236441155302447618505422790898281) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 401) (k := 1) (u := 181366829157166665333356816429490636048538094083006602981451558) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 421) (k := 1) (u := 571856118920289316130272948767931257109110920251091432132102563) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 431) (k := 1) (u := 1010151966730886286682179040366911293809648627860563259083358373) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 461) (k := 1) (u := 1588702210792611606354362668786337318358209395389619884832380755) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 491) (k := 1) (u := 27388072727780824322667947988402323439390920145080803687709217866) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 521) (k := 1) (u := 140563554560746641058832102772985800823579305377110271048154515535) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 541) (k := 1) (u := 84803916271719637044644994169929991728256900497017221993051356607) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 571) (k := 1) (u := 1002019865774056246290384523340066901089936659671926811722260618983) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 601) (k := 1) (u := 896364416500043637693870989329829840828736096623937760906403854042) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 631) (k := 1) (u := 323769962710004869299726164606587496818946539767206847337490758565) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 641) (k := 1) (u := 18205878087416624674911070385782194108969816152986532823379224874806) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 661) (k := 1) (u := 19451466927837894102707205592870756570903762440729634277076970643556) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 691) (k := 1) (u := 36283074714315491266084805283778967738406877200946006639039090279729) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 701) (k := 1) (u := 39721918094081838102701956963575605592659466447379879135988774011204) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 751) (k := 1) (u := 151810705902849642192081143923683041516323540709456256691376885293944) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 761) (k := 1) (u := 1146578634083612683815741251013012952156934958226824132469031345908133) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 811) (k := 1) (u := 1843466626715255852092760267570283654629300809147031320531347559423284) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 821) (k := 1) (u := 7160976788736424351039448669959510691792773230521995436793894870318087) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 881) (k := 1) (u := 44917085660767955076920204516574587771066323122839409135238230080930102) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 911) (k := 1) (u := 81896890336222975736599364349339379870646114184923051754271395365839813) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 941) (k := 1) (u := 101050175446025432488823076857780312235666875268363215558182996037988887) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 2) (u := 144971967192736154066186697287551899727885115188554790815582399233967161) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 971) (k := 1) (u := 119166481382298419165018164213684494158024354123857380732538983057858483) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 991) (k := 1) (u := 217010986869004532417501477539195125073054903598641646531915612993473654) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1021) (k := 1) (u := 1040689773859937166855750055117256042112618299712944102497624652640990151) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1031) (k := 1) (u := 410465650936945027097141072858523610319830932123718871136713150249213705) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1051) (k := 1) (u := 295340243242692912266648344839308304639924932211469106275868122356804523) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1061) (k := 1) (u := 1206505990757568459989890659922288163623566626814810308273852589083355053) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1091) (k := 1) (u := 5676206607139573796901332456802380000729958273447639151681027324875759615) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1151) (k := 1) (u := 10761376666811361185741677650567410076327157935160939671388910579652940288) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1171) (k := 1) (u := 23861890618307051603242441381009079335213289192058910173619647314994880527) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1181) (k := 1) (u := 33366102959448130115635696281173234182401750976512347321212927543107234014) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1201) (k := 1) (u := 3672303082914977572504063985191620504104409293628647743532700644980944113) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1231) (k := 1) (u := 92032886711477942765310169045712385790954673463391737327279952694727198513) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1291) (k := 1) (u := 94586560095597562614377261144670049495277880983863284449289670150787299549) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1301) (k := 1) (u := 208686234644590484610002516699131446105865155962977227735922051571240899355) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1321) (k := 1) (u := 584841756091313872942631977427193219758083222631431112386673352097770977526) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 11) (k := 3) (u := 917949523956677909971472014119534687753028999890193499206420132462098724078) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1361) (k := 1) (u := 1432757763295701535074713968722696646813815787160833209739798365849185191762) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1381) (k := 1) (u := 2299831089764528504030172415524967147856853283741140346045777170710557446560) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rcases hz with hz | hz | hz | hz | hz | hz
    · apply exclude_two_primes (p := 11) (r := 31)
        (u := 1916613188591370952175914)
        (v := 65909268852742396654985781071872796)
        (c := 855183819106724230481901377944399656224617281495000749337090)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 41)
        (u := 1916613188591370952175914)
        (v := 39541938045140842265228151496126482064)
        (c := 2803468198643537665710939281109237781023445227165286384467773594)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 61)
        (u := 1916613188591370952175914)
        (v := 4032216472553391496529137399554910234437909)
        (c := 65879460579622941074183307204833787061282638457244555636445630424133)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 71)
        (u := 1916613188591370952175914)
        (v := 10430873949966259532552456794280149438550249)
        (c := 2365349845546699676471276889987094558520856844914055048412175574010400)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 101)
        (u := 1916613188591370952175914)
        (v := 686653516047766823650233598257205255240500717623)
        (c := 6760963062794603703691568775854812724771553280495084667652963197377987174)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 31) (r := 41)
        (u := 65909268852742396654985781071872796)
        (v := 39541938045140842265228151496126482064)
        (c := 233965810991118438469789116055061537384261887538166643830660551768831018289)
        hs hy (by norm_num [hz]) <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check28 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 28)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 28) : False := by
  have hb : |z| ≤ 1400 := by simpa [zCap] using hu
  rcases bases1400 hs hl hb with hz | hz
  · rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 139631727025437286249587233930) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 228956533899326225263718865333887402649515) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 866386463110624990365952894472263685358465107) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 33406869927038060892329903253110587074166531518172) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 868372352391148745965516518788153563300273896126750) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 101) (k := 1) (u := 101946155052943600628667677145802247430496304730760298161) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 11) (k := 2) (u := 15324371670105090842015353937709677749669544902548968098108) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 131) (k := 1) (u := 76570038543944913793151689576265179019618244483620157567178) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 151) (k := 1) (u := 1751709363533299274315704878052731567772173378957596156583535) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 181) (k := 1) (u := 1610925298568805366355616784455270732273595690665022037054114487) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 191) (k := 1) (u := 852888454855587289245667632074459589679594672006617093504189152) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 211) (k := 1) (u := 88472195147337228407133637620208345283789820183167374816420028240) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 241) (k := 1) (u := 2320333256750986401219761950871617357356125872451364717679063131428) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 251) (k := 1) (u := 3644554224401614160006021551035074286476268305009919662125598109375) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 271) (k := 1) (u := 92176644872405088336520165799346774902911493832186462231012095934020) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 281) (k := 1) (u := 363483145563616574126199913987987453443582937327825639499143410393568) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 311) (k := 1) (u := 5870115522125269574227948807510066238023184421653556672386112867166811) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 331) (k := 1) (u := 34677814641051632086678272017298597352663022044686199999838791289783785) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 401) (k := 1) (u := 5489842819890859401101336770182598353475821653495697946475284757943884999) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 421) (k := 1) (u := 27203966426036385960694985897274999769424788895439849230887694298162363577) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 431) (k := 1) (u := 44886944987479282265289222505301874926708083815896819539074489117515683987) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 461) (k := 1) (u := 182411611904496319487886603819962724282720080696214407541539235095284023627) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 491) (k := 1) (u := 2038677829050361225445135439554878948584619472649119783863084658000523288758) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 521) (k := 1) (u := 9966165585896629501138989835967253352116231785331268388933189566622966110407) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 541) (k := 1) (u := 1184296156468375505052709408754791641818165313076883741174511250859785136671) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 571) (k := 1) (u := 45943792514868360726710450459625728665447237080478343450364255544435643116754) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 601) (k := 1) (u := 152031135798733752068556230979549092027710787041567358457517739851952578610623) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 631) (k := 1) (u := 717726772320869416190224017684588469313152990702599619471443307578645352102272) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 641) (k := 1) (u := 245744696724887648411197369627932883237845557063380764102413542705224378712307) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 661) (k := 1) (u := 6473308647898871222047228900381788257759845396095959864306435861733667793982270) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 691) (k := 1) (u := 6722320363007464015893176394541874170802713767633826595542337553090939111072794) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 701) (k := 1) (u := 30846683838651474991481021504617898310591901152914110919833654555070349482249493) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 751) (k := 1) (u := 159278490052529068897929493819416448015030580287925533763534704569677416786498849) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 761) (k := 1) (u := 415563349164550059546361341836025362460606382460009911622752541855206021374521666) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 811) (k := 1) (u := 2780293014190544940959393968527243076741190324079967982254026321135901077331690508) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 821) (k := 1) (u := 498671065101876036939591591753605444043524845461605950972015447027659911662633014) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 881) (k := 1) (u := 1244358177365550923348475382893623989270781503014493720187849301516958708717348008) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 911) (k := 1) (u := 34837674227295012255086711629387801220524906341099313702517251655768126849159389692) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 941) (k := 1) (u := 81121090406920917843797411062627221022990534003540037845761090664638358421989684103) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 2) (u := 226130656445327278493925315353068361690244621952790752404091032043915333316842853375) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 971) (k := 1) (u := 310593245210481757221633840308222414125021233899934559943916320966673021733439488817) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 991) (k := 1) (u := 36396462910232861730287763976628169036376301535550139400374905113120531479130863324) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1021) (k := 1) (u := 1572364115247330181862609209417865994640856445512969809260876319962249781277642407933) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1031) (k := 1) (u := 2141654770722281111845159302301359229393467041706038644591036856211742293585545914791) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1051) (k := 1) (u := 2161379638276048440774635006549564598587123821803409243415914290584075932060382162769) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1061) (k := 1) (u := 2766432184129083390595440127411915996696876622224192663396317278895714164472592688796) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1091) (k := 1) (u := 8499368952970085427805203404819720174156830126862500434352178662232076817213111462735) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1151) (k := 1) (u := 3591851551130164088034780920835239919564013933156429600743336683763057840557524480930) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1171) (k := 1) (u := 20930280680326424228291781606145512615299384953674721341399230409681914566422967372669) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1181) (k := 1) (u := 67184719097141612834957465446460771874419334903877995295185428316694862649733565857173) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1201) (k := 1) (u := 139862303047161756195385480244212131311011280948149515860494863759250035647358000196412) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1231) (k := 1) (u := 246352593758928762912546243674855430238704509103651719580011726259162230860748736974968) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1291) (k := 1) (u := 46468432047779358559236517547800287891919842153738589949847542715282440031042449658544) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1301) (k := 1) (u := 557710814239187340875826586030605179422819105659098870915605352670026172108764972660397) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1321) (k := 1) (u := 1603531996175108294643702966249358575843650031485898326438418495729088249603520992872847) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 11) (k := 3) (u := 2774831338282800072390592622171468887917838335044461207817862808368203356185818610584751) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1361) (k := 1) (u := 4079315254510712488733787823048862328079713895443113847298398932768600945266850328939175) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 1381) (k := 1) (u := 2687231930117131683854500372731140192090916438303003349223212869702573693797977213598346) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rcases hz with hz | hz | hz | hz | hz | hz
    · apply exclude_two_primes (p := 11) (r := 31)
        (u := 139631727025437286249587233930)
        (v := 228956533899326225263718865333887402649515)
        (c := 41246920388748158869822119826651757462054089931040391067252705300068546)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 41)
        (u := 139631727025437286249587233930)
        (v := 866386463110624990365952894472263685358465107)
        (c := 156790492996204086762728721895293312325252802410595298565752255949735937313)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 61)
        (u := 139631727025437286249587233930)
        (v := 33406869927038060892329903253110587074166531518172)
        (c := 11905157874425164314995724542726205686928632434959641858785660728859032318373256)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 71)
        (u := 139631727025437286249587233930)
        (v := 868372352391148745965516518788153563300273896126750)
        (c := 215118610432414136962354465720896111761809462116498588423854938690757553169312457)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 11) (r := 101)
        (u := 139631727025437286249587233930)
        (v := 101946155052943600628667677145802247430496304730760298161)
        (c := 5941476936446604074771550697644334757946404014522891315341576107923305246281947410958)
        hs hy (by norm_num [hz]) <;> decide +kernel
    · apply exclude_two_primes (p := 31) (r := 41)
        (u := 228956533899326225263718865333887402649515)
        (v := 866386463110624990365952894472263685358465107)
        (c := 467659357203126395076834008063358820885905881690793293482025248521854248644535850076523)
        hs hy (by norm_num [hz]) <;> decide +kernel

theorem exclude_Middle24 {x y z : ℤ} {ε q : ℕ} (hs : IsSolution 5 x y z ε q)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap q)
    (hq : q = 24 ∨ q = 28) : False := by
  rcases hq with rfl | rfl
  · exact check24 hs hy hl hu
  · exact check28 hs hy hl hu

end CyclotomicForms.Section9
