import CyclotomicForms.Section9.FifthComplete

/-! Composite exponents in the interval left by the prime-exponent scans.
The lifted roots and reconstruction inequalities are checked in the kernel. -/
namespace CyclotomicForms.Section9

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check30 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 30)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 30) : False := by
  have hb : |z| ≤ 310 := by simpa [zCap] using hu
  have hz := small_bases hs hl hb
  · rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 13262735912716867583678109065301) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 382968989407019450435659796318646037281400903) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 174940165811136785692048099147046844387089125548) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 313369855575238381404813426052461336729332181258399144) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 21384614306542825466915480556309869878593624918496629875) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 101) (k := 1) (u := 1226920608920078820052601516604827818139368061544221043605446) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 11) (k := 2) (u := 13054733427914155936629851443746793189714500242725081688947855) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 131) (k := 1) (u := 2473756560452519700767425260932624477770173129441617513773270053) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 151) (k := 1) (u := 23611010910318357241165446631769612638974595797816602373802745835) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 181) (k := 1) (u := 17738030897731251586100297142095973947045850283842820799246200643938) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 191) (k := 1) (u := 47136160107268905621981934588457077183712017373324156293285876350406) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 211) (k := 1) (u := 4516287386359492506495463028600377023320117350968334120711887142306772) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 241) (k := 1) (u := 151147266968330232089564694623314716639036571513074626503284980921780391) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 251) (k := 1) (u := 838682346979352691795625148250698396058693536863826028178093544781207417) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 271) (k := 1) (u := 4950746964669751921437295775178627947334933391037245352505648356690471144) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 281) (k := 1) (u := 5469566219813995580985106775415609190555796515454842934084665107301540821) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check32 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 32)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 32) : False := by
  have hb : |z| ≤ 200 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 ∨ |z| = 101 ∨ |z| = 121 ∨ |z| = 131 ∨ |z| = 151 ∨ |z| = 181 ∨ |z| = 191 := by omega
  · rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 1287069101541424601838470783092774) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 217877284526041800213377724198848624380432049298) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 205733055555420376222550341217321583733368786787633) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 1188743695671479823406267617154857340608917982972984019618) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 33170645474254726569906824865605575821820555141279239650436) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 101) (k := 1) (u := 9627563873916532235301853234571035853284991790859974419652738588) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 11) (k := 2) (u := 156212135818175399237629118371266758183016421429458844544748067168) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 131) (k := 1) (u := 50191710050653911938506207231080822692647496576614133850462699924075) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 151) (k := 1) (u := 2972691109506289413061048534242177710506983626046952417751275529700536) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 181) (k := 1) (u := 1703325751057651585500858604831909041896996314247342209830776508985081029) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 191) (k := 1) (u := 8907733836371225626176188085619284131074756128346971152757037866286268225) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check33 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 33)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 33) : False := by
  have hb : |z| ≤ 200 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 ∨ |z| = 101 ∨ |z| = 121 ∨ |z| = 131 ∨ |z| = 151 ∨ |z| = 181 ∨ |z| = 191 := by omega
  · rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 7621202125147190458475316545722537) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 10271620847522027779835046468314785015690780629157) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 150618651913055724673331671012642047123545070545478230) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 53865536747619634213822597859769529080102120430817953572937) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 11161939777295194198334923812838690256861699215135419048459460) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 101) (k := 1) (u := 1164577733840038057731626587714298433616675970712339960740709647472) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 11) (k := 2) (u := 437031949219356610194449818188615737628218837050599076964910361038786) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 131) (k := 1) (u := 2879312338230058251335826377076288855342301532873424025486372995252125) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 151) (k := 1) (u := 750092668170134540997015985486215567189010513716849932380860885692772676) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 181) (k := 1) (u := 306324788309989858278172344457092345297035930244334529264805332797900016882) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 191) (k := 1) (u := 1308005042760718987838525226753199239325657208360572287087347931624647090117) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check34 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 34)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 34) : False := by
  have hb : |z| ≤ 200 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 ∨ |z| = 101 ∨ |z| = 121 ∨ |z| = 131 ∨ |z| = 151 ∨ |z| = 181 ∨ |z| = 191 := by omega
  · rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 30846356545034998599477084342031668) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 436762005677772801441680573192390823510224515122123) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 1650682626464883083744501009600634580209775285382149319) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 465825072153880841626052872834063756786395113933195279566842) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 159313678844661450916206712465230380073205083876307405253229592) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 101) (k := 1) (u := 124757995327000352256379996090550841034749074893631192306454763861261) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 11) (k := 2) (u := 15540450288393113927400356926045638873420885778801891589126121552343294) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 131) (k := 1) (u := 788582693196214231388759583946487463682804220493223467130611380213758171) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 151) (k := 1) (u := 118400142770160209072567519842937682313211073545015724905714535640371975522) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 181) (k := 1) (u := 4449528842651998426762889143360958278871266632773208235278418806484702583715) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 191) (k := 1) (u := 42662602710185789418264969624337827813019865271086411511005158049599133253679) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check35 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 35)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 35) : False := by
  have hb : |z| ≤ 200 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 ∨ |z| = 101 ∨ |z| = 121 ∨ |z| = 131 ∨ |z| = 151 ∨ |z| = 181 ∨ |z| = 191 := by omega
  · rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 1052753151020098556803554867379633432) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 13657963935415546784958891901638748016840770284404069) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 254494799225922894607184932858265598212633245941741042876) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 30621263063892201224201309000952401224887042238307215542320688) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 18567167257964918848111776452524897839753870628026926691195918493) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 101) (k := 1) (u := 13729754761171849770280628041251108232757154830487294073553202956361158) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 11) (k := 2) (u := 1843054069328417749309315116976745438304333585730708285560632675700188762) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 131) (k := 1) (u := 112454822623625757328702805883787802074774443929339198932967481509900490086) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 151) (k := 1) (u := 18248595192391219708290408384834722273537528855334011533296360756911107488071) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 181) (k := 1) (u := 581311016408731652961942689606129984414975695215639470380250756296724136888925) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 191) (k := 1) (u := 7582357659257547493801922627747608064589722980707147371835293175467583860619460) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check36 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 36)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 36) : False := by
  have hb : |z| ≤ 200 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 ∨ |z| = 101 ∨ |z| = 121 ∨ |z| = 131 ∨ |z| = 151 ∨ |z| = 181 ∨ |z| = 191 := by omega
  · rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 29155189999084346407415693900913681942) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 423515223757286540273992443083475821010087689132144395) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 11181460811186283987201272784912732540057096207550332145515) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 10760931281790777870690563281256394150290700643994729425705564223) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 267511472804162685553042338651427067294482871320349587510611330297) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 101) (k := 1) (u := 1047849766663997362750618574814125228327285996438653030397597269175966731) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 11) (k := 2) (u := 917949523956677909971472014119534687753028999890193499206420132462098724078) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 131) (k := 1) (u := 10415850230465259512160001460558711187625151739151640465611185124519517119217) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 151) (k := 1) (u := 514334536248129874596284617824911942262943861716768480733354512730876132217348) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 181) (k := 1) (u := 1535436670983476868474714837780895677824748028825647903159508149116576786992761172) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 191) (k := 1) (u := 1927691365393318994876840072896473761697056783045090671934420641611247694429771688) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check38 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 38)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 38) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 678321481189368471756556105575550202523) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 329791114712917768769499646996672083633352438550850850989) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 5651457173292571646936216209956924886547002836724025908741046) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 38273820136916867716825512629261618192261945911524338454043813353629) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 19880275155551905767882869180496931698755951973408304155308772005615276) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check39 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 39)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 39) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 19380493203576125416338934632392459485928) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 13479083944170381056342205748966942497601465164051039214537) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 584957168335077223079764776864915321885671796511359185435650676) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 247037519996400916528923596071362683076094011952119292998477800280872) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 220355062175828580745921774686632299035106852548685569832518798277523525) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check40 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 40)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 40) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 348538715517583047640988796704370062873856) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 246409414065988302150487285269583161259322319158625804511673) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 5335263999861711364828958974235574177278495104643367493556309642) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 216734994274281359534674636125530166967609946496049087155576522243831863) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 27106251499228489325022917213120564340699055407477536644542796766076774252) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check42 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 42)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 42) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 26146314389377875576997921736595614728402713) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 216871616427356654919705411239442666609659716534113157530848153) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 45190253845481205667683164164363942606673813802056306394337264394234) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 708926142755551807555804355553397169126436598361934822879948568015615259400) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 90082207129067028965832121402819294582954143679805044471712345622791072944654) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check44 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 44)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 44) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 3969132659488866796906078619496815325712392225) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 406595380015524593718343984909162009755560230078232681438159531010) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 19034152287713016003310463534229388323013342776548492693425405586944022) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 3412473043035874339930006402900130331220986107394896324760418061936354316349861) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 2830879091412391199563334273035579324110517744832323524163304189931665210624911495) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check45 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 45)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 45) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 3969132659488866796906078619496815325712392225) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 4991256225572468983256719714442288430990668532419231150269030188941) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 2587345833351153038576443757954403432969510741450540641730144726867902130) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 93042339457603051765824094776130649757985811262957622002235561523130849563155886) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 5684309884334552049414514299160027186693426619029774631557432268218255859887351976) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check46 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 46)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 46) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 732873969510519388225934746497115209120113786735) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 379683083512453651364620336155376893221023610696469924193810186687120) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 134213319487852454195449525096988323221102502423492638279862009942517005165) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 12121370412292518262320810754463666356829825347139475407919399814015432111684524441) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 3449775276941382697819788805831368597324264437775353261256270022760133169519653012543) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check48 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 48)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 48) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 52047774483823068096829552965081450132245971960239) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 144971967192736154066186697287551899727885115188554790815582399233967161) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 58572384879982015844956901265875504882872489866630697072535034969541700206904) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 43648927346790901006939539777920167069406851905946729845259513953705676579972389781672) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 3556333498175732755190470021194086762391593842240625058257584781755507888513714381798630) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check49 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 49)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 49) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 52047774483823068096829552965081450132245971960239) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 10922504324009886654792038349941783579603622999335401601190884765118209109) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 3428095770398396138742872481453825168149526231476182249847675654194135237166277) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 1334289841743221612362967123451846532533019641942537365712475156482229873893005648973378) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 3556569513698611190763437600596054720631738695637803794213877460711287047563874830830068119) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check50 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 50)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 50) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 5387995632651792000218033916163186901904161380470694) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 46719308223438279389345759910543338802048038114537428507080281908948012722) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 109697679467517610783984825395073776086559375005315885068140572106662085248961887) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 164848565688737174043392000224294671449346116964270597155966641559903718564244219332722592) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 111669684854083290127300100288088242579799014793131368798520596542567032469114148802755982570) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check51 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 51)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 51) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 5387995632651792000218033916163186901904161380470694) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 1526320536066478512417566251082074287996417196209554540617175363853913228726) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 14487972353687747352285221054607853135347411914105827676383169462125575721844907920) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 9215666538034383911383128665750576221011463670602021906657257444890030194406091954531359641) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 24601864431245031752084676500497628130487357700306316546202666438084842316769811924252830984637) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check52 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 52)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 52) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 780167624638640880944216907452528098499186278696188760) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 12993230051850040318386275057661439144252778171445937159470412248927393652757) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 139535391490087927225341427048064449381040280966283005982668420717744612500724802207) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 516246183560254798074598988805947369150562742950920947306270385100832829708403480385557047386) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 24601864431245031752084676500497628130487357700306316546202666438084842316769811924252830984637) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check54 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 54)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 54) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 27768324701680594145826844335635905852471180031860368059) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 325982830035231161498590871519689266207943826221216094643300435344232755407581994) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 967667145083857251085024937542991308629805537528818876469799167457229551895488432584808) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 375099124814753980772654849441269111390104613402377647056420457694474574381771585222373312360331) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 8827983536103587824188762548418128678890028069023706148141904223650694728301924017209476198461522068) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check55 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 55)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 55) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 199640272402842507043237261115119522075134929723063825700) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 3742089843882312059114728912087747850535276324353886840625868235776473308530657204) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 47753230091282971292109947421035968259240824489230808252156150662880621849868757772279726) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 15719938296044168891063441402838870212182435136379186981207032101490948251246657081684058863033377) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 352506634451879995186874657072671366726150589797180335578269289320691103070642889361156292362763536265) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check56 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 56)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 56) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 15324371670105090842015353937709677749669544902548968098108) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 226130656445327278493925315353068361690244621952790752404091032043915333316842853375) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 249669870174879147679691191823479342467141011543944657136697246590497367556911288606752530) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 4071872425891019510177928020350938094521621803376582454308352043278358823502531389979722939424275203) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 37943520154888288659964977768955180944490028787468798695138418680880759550677504693332852644171689251272) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check57 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 57)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 57) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 15324371670105090842015353937709677749669544902548968098108) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 4165585264813780969624855703736153521136524458799386656671188219502375139178373185547) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 58199745574166981770915508335324727740134494696246819286999991777816503385478117638100447278) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 222948100891112188888080658953588753929373292328030627995076984761783959938023780630593128686632824506) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 2519609903968962074722421153383233839560726408749544235309609333776328787065495416418692385483767960577085) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check58 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 58)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 58) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 472847496450598102974921883404695064134400446580532572338450) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 268765619793561587223919013456800040063944986833662411559944549310462258766211160496433) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 3282707529389156120592394190820144192153196531866499629048679023193892123954093813799213890756) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 29247839266931310736827355847926429549420573079293023623618743497433178890341928571233675195164288275556) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 39089071144700879563680501778944585393886775705926542650326624139239440286859321625050877199591780939925386) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check60 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 60)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 60) : False := by
  have hb : |z| ≤ 85 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 := by omega
  · rcases hz with hz | hz | hz | hz | hz
    · exact base_certificate (ℓ := 11) (k := 1) (u := 13054733427914155936629851443746793189714500242725081688947855) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 31) (k := 1) (u := 181672443138060086451946740626855406871816285057292640061592546912631997860760804768825008) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 41) (k := 1) (u := 4752218973876911975966488564329318073820495746801161196953058336739001052785074552646870631370921) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 61) (k := 1) (u := 53605133447013892202436017856165334340314806611846494994525519812577054225125693625353838738423609379150709) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact base_certificate (ℓ := 71) (k := 1) (u := 288951130858832569739601229473032007810589431150421369293435658865408897783748920488440631703130751777056720850) hs hy
        (by decide) (by decide) (by decide) (by rw [hz]; decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check62 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 62)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 62) : False := by
  have hb : |z| ≤ 14 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 := by omega
  · exact base_certificate (ℓ := 11) (k := 1) (u := 8843022280129039043595659416891831257721828537176969651725428284) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check63 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 63)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 63) : False := by
  have hb : |z| ≤ 14 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 := by omega
  · exact base_certificate (ℓ := 11) (k := 1) (u := 156212135818175399237629118371266758183016421429458844544748067168) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check64 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 64)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 64) : False := by
  have hb : |z| ≤ 14 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 := by omega
  · exact base_certificate (ℓ := 11) (k := 1) (u := 156212135818175399237629118371266758183016421429458844544748067168) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check65 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 65)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 65) : False := by
  have hb : |z| ≤ 14 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 := by omega
  · exact base_certificate (ℓ := 11) (k := 1) (u := 44735368981077199357932750452069682153084630771344725999684096329578) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem check66 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 66)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap 66) : False := by
  have hb : |z| ≤ 14 := by simpa [zCap] using hu
  have hh := small_bases hs hl (by omega)
  have hz : |z| = 11 := by omega
  · exact base_certificate (ℓ := 11) (k := 1) (u := 437031949219356610194449818188615737628218837050599076964910361038786) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem exclude_Middle30 {x y z : ℤ} {ε q : ℕ} (hs : IsSolution 5 x y z ε q)
    (hy : |y| < x) (hl : 11 ≤ |z|) (hu : |z| ≤ zCap q)
    (hq : q = 30 ∨ q = 32 ∨ q = 33 ∨ q = 34 ∨ q = 35 ∨ q = 36 ∨ q = 38 ∨ q = 39 ∨ q = 40 ∨ q = 42 ∨ q = 44 ∨ q = 45 ∨ q = 46 ∨ q = 48 ∨ q = 49 ∨ q = 50 ∨ q = 51 ∨ q = 52 ∨ q = 54 ∨ q = 55 ∨ q = 56 ∨ q = 57 ∨ q = 58 ∨ q = 60 ∨ q = 62 ∨ q = 63 ∨ q = 64 ∨ q = 65 ∨ q = 66) : False := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check30 hs hy hl hu
  · exact check32 hs hy hl hu
  · exact check33 hs hy hl hu
  · exact check34 hs hy hl hu
  · exact check35 hs hy hl hu
  · exact check36 hs hy hl hu
  · exact check38 hs hy hl hu
  · exact check39 hs hy hl hu
  · exact check40 hs hy hl hu
  · exact check42 hs hy hl hu
  · exact check44 hs hy hl hu
  · exact check45 hs hy hl hu
  · exact check46 hs hy hl hu
  · exact check48 hs hy hl hu
  · exact check49 hs hy hl hu
  · exact check50 hs hy hl hu
  · exact check51 hs hy hl hu
  · exact check52 hs hy hl hu
  · exact check54 hs hy hl hu
  · exact check55 hs hy hl hu
  · exact check56 hs hy hl hu
  · exact check57 hs hy hl hu
  · exact check58 hs hy hl hu
  · exact check60 hs hy hl hu
  · exact check62 hs hy hl hu
  · exact check63 hs hy hl hu
  · exact check64 hs hy hl hu
  · exact check65 hs hy hl hu
  · exact check66 hs hy hl hu

end CyclotomicForms.Section9
