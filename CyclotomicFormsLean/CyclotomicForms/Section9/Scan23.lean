import CyclotomicForms.Section9.CheckBase

/-! All prime powers in the height range for q = 23. No external evaluator is trusted. -/
namespace CyclotomicForms.Section9

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem scan23 {x y z : ℤ} {ε : ℕ} (hs : IsSolution 5 x y z ε 23) (hy : |y| < x)
    (hz : |z| = 11 ∨ |z| = 31 ∨ |z| = 41 ∨ |z| = 61 ∨ |z| = 71 ∨ |z| = 101 ∨ |z| = 121 ∨ |z| = 131 ∨ |z| = 151 ∨ |z| = 181 ∨ |z| = 191 ∨ |z| = 211 ∨ |z| = 241 ∨ |z| = 251 ∨ |z| = 271 ∨ |z| = 281 ∨ |z| = 311 ∨ |z| = 331 ∨ |z| = 401 ∨ |z| = 421 ∨ |z| = 431 ∨ |z| = 461 ∨ |z| = 491 ∨ |z| = 521 ∨ |z| = 541 ∨ |z| = 571 ∨ |z| = 601 ∨ |z| = 631 ∨ |z| = 641 ∨ |z| = 661 ∨ |z| = 691 ∨ |z| = 701 ∨ |z| = 751 ∨ |z| = 761 ∨ |z| = 811 ∨ |z| = 821 ∨ |z| = 881 ∨ |z| = 911 ∨ |z| = 941 ∨ |z| = 961 ∨ |z| = 971 ∨ |z| = 991 ∨ |z| = 1021 ∨ |z| = 1031 ∨ |z| = 1051 ∨ |z| = 1061 ∨ |z| = 1091 ∨ |z| = 1151 ∨ |z| = 1171 ∨ |z| = 1181 ∨ |z| = 1201 ∨ |z| = 1231 ∨ |z| = 1291 ∨ |z| = 1301 ∨ |z| = 1321 ∨ |z| = 1331 ∨ |z| = 1361 ∨ |z| = 1381) : False := by
  rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact base_certificate (ℓ := 11) (k := 1) (u := 125752702080896207682852) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 31) (k := 1) (u := 5869333920594555862569608338986623) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 41) (k := 1) (u := 2289906737722381618393191434230032901) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 61) (k := 1) (u := 105178304847522284396425697986114440399755) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 71) (k := 1) (u := 2845586973952599746109657912295720229461627) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 101) (k := 1) (u := 7785486139614533345277127498328098867729973369) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 11) (k := 2) (u := 732873969510519388225934746497115209120113786735) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 131) (k := 1) (u := 1239295982952366382398487778059305882801032449021) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 151) (k := 1) (u := 23784236821348374419312957681651800733941444923952) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 181) (k := 1) (u := 1558417190711693307685270471427823473811622723179982) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 191) (k := 1) (u := 1113565275746004703611551807669055266667841705189926) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 211) (k := 1) (u := 51976472904601436882898096751746293186255840235436226) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 241) (k := 1) (u := 2119737342715830732246845132508262657307709252491982627) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 251) (k := 1) (u := 80606037868266184696715987579763556191459434336783559) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 271) (k := 1) (u := 40525906693211721307801597553590671314867566628634092425) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 281) (k := 1) (u := 96049260599504243382175140300075238251255117499803254958) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 311) (k := 1) (u := 1289032962042479506804492546483981132073740244415299766990) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 331) (k := 1) (u := 2432287572614317094096912297901738926348848448473396872377) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 401) (k := 1) (u := 263329029082469629578714275114457323911125604398186550575715) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 421) (k := 1) (u := 1129389347768451251165584615970025859929242744530977110387313) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 431) (k := 1) (u := 3428164132041855970992259066723022216321916650489041317654486) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 461) (k := 1) (u := 5196130845615768058049074855302300891835297923802058895461989) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 491) (k := 1) (u := 69779471769288940115153617148058253790684786197424564899839158) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 521) (k := 1) (u := 222790719958016321208042790611124137311429824493270847210954958) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 541) (k := 1) (u := 82133349583389971606445533226594005820869694448565930543334971) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 571) (k := 1) (u := 1269688796252292207853215542190493717209121950969780913353757827) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 601) (k := 1) (u := 1948839929396299095911161230079677874089057297600001768050629733) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 631) (k := 1) (u := 21874553699120806282512692887783192121344963718569063001283752273) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 641) (k := 1) (u := 1945633499654128147943098621316141085018510052112257151342844222) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 661) (k := 1) (u := 47995202598853830317991480310627383895131825210768701159868578591) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 691) (k := 1) (u := 107528944342863735034884696565196175604429042982981043941132925291) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 701) (k := 1) (u := 126726488048689157279384903159507900571706246546808738757995957064) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 751) (k := 1) (u := 66807826595600070963987955612768258231911968083833892183572771334) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 761) (k := 1) (u := 254119018716109764129010197540699759258510300489837347922264137880) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 811) (k := 1) (u := 936940229543696932040785573691250056976250065537805803042019595016) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 821) (k := 1) (u := 4997478800152817491401353545516717393981885535500527946287424325339) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 881) (k := 1) (u := 47567787280049021594437094929909813072916371840764874702137551480395) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 911) (k := 1) (u := 92221096301970340421576488258017396781492702036683704427708205420575) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 941) (k := 1) (u := 58716344193308292285264492432099280879875313557274145405545839292698) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 31) (k := 2) (u := 379683083512453651364620336155376893221023610696469924193810186687120) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 971) (k := 1) (u := 245592887330524014689970787996120894498884536285428565291493625953909) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 991) (k := 1) (u := 138073044723854268239852293137623518855954897753848207993719822865697) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1021) (k := 1) (u := 406100286285887175773939486805282532364488619058485492217866323823806) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1031) (k := 1) (u := 785107009192631070669768252506887745546235122955379011348010186940332) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1051) (k := 1) (u := 225896931549484457404797445216637122177363914646783728417723733129329) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1061) (k := 1) (u := 325473850271525920293996062622810595511047739124072553980623814520124) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1091) (k := 1) (u := 5584604210855157070447184905126861938215504279489967022606166298880800) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1151) (k := 1) (u := 19681814821383598777725413651535290021782360220720863346270320363999015) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1171) (k := 1) (u := 9843151296045494385040785600761249274407591759255255640787202861302375) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1181) (k := 1) (u := 1800008875712166330952451494600705937206004573588105134615184258434107) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1201) (k := 1) (u := 25746724398159861484307868269066581499817260913706925716907337754173659) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1231) (k := 1) (u := 82720682216271477990469428357592428542567293941943902433939168957977461) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1291) (k := 1) (u := 278362216866346469444973030652729456302939124622808417080979711204567234) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1301) (k := 1) (u := 16572425632843363486027347365879637106782448483527693632731205272347964) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1321) (k := 1) (u := 536002952650056651961129016699219179741679834111168443202098451146554478) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 11) (k := 3) (u := 407150511511255535794953519794052738751473607197067547440163240298310180) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1361) (k := 1) (u := 224269350686117747609467399183918116180220985125768910614456280036674967) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact base_certificate (ℓ := 1381) (k := 1) (u := 1079396766222896615297969178331507954409365414768584899602888103377080449) hs hy
      (by decide) (by decide) (by decide) (by rw [hz]; decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end CyclotomicForms.Section9
