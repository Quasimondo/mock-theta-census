module

public import MockTheta.N77S9P390D

/-!
# v281 Lemma P390: the band 1484/10⁴ ≤ ε ≤ 1920/10⁴

Generated certificate (tables of `g₁`, `g₂`, `D`, `∫D` and a quadtree with 574 leaves),
checked by `decide +kernel`; see `MockTheta.N77S9P390D`.
-/

@[expose] public section

open QSeries.Ball QSeries.Ball.CBall

namespace MockTheta.N77

/-- The ball of `e^{iε}` on the band. -/
def n77_s9_b2_E : CBall := ⟨18180205421815906416, 3124499598577983983, 477649089736265733⟩

lemma n77_s9_b2_hE : expB8 ⟨0, 3139635841345365685, 402139020806868229⟩ = some n77_s9_b2_E := by
  decide +kernel

lemma n77_s9_b2_hE1 : expB8 (mulI (ofRat 1484 10000)) =
    some ⟨18243994308773564451, 2727460097302296565, 1811⟩ := by
  decide +kernel

lemma n77_s9_b2_hE2 : expB8 (mulI (ofRat 1920 10000)) =
    some ⟨18107776916199412710, 3520054271469993961, 1873⟩ := by
  decide +kernel

def n77_s9_b2_zB : CBall := ⟨n77_s9_b2_E.im, -n77_s9_b2_E.re, n77_s9_b2_E.rad⟩

def n77_s9_b2_T1_0 : List n77_s9_Ent := [
  (4096, 1, 824, 0, 9832623645878789344), (8192, 1, 402, 0, 14617614959868256463),
  (12288, 1, 265, 0, 17563679060164490542), (14336, 1, 226, 0, 18580041939148135371),
  (16384, 1, 197, 0, 19352602534839405093), (18432, 1, 175, 0, 19937532569677557286),
  (20480, 1, 157, 0, 20340763313829221384), (22528, 1, 143, 0, 20590476186119788270)]

lemma n77_s9_b2_T1_0_ok : n77_s9_okM1 n77_s9_b2_zB n77_s9_b2_T1_0 = true := by
  decide +kernel

def n77_s9_b2_T1_1 : List n77_s9_Ent := [
  (24576, 1, 131, 0, 20705013108448756286), (26624, 1, 120, 0, 20702916830266625362),
  (28672, 1, 112, 0, 20588661256762211085), (30720, 1, 104, 0, 20365244583454626798),
  (32768, 1, 98, 0, 20023620486931979123), (34816, 1, 92, 0, 19713446825576065944),
  (36864, 1, 87, 0, 19303589526181321312), (38912, 1, 82, 0, 18821234088400189192)]

lemma n77_s9_b2_T1_1_ok : n77_s9_okM1 n77_s9_b2_zB n77_s9_b2_T1_1 = true := by
  decide +kernel

def n77_s9_b2_T1_2 : List n77_s9_Ent := [
  (40960, 1, 78, 0, 18278951741930580338), (43008, 1, 74, 0, 17686806730771149293),
  (45056, 1, 71, 0, 17053869353005074190), (47104, 1, 68, 0, 16376662997762386409),
  (49152, 1, 65, 0, 15651057518188370819), (53248, 1, 60, 0, 14172194722177534465),
  (57344, 1, 56, 0, 12585831117762063341), (61440, 2, 53, 0, 10690571400136924458)]

lemma n77_s9_b2_T1_2_ok : n77_s9_okM1 n77_s9_b2_zB n77_s9_b2_T1_2 = true := by
  decide +kernel

def n77_s9_b2_T1_3 : List n77_s9_Ent := [
  (65536, 2, 49, 0, 9076550521911532518), (73728, 2, 44, 0, 6279042014856236299),
  (81920, 2, 40, 0, 3730641280122115869), (90112, 2, 36, 0, 1864021944230224786),
  (98304, 2, 34, 0, 771789318109158035), (114688, 2, 29, 0, 2319164004737037544),
  (131072, 3, 26, 0, 7272383998929835128), (147456, 3, 23, 0, 11437349688463881823)]

lemma n77_s9_b2_T1_3_ok : n77_s9_okM1 n77_s9_b2_zB n77_s9_b2_T1_3 = true := by
  decide +kernel

def n77_s9_b2_T1_4 : List n77_s9_Ent := [
  (163840, 3, 21, 0, 12398554456941832459), (180224, 4, 20, 0, 11327229051554441487),
  (196608, 4, 18, 0, 9119975553297531560), (212992, 4, 17, 0, 7228436728744368569),
  (229376, 4, 16, 0, 6230668462903633457), (262144, 5, 15, 0, 8073049563914986426),
  (294912, 5, 13, 0, 9223307946409214212), (327680, 6, 12, 0, 8560902870995046642)]

lemma n77_s9_b2_T1_4_ok : n77_s9_okM1 n77_s9_b2_zB n77_s9_b2_T1_4 = true := by
  decide +kernel

def n77_s9_b2_T1_5 : List n77_s9_Ent := [
  (360448, 7, 11, 0, 7535612479619184437), (393216, 7, 11, 0, 7851888826676844209),
  (458752, 8, 10, 0, 7880270226685806072), (524288, 9, 10, 0, 7445276830808583904),
  (589824, 10, 10, 0, 7322924549255258732), (655360, 11, 10, 0, 7039691704905208714),
  (786432, 14, 10, 0, 6752008898283495191), (917504, 16, 10, 0, 6494965073836579461)]

lemma n77_s9_b2_T1_5_ok : n77_s9_okM1 n77_s9_b2_zB n77_s9_b2_T1_5 = true := by
  decide +kernel

def n77_s9_b2_T1 : List n77_s9_Ent :=
  n77_s9_b2_T1_0 ++ n77_s9_b2_T1_1 ++ n77_s9_b2_T1_2 ++ n77_s9_b2_T1_3 ++ n77_s9_b2_T1_4 ++
  n77_s9_b2_T1_5

lemma n77_s9_b2_T1_ok :
    n77_s9_okM1 n77_s9_b2_zB n77_s9_b2_T1 = true := by
  simp only [n77_s9_b2_T1,
    n77_s9_okM1_app, n77_s9_b2_T1_0_ok, n77_s9_b2_T1_1_ok, n77_s9_b2_T1_2_ok, n77_s9_b2_T1_3_ok,
    n77_s9_b2_T1_4_ok, n77_s9_b2_T1_5_ok, Bool.and_self]

def n77_s9_b2_T2_0 : List n77_s9_Ent := [
  (32527, 1, 98, 0, -14326561242744504416), (36623, 1, 87, 0, -14680183864566879315),
  (40719, 1, 79, 0, -14610843355939612888), (44815, 1, 72, 0, -14027368485590542367),
  (48911, 1, 66, 0, -12854712842514079744), (53007, 1, 61, 0, -10952612980836783437),
  (57103, 1, 56, 0, -8376012573851140627), (61199, 2, 53, 0, -5484276157915281898)]

lemma n77_s9_b2_T2_0_ok : n77_s9_okM2 n77_s9_b2_zB n77_s9_b2_T2_0 = true := by
  decide +kernel

def n77_s9_b2_T2_1 : List n77_s9_Ent := [
  (65295, 2, 50, 0, -2101855386203180350), (67343, 2, 48, 0, -365116565536342150),
  (69391, 2, 47, 0, 1242407936027459308), (71439, 2, 45, 0, 2700169714584194690),
  (73487, 2, 44, 0, 4004261769939574073), (75535, 2, 43, 0, 5088655225343228644),
  (77583, 2, 42, 0, 5994523267800275119), (79631, 2, 41, 0, 6757883307801231974)]

lemma n77_s9_b2_T2_1_ok : n77_s9_okM2 n77_s9_b2_zB n77_s9_b2_T2_1 = true := by
  decide +kernel

def n77_s9_b2_T2_2 : List n77_s9_Ent := [
  (81679, 2, 40, 0, 7375697219202855952), (83727, 2, 39, 0, 7898104330591978214),
  (85775, 2, 38, 0, 8288601572903494420), (87823, 2, 37, 0, 8564468247615190122),
  (89871, 2, 37, 0, 8736927163611137357), (91919, 2, 36, 0, 8810594518804363797),
  (93967, 2, 35, 0, 8789319543853699423), (98063, 2, 34, 0, 8488805909007432397)]

lemma n77_s9_b2_T2_2_ok : n77_s9_okM2 n77_s9_b2_zB n77_s9_b2_T2_2 = true := by
  decide +kernel

def n77_s9_b2_T2_3 : List n77_s9_Ent := [
  (102159, 2, 32, 0, 8106733868424370966), (106255, 2, 31, 0, 7461255344152599447),
  (114447, 2, 29, 0, 5636649067319113282), (122639, 3, 28, 0, 3343191671895257299),
  (130831, 3, 26, 0, 985133116844697376), (147215, 3, 23, 0, -2726433959076496597),
  (163599, 3, 21, 0, -4536108494796550879), (196367, 4, 18, 0, 236255754033021165)]

lemma n77_s9_b2_T2_3_ok : n77_s9_okM2 n77_s9_b2_zB n77_s9_b2_T2_3 = true := by
  decide +kernel

def n77_s9_b2_T2_4 : List n77_s9_Ent := [
  (229135, 4, 16, 0, 3575947860652550743), (294671, 5, 13, 0, -1756110816080838362),
  (360207, 7, 11, 0, 1270464039462597421), (425743, 8, 10, 0, -1064583777613280906),
  (556815, 10, 10, 0, -1013856383662185026), (818959, 14, 10, 0, -1498151307933103946)]

lemma n77_s9_b2_T2_4_ok : n77_s9_okM2 n77_s9_b2_zB n77_s9_b2_T2_4 = true := by
  decide +kernel

def n77_s9_b2_T2 : List n77_s9_Ent :=
  n77_s9_b2_T2_0 ++ n77_s9_b2_T2_1 ++ n77_s9_b2_T2_2 ++ n77_s9_b2_T2_3 ++ n77_s9_b2_T2_4

lemma n77_s9_b2_T2_ok :
    n77_s9_okM2 n77_s9_b2_zB n77_s9_b2_T2 = true := by
  simp only [n77_s9_b2_T2,
    n77_s9_okM2_app, n77_s9_b2_T2_0_ok, n77_s9_b2_T2_1_ok, n77_s9_b2_T2_2_ok, n77_s9_b2_T2_3_ok,
    n77_s9_b2_T2_4_ok, Bool.and_self]

def n77_s9_b2_TD_0 : List n77_s9_Ent := [
  (4096, 0, 0, 64950155513218393331, 65222901522948622807),
  (8192, 0, 0, 52163846868015737671, 52709338887476196622),
  (12288, 0, 0, 44684335787925453692, 45502573817116142119),
  (14336, 0, 0, 41840757648363678040, 42795368682419481204),
  (16384, 0, 0, 39377538222813082011, 40468522261733999913),
  (18432, 0, 0, 37204824707835169713, 38432181751621202353),
  (20480, 0, 0, 35261266240021179971, 36624996288672327348),
  (22528, 0, 0, 33503103745551558567, 35003206799067820682),
  (24576, 0, 0, 31898027142722798032, 33534503201104174885),
  (26624, 0, 0, 30421499799302323918, 32194348862548815509),
  (28672, 0, 0, 29054449003161022380, 30963671071272628708),
  (30720, 0, 0, 27781755159930895992, 29827350232907617058),
  (32527, 0, 0, 26727401888193590665, 28893322166146514041),
  (32768, 0, 0, 26591229577610426352, 28773197655452262156),
  (34816, 0, 0, 25472902694397224127, 27791243777104174668),
  (36623, 0, 0, 24539508381265025513, 26978174668948178364),
  (36864, 0, 0, 24418516062632514054, 26873230150204579333),
  (38912, 0, 0, 23421151869083111519, 26012238961520291536),
  (40719, 0, 0, 22583814907542521698, 25295227204955904025),
  (40960, 0, 0, 22474957594818524311, 25202417692120819065),
  (43008, 0, 0, 21574937923070738401, 24438771025238147893),
  (44815, 0, 0, 20815729706132934367, 23799888013276546169),
  (45056, 0, 0, 20716795100348902907, 23717001207381427137),
  (47104, 0, 0, 19896804812579429756, 23033383924477068724),
  (48911, 0, 0, 19202388256188151563, 22459292573061992841),
  (49152, 0, 0, 19111718497520142373, 22384670614282896078),
  (53007, 0, 0, 17718870471688958830, 21248520798293029583),
  (53248, 0, 0, 17635191154099668258, 21180889280592651439),
  (57103, 0, 0, 16345829976610183426, 20148226312944483654),
  (57344, 0, 0, 16268140357958366720, 20086584494181579376),
  (61199, 0, 0, 15067946633684920243, 19143088979749449947),
  (61440, 0, 0, 14995446514728240332, 19086636660681682463),
  (65295, 0, 0, 13872881436419149677, 18220769792213908856),
  (65536, 0, 0, 13804920932407770692, 18168857088091442299),
  (67343, 0, 0, 13303181432184984337, 17787442792844858254),
  (69391, 0, 0, 12750549938148394806, 17371184303673383461),
  (71439, 0, 0, 12213993872462576321, 16971001242852679713),
  (73487, 0, 0, 11692604378244818694, 16585984753500036824),
  (73728, 0, 0, 11632207417429858394, 16541635592573988952),
  (75535, 0, 0, 11185547560499150590, 16215300940619483458),
  (77583, 0, 0, 10692056462480121068, 15858182847465568673),
  (79631, 0, 0, 10211424087662364413, 15513923477512926756),
  (81679, 0, 0, 9742997307950122799, 15181869702665799880),
  (81920, 0, 0, 9688648949615868651, 15143569144220458159),
  (83727, 0, 0, 9286171526398290330, 14861416925979082149),
  (85775, 0, 0, 8840385985008489371, 14552004389454395927),
  (87823, 0, 0, 8405119626245907127, 14253111035556928421),
  (89871, 0, 0, 7979887431668882025, 13964251845845018057),
  (90112, 0, 0, 7930486455146247248, 13930898669211295707),
  (91919, 0, 0, 7564237173150332157, 13684974592191582926),
  (93967, 0, 0, 7157746522125651134, 13414856946032016641),
  (98063, 0, 0, 6370689024009884710, 12900545457646479692),
  (98304, 0, 0, 6325409852317486713, 12871314085842994123),
  (102159, 0, 0, 5615842836119984722, 12418445279486809180),
  (106255, 0, 0, 4890674718788476795, 11966023171885530728),
  (114447, 0, 0, 3520635622774664006, 11141476095332176890),
  (114688, 0, 0, 3481831712755711060, 11118719985202136372),
  (122639, 0, 0, 2245352311174534817, 10411684803192506652),
  (130831, 0, 0, 1052561242173540029, 9764385753651970815),
  (131072, 0, 0, 1018612287205115032, 9746484598572458245),
  (147215, 0, 0, -1123927465760280049, 8678881084639068638),
  (147456, 0, 0, -1154101227772797266, 8664755122515463849),
  (163599, 0, 0, -3070505531760670265, 7823287057559596324),
  (163840, 0, 0, -3097659695586787008, 7812180693622392008),
  (180224, 0, 0, -4855822190056408412, 7145002238073688506),
  (196367, 0, 0, -6438273099754035753, 6637487567408066639),
  (196608, 0, 0, -6460898792885168947, 6630909674165845873),
  (212992, 0, 0, -7937426136305643062, 6245366369666289659),
  (229135, 0, 0, -9285085180749968168, 5972643564253970027),
  (229376, 0, 0, -9304476932446944599, 5969299612445906024),
  (262144, 0, 0, -11767696357997540628, 5688048264737145798),
  (294671, 0, 0, -13925329161457755888, 5696335739229853914),
  (294912, 0, 0, -13940409872975452926, 5697302827601069303),
  (327680, 0, 0, -15883968340789442668, 5935712437628915364),
  (360207, 0, 0, -17629792988473871178, 6355808067897410230),
  (360448, 0, 0, -17642130835259064072, 6359518021001129764),
  (393216, 0, 0, -19247207438087824607, 6936409496014205032),
  (425743, 0, 0, -20713295602192840075, 7636241609862112939),
  (458752, 0, 0, -22090785577649600259, 8456767512136100986),
  (524288, 0, 0, -24554005003200196288, 10357484242269176564),
  (556815, 0, 0, -25664349516118929406, 11413060007303366821),
  (589824, 0, 0, -26726718518178108586, 12548706882974935872),
  (655360, 0, 0, -28670276985992098328, 14969084570844617736),
  (786432, 0, 0, -32033516083290480266, 20333717784913579011),
  (818959, 0, 0, -32781121332817239086, 21752032813339743567),
  (917504, 0, 0, -34877094222852255919, 26218011956719146571)]

lemma n77_s9_b2_TD_0_ok : n77_s9_okD 2727460097302294754 n77_s9_b2_TD_0 = true := by
  decide +kernel

def n77_s9_b2_TD : List n77_s9_Ent :=
  n77_s9_b2_TD_0

lemma n77_s9_b2_TD_ok :
    n77_s9_okD 2727460097302294754 n77_s9_b2_TD = true := by
  unfold n77_s9_b2_TD
  exact n77_s9_b2_TD_0_ok

def n77_s9_b2_TI_0 : List n77_s9_Ent := [
  (4096, 1, 824, 0, 16706609819396590915), (8192, 1, 402, 0, 28352976420409820789),
  (16384, 1, 197, 0, 46692952023142623282), (32768, 1, 98, 0, 73783397115523336811),
  (65536, 2, 49, 0, 110004297641636974088), (131072, 3, 26, 0, 151045714727085742422),
  (262144, 5, 15, 0, 185664692627549193033)]

lemma n77_s9_b2_TI_0_ok : n77_s9_okI 2727460097302294754 n77_s9_b2_TI_0 = true := by
  decide +kernel

def n77_s9_b2_TI : List n77_s9_Ent :=
  n77_s9_b2_TI_0

lemma n77_s9_b2_TI_ok :
    n77_s9_okI 2727460097302294754 n77_s9_b2_TI = true := by
  unfold n77_s9_b2_TI
  exact n77_s9_b2_TI_0_ok

/-- The quadtree of the band. -/
def n77_s9_b2_tree : n77_s9_QT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf
  .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node
  .leaf .leaf (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node (.node
  .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node
  .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf))) (.node (.node (.node
  .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node
  .leaf .leaf (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf))) (.node (.node
  .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf))
  (.node (.node .leaf (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node
  .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node (.node .leaf
  .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf
  .leaf .leaf .leaf)) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf))) (.node (.node (.node .leaf
  .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf
  .leaf .leaf .leaf)) (.node .leaf .leaf .leaf .leaf) (.node (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf)) (.node (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf)))
  (.node (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf
  .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf)) (.node (.node .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf)) (.node (.node (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)
  .leaf (.node .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf
  .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node
  .leaf (.node .leaf .leaf .leaf .leaf) .leaf .leaf) (.node (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf))) (.node (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node
  .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf .leaf
  .leaf) .leaf .leaf .leaf) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf) (.node .leaf .leaf .leaf .leaf) .leaf) (.node .leaf .leaf .leaf .leaf)) (.node (.node
  .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf))
  (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf) (.node .leaf .leaf .leaf .leaf)))) (.node (.node (.node .leaf .leaf (.node .leaf .leaf
  .leaf .leaf) .leaf) .leaf (.node (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf
  .leaf) .leaf) (.node .leaf .leaf .leaf .leaf)) (.node .leaf .leaf .leaf .leaf) (.node (.node
  (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf) (.node .leaf .leaf
  .leaf .leaf) (.node .leaf .leaf .leaf .leaf) .leaf) (.node .leaf .leaf .leaf .leaf)) (.node
  (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf) .leaf) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node
  .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf)) (.node (.node (.node .leaf .leaf .leaf .leaf) .leaf .leaf
  .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf)) (.node (.node .leaf .leaf .leaf .leaf)
  .leaf (.node .leaf .leaf .leaf .leaf) .leaf) (.node (.node (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf)) (.node (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf)
  (.node (.node .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf))
  (.node .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)
  (.node (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf
  .leaf .leaf .leaf) .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf)) .leaf) (.node .leaf .leaf .leaf .leaf) (.node (.node (.node
  .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf
  .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node .leaf .leaf .leaf .leaf))

lemma n77_s9_b2_tree_ok :
    n77_s9_chkL 2727460097302294754 3520054271469995834 n77_s9_b2_T1 n77_s9_b2_T2 n77_s9_b2_TD
    n77_s9_b2_TI (971 / 1000 : ℚ) 32527 0 1048576 n77_s9_b2_tree = true := by
  decide +kernel

/-- **v281 Lemma P390 on the band** `1484/10⁴ ≤ ε ≤ 1920/10⁴`. -/
theorem n77_s9_b2_P390 {ε : ℝ} (he1 : (1484 : ℝ) / 10000 ≤ ε)
    (he2 : ε ≤ (1920 : ℝ) / 10000) {a b : ℝ} (ha : Real.pi / (2 * Real.cos ε) ≤ a) (hb : 0 ≤ b) :
    n77_s9_Lam a b ε ≤ 1.01 * Real.cos ε - 0.02 :=
  n77_s9_band_eps (p1 := 1484) (p2 := 1920) (E := n77_s9_b2_E) (sN := 2727460097302294754)
    (hN := 3520054271469995834) (M := (971 / 1000 : ℚ)) (A := 32527) (H := 1048576)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    n77_s9_b2_hE n77_s9_b2_hE1 n77_s9_b2_hE2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) n77_s9_b2_T1_ok n77_s9_b2_T2_ok n77_s9_b2_TD_ok
    n77_s9_b2_TI_ok n77_s9_b2_tree_ok (by decide +kernel)
    (by decide +kernel) (by exact_mod_cast he1) (by exact_mod_cast he2) ha hb

end MockTheta.N77
