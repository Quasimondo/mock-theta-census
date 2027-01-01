module

public import MockTheta.N77S9P390D

/-!
# v281 Lemma P390: the band 1222/10⁴ ≤ ε ≤ 1484/10⁴

Generated certificate (tables of `g₁`, `g₂`, `D`, `∫D` and a quadtree with 1027 leaves),
checked by `decide +kernel`; see `MockTheta.N77S9P390D`.
-/

@[expose] public section

open QSeries.Ball QSeries.Ball.CBall

namespace MockTheta.N77

/-- The ball of `e^{iε}` on the band. -/
def n77_s9_b1_E : CBall := ⟨18278157610582346541, 2488236581125096144, 276879781021313580⟩

lemma n77_s9_b1_hE : expB8 ⟨0, 2495844473172902333, 241652347365595130⟩ = some n77_s9_b1_E := by
  decide +kernel

lemma n77_s9_b1_hE1 : expB8 (mulI (ofRat 1222 10000)) =
    some ⟨18309184242620953090, 2248586064774719537, 1776⟩ := by
  decide +kernel

lemma n77_s9_b1_hE2 : expB8 (mulI (ofRat 1484 10000)) =
    some ⟨18243994308773564451, 2727460097302296565, 1811⟩ := by
  decide +kernel

def n77_s9_b1_zB : CBall := ⟨n77_s9_b1_E.im, -n77_s9_b1_E.re, n77_s9_b1_E.rad⟩

def n77_s9_b1_T1_0 : List n77_s9_Ent := [
  (4096, 1, 1006, 0, 9736383723647781773), (8192, 1, 491, 0, 14418204211947001522),
  (10240, 1, 390, 0, 16007330662120188261), (12288, 1, 323, 0, 17245493722261823056),
  (14336, 1, 276, 0, 18196686267865008364), (16384, 1, 240, 0, 18904786176791340913),
  (17408, 1, 226, 0, 19182922381059425329), (18432, 1, 213, 0, 19411487933834580813)]

lemma n77_s9_b1_T1_0_ok : n77_s9_okM1 n77_s9_b1_zB n77_s9_b1_T1_0 = true := by
  decide +kernel

def n77_s9_b1_T1_1 : List n77_s9_Ent := [
  (19456, 1, 202, 0, 19594874427904814419), (20480, 1, 191, 0, 19737169723356452041),
  (21504, 1, 182, 0, 19838798336151785794), (22528, 1, 174, 0, 19905911158239188947),
  (23552, 1, 166, 0, 19937544937256400605), (24576, 1, 159, 0, 19936364813061470666),
  (25600, 1, 152, 0, 19905095055880736716), (26624, 1, 146, 0, 19844342886993395387)]

lemma n77_s9_b1_T1_1_ok : n77_s9_okM1 n77_s9_b1_zB n77_s9_b1_T1_1 = true := by
  decide +kernel

def n77_s9_b1_T1_2 : List n77_s9_Ent := [
  (27648, 1, 141, 0, 19755833914856943758), (28672, 1, 136, 0, 19640852953606369993),
  (29696, 1, 131, 0, 19500120139274263807), (30720, 1, 127, 0, 19333566547937358427),
  (31744, 1, 122, 0, 19139343591947134437), (32768, 1, 119, 0, 18927938643277657886),
  (33792, 1, 115, 0, 18718012891579174105), (34816, 1, 112, 0, 18483640654144412928)]

lemma n77_s9_b1_T1_2_ok : n77_s9_okM1 n77_s9_b1_zB n77_s9_b1_T1_2 = true := by
  decide +kernel

def n77_s9_b1_T1_3 : List n77_s9_Ent := [
  (35840, 1, 108, 0, 18228591107564647341), (36864, 1, 105, 0, 17955419386169184865),
  (37888, 1, 102, 0, 17665420859403003600), (38912, 1, 100, 0, 17360331984701262395),
  (39936, 1, 97, 0, 17041742628200665239), (40960, 1, 95, 0, 16709078875368500186),
  (43008, 1, 90, 0, 16006205124137665644), (45056, 1, 86, 0, 15263119523909867131)]

lemma n77_s9_b1_T1_3_ok : n77_s9_okM1 n77_s9_b1_zB n77_s9_b1_T1_3 = true := by
  decide +kernel

def n77_s9_b1_T1_4 : List n77_s9_Ent := [
  (47104, 1, 82, 0, 14479015004302444228), (49152, 1, 79, 0, 13658837502987720081),
  (51200, 1, 76, 0, 12822456407427160432), (53248, 1, 73, 0, 11957393214687338614),
  (57344, 1, 68, 0, 10177453747079595850), (61440, 2, 63, 0, 8278597748159885308),
  (65536, 2, 60, 0, 6479575316596800215), (69632, 2, 56, 0, 4785179760440933619)]

lemma n77_s9_b1_T1_4_ok : n77_s9_okM1 n77_s9_b1_zB n77_s9_b1_T1_4 = true := by
  decide +kernel

def n77_s9_b1_T1_5 : List n77_s9_Ent := [
  (73728, 2, 53, 0, 3117487298129275501), (81920, 2, 48, 0, 135154205107390501),
  (90112, 2, 44, 0, -2125196346353947894), (98304, 2, 40, 0, -3427357664410806147),
  (106496, 2, 37, 0, -3337931189654384708), (114688, 2, 35, 0, -1752739912257077569),
  (131072, 3, 31, 0, 5146506959819914410), (139264, 3, 29, 0, 8555340997746553846)]

lemma n77_s9_b1_T1_5_ok : n77_s9_okM1 n77_s9_b1_zB n77_s9_b1_T1_5 = true := by
  decide +kernel

def n77_s9_b1_T1_6 : List n77_s9_Ent := [
  (147456, 3, 28, 0, 10701967445284636955), (155648, 3, 26, 0, 11576107341081195648),
  (163840, 3, 25, 0, 11521704352100007984), (172032, 3, 24, 0, 10747513918766881679),
  (180224, 4, 23, 0, 9432099478824249550), (196608, 4, 22, 0, 6131974234322660452),
  (212992, 4, 20, 0, 3302582991421312176), (229376, 4, 19, 0, 2064763313837733055)]

lemma n77_s9_b1_T1_6_ok : n77_s9_okM1 n77_s9_b1_zB n77_s9_b1_T1_6 = true := by
  decide +kernel

def n77_s9_b1_T1_7 : List n77_s9_Ent := [
  (262144, 5, 17, 0, 5683542287443436294), (294912, 5, 15, 0, 7860246208852250711),
  (327680, 6, 14, 0, 5784647858864671851), (360448, 7, 13, 0, 4171696505451412681),
  (393216, 7, 12, 0, 5521546055032440544), (458752, 8, 11, 0, 5476579467119399813),
  (524288, 9, 10, 0, 5272548669598952648), (589824, 10, 10, 0, 5208940667933530161)]

lemma n77_s9_b1_T1_7_ok : n77_s9_okM1 n77_s9_b1_zB n77_s9_b1_T1_7 = true := by
  decide +kernel

def n77_s9_b1_T1_8 : List n77_s9_Ent := [
  (655360, 11, 10, 0, 5075141436290826226), (786432, 14, 10, 0, 4940392813167763117),
  (917504, 16, 10, 0, 4821159925962667045)]

lemma n77_s9_b1_T1_8_ok : n77_s9_okM1 n77_s9_b1_zB n77_s9_b1_T1_8 = true := by
  decide +kernel

def n77_s9_b1_T1 : List n77_s9_Ent :=
  n77_s9_b1_T1_0 ++ n77_s9_b1_T1_1 ++ n77_s9_b1_T1_2 ++ n77_s9_b1_T1_3 ++ n77_s9_b1_T1_4 ++
  n77_s9_b1_T1_5 ++ n77_s9_b1_T1_6 ++ n77_s9_b1_T1_7 ++ n77_s9_b1_T1_8

lemma n77_s9_b1_T1_ok :
    n77_s9_okM1 n77_s9_b1_zB n77_s9_b1_T1 = true := by
  simp only [n77_s9_b1_T1,
    n77_s9_okM1_app, n77_s9_b1_T1_0_ok, n77_s9_b1_T1_1_ok, n77_s9_b1_T1_2_ok, n77_s9_b1_T1_3_ok,
    n77_s9_b1_T1_4_ok, n77_s9_b1_T1_5_ok, n77_s9_b1_T1_6_ok, n77_s9_b1_T1_7_ok,
    n77_s9_b1_T1_8_ok, Bool.and_self]

def n77_s9_b1_T2_0 : List n77_s9_Ent := [
  (32411, 1, 120, 0, -15143376233244414114), (36507, 1, 106, 0, -15728040750067517253),
  (40603, 1, 96, 0, -15856628120701167907), (44699, 1, 87, 0, -15439533561384929671),
  (48795, 1, 80, 0, -14375288163095415176), (52891, 1, 73, 0, -12519332016710298815),
  (56987, 1, 68, 0, -9803092670870118857), (61083, 2, 64, 0, -6333196375505513281)]

lemma n77_s9_b1_T2_0_ok : n77_s9_okM2 n77_s9_b1_zB n77_s9_b1_T2_0 = true := by
  decide +kernel

def n77_s9_b1_T2_1 : List n77_s9_Ent := [
  (63131, 2, 62, 0, -4346209169031249385), (65179, 2, 60, 0, -2342127890309210085),
  (67227, 2, 58, 0, -363543701316603425), (69275, 2, 56, 0, 1457056063108551229),
  (71323, 2, 55, 0, 3087993801474158471), (72347, 2, 54, 0, 3830552626036443555),
  (73371, 2, 53, 0, 4494985732074892804), (74395, 2, 53, 0, 5099783901114856123)]

lemma n77_s9_b1_T2_1_ok : n77_s9_okM2 n77_s9_b1_zB n77_s9_b1_T2_1 = true := by
  decide +kernel

def n77_s9_b1_T2_2 : List n77_s9_Ent := [
  (75419, 2, 52, 0, 5656989258587602471), (76443, 2, 51, 0, 6171165235324753358),
  (77467, 2, 51, 0, 6640908244813515945), (78491, 2, 50, 0, 7066585630661859929),
  (79515, 2, 49, 0, 7449599594991541292), (80539, 2, 49, 0, 7790383481012574531),
  (81563, 2, 48, 0, 8095298113689935293), (82587, 2, 48, 0, 8369055897959117928)]

lemma n77_s9_b1_T2_2_ok : n77_s9_okM2 n77_s9_b1_zB n77_s9_b1_T2_2 = true := by
  decide +kernel

def n77_s9_b1_T2_3 : List n77_s9_Ent := [
  (83611, 2, 47, 0, 8605173797463870118), (84635, 2, 46, 0, 8806166371872420515),
  (85659, 2, 46, 0, 8974207933790704505), (86683, 2, 45, 0, 9109824361468348961),
  (87707, 2, 45, 0, 9219639989673082389), (88731, 2, 44, 0, 9299275622365414738),
  (89755, 2, 44, 0, 9351541238430108071), (91803, 2, 43, 0, 9378947875602577005)]

lemma n77_s9_b1_T2_3_ok : n77_s9_okM2 n77_s9_b1_zB n77_s9_b1_T2_3 = true := by
  decide +kernel

def n77_s9_b1_T2_4 : List n77_s9_Ent := [
  (93851, 2, 42, 0, 9309907133719774885), (95899, 2, 41, 0, 9148099439797911238),
  (97947, 2, 40, 0, 8917838689292456695), (99995, 2, 40, 0, 8655848950839583563),
  (102043, 2, 39, 0, 8323119661036198059), (106139, 2, 38, 0, 7481053398648761725),
  (110235, 2, 36, 0, 6456214253322228243), (114331, 2, 35, 0, 5295386207319111806)]

lemma n77_s9_b1_T2_4_ok : n77_s9_okM2 n77_s9_b1_zB n77_s9_b1_T2_4 = true := by
  decide +kernel

def n77_s9_b1_T2_5 : List n77_s9_Ent := [
  (122523, 3, 33, 0, 2660106350195599272), (130715, 3, 31, 0, -56506969603634398),
  (138907, 3, 29, 0, -2522769395608900234), (147099, 3, 28, 0, -4645787382016869243),
  (163483, 3, 25, 0, -6886148754528286841), (179867, 4, 23, 0, -5175556570180981857),
  (196251, 4, 22, 0, -547850918775047952), (229019, 4, 19, 0, 3785035243583811972)]

lemma n77_s9_b1_T2_5_ok : n77_s9_okM2 n77_s9_b1_zB n77_s9_b1_T2_5 = true := by
  decide +kernel

def n77_s9_b1_T2_6 : List n77_s9_Ent := [
  (261787, 5, 17, 0, -445137176063665522), (294555, 5, 15, 0, -3444830917054072379),
  (360091, 7, 13, 0, 1228098471174100507), (425627, 8, 12, 0, -2180452242566847197),
  (556699, 10, 10, 0, -1764693631782432788), (818843, 14, 10, 0, -1594678547818124471)]

lemma n77_s9_b1_T2_6_ok : n77_s9_okM2 n77_s9_b1_zB n77_s9_b1_T2_6 = true := by
  decide +kernel

def n77_s9_b1_T2 : List n77_s9_Ent :=
  n77_s9_b1_T2_0 ++ n77_s9_b1_T2_1 ++ n77_s9_b1_T2_2 ++ n77_s9_b1_T2_3 ++ n77_s9_b1_T2_4 ++
  n77_s9_b1_T2_5 ++ n77_s9_b1_T2_6

lemma n77_s9_b1_T2_ok :
    n77_s9_okM2 n77_s9_b1_zB n77_s9_b1_T2 = true := by
  simp only [n77_s9_b1_T2,
    n77_s9_okM2_app, n77_s9_b1_T2_0_ok, n77_s9_b1_T2_1_ok, n77_s9_b1_T2_2_ok, n77_s9_b1_T2_3_ok,
    n77_s9_b1_T2_4_ok, n77_s9_b1_T2_5_ok, n77_s9_b1_T2_6_ok, Bool.and_self]

def n77_s9_b1_TD_0 : List n77_s9_Ent := [
  (4096, 0, 0, 68511653741555028669, 68736512348032500446),
  (8192, 0, 0, 55725345096352373009, 56175062309307316562),
  (10240, 0, 0, 51609073113560470969, 52171219629754150410),
  (12288, 0, 0, 48245834016262089030, 48920409835694504359),
  (14336, 0, 0, 45402255876700313378, 46189260999371464595),
  (16384, 0, 0, 42939036451149717350, 43838470877059604455),
  (17408, 0, 0, 41820709567936515125, 42776358645465770174),
  (18432, 0, 0, 40766322936171805052, 41778186665320428045),
  (19456, 0, 0, 39768958742622402517, 40837037123390393454),
  (20480, 0, 0, 38822764468357815309, 39947057500745174190),
  (21504, 0, 0, 37922744796610029399, 39103252480616756224),
  (22528, 0, 0, 37064601973888193905, 38301324309514288674),
  (23552, 0, 0, 36244611686118720754, 37537548673364183467),
  (24576, 0, 0, 35459525371059433371, 36808677009924264028),
  (25600, 0, 0, 34706492485565913269, 36111858776050111870),
  (26624, 0, 0, 33982998027638959256, 35444578969742525801),
  (27648, 0, 0, 33286811856081521073, 34804607449804455562),
  (28672, 0, 0, 32615947231497657718, 34189957476839960151),
  (29696, 0, 0, 31968626635730464360, 33598851532692134737),
  (30720, 0, 0, 31343253388267531330, 33029692936848569651),
  (31744, 0, 0, 30738387918429538290, 32481042118629944555),
  (32411, 0, 0, 30354803735014535159, 32134074314736541443),
  (32768, 0, 0, 30152727805947061690, 31951596657766835899),
  (33792, 0, 0, 29585090893797909926, 31440174397237052079),
  (34816, 0, 0, 29034400922733859465, 30945699077792369562),
  (35840, 0, 0, 28499675248705755678, 30467188055383633719),
  (36507, 0, 0, 28159527711945687118, 30163656898145165178),
  (36864, 0, 0, 27980014290969149392, 30003741749266395377),
  (37888, 0, 0, 27474592426238828322, 29554534536155442251),
  (38912, 0, 0, 26982650097419746857, 29118806858955728730),
  (39936, 0, 0, 26503486947548675277, 28695858360704025094),
  (40603, 0, 0, 26197939086147207505, 28426926878824157341),
  (40960, 0, 0, 26036455823155159649, 28285041887929877410),
  (43008, 0, 0, 25136436151407373739, 27497451519420827389),
  (44699, 0, 0, 24425037740988518907, 26878884140142940519),
  (45056, 0, 0, 24278293328685538246, 26751737999937727784),
  (47104, 0, 0, 23458303040916065094, 26044177015406990520),
  (48795, 0, 0, 22807687751958322685, 25486392757590216073),
  (49152, 0, 0, 22673216725856777711, 25371520003586439025),
  (51200, 0, 0, 21920183840363257609, 24730916421331654811),
  (52891, 0, 0, 21320781609965337589, 24224345222074702753),
  (53248, 0, 0, 21196689382436303596, 24119851266643436686),
  (56987, 0, 0, 19944839346149498431, 23073261564736335371),
  (57344, 0, 0, 19829638586295002058, 22977659076979606924),
  (61083, 0, 0, 18664443029444742717, 22017723854509051433),
  (61440, 0, 0, 18556944743064875671, 21929823840226952313),
  (63131, 0, 0, 18056100077131452828, 21521810205434497432),
  (65179, 0, 0, 17467180420099375454, 21045319851641155946),
  (65536, 0, 0, 17366419160744406030, 20964156864383954448),
  (67227, 0, 0, 16896482036126146966, 20587050770906663346),
  (69275, 0, 0, 16342911143879663412, 20145909181898915680),
  (69632, 0, 0, 16248092277531203805, 20070688587648223999),
  (71323, 0, 0, 15805469584772125349, 19720896926030113505),
  (72347, 0, 0, 15542508830184382335, 19514150823061738435),
  (73371, 0, 0, 15283243991559706558, 19311100636056430603),
  (73728, 0, 0, 15193705645766493732, 19241160562360985702),
  (74395, 0, 0, 15027572614956508921, 19111643911072600910),
  (75419, 0, 0, 14775396448424076868, 18915682396159536801),
  (76443, 0, 0, 14526621215313927902, 18723121814668755779),
  (77467, 0, 0, 14281156402674682306, 18533871653648878127),
  (78491, 0, 0, 14038915063541893373, 18347844966135457138),
  (79515, 0, 0, 13799813632042125140, 18164958186255056849),
  (80539, 0, 0, 13563771750327377696, 17985130956159677349),
  (81563, 0, 0, 13330712106442984076, 17808285963894651673),
  (81920, 0, 0, 13250147177952503990, 17747319307501939512),
  (82587, 0, 0, 13100560282310439707, 17634348791381475248),
  (83611, 0, 0, 12873244611077238868, 17463247771767642353),
  (84635, 0, 0, 12648696043149528848, 17294913855459300277),
  (85659, 0, 0, 12426848020280995963, 17129280484210135336),
  (86683, 0, 0, 12207636357143524292, 16966283472692031609),
  (87707, 0, 0, 11990999129852396808, 16805860897020272069),
  (88731, 0, 0, 11776876570961651316, 16647952989748894521),
  (89755, 0, 0, 11565210970484113167, 16492502040890724316),
  (90112, 0, 0, 11491984683482882586, 16438874025987261661),
  (91803, 0, 0, 11149029537158235271, 16188749910803582308),
  (93851, 0, 0, 10742030879423634619, 15894180556307717544),
  (95899, 0, 0, 10343818505801488409, 15608397485924307222),
  (97947, 0, 0, 9954021062482369271, 15331029345843923972),
  (98304, 0, 0, 9886908080654122051, 15283514636113444678),
  (99995, 0, 0, 9572290252250435701, 15061727838850726290),
  (102043, 0, 0, 9198298964405908824, 14800165854244935301),
  (106139, 0, 0, 8472322504318906209, 14299048000635404462),
  (106496, 0, 0, 8410380737233647936, 14256704505647914115),
  (110235, 0, 0, 7773838480337978547, 13825422583131948576),
  (114331, 0, 0, 7100840391914409231, 13377283101185851037),
  (114688, 0, 0, 7043329941092346399, 13339370922461556130),
  (122523, 0, 0, 5824306935463528721, 12550466857689914079),
  (130715, 0, 0, 4630422347043223728, 11806299482224552638),
  (131072, 0, 0, 4580110515541750370, 11775585922820847206),
  (138907, 0, 0, 3509132142776508918, 11134726490912781380),
  (139264, 0, 0, 3461783632328548145, 11106976252562588533),
  (147099, 0, 0, 2452111847426910017, 10527423408518126031),
  (147456, 0, 0, 2407397000563838072, 10502306833752822012),
  (155648, 0, 0, 1410032807014435537, 9954659853158363029),
  (163483, 0, 0, 504077014283843176, 9478823001284946295),
  (163840, 0, 0, 463838532749848330, 9458182791848719374),
  (172032, 0, 0, -436181138997937580, 9007880333055877017),
  (179867, 0, 0, -1257747153124425882, 8616433259786564341),
  (180224, 0, 0, -1294323961719773074, 8599454723288985075),
  (196251, 0, 0, -2865874594940959726, 7907740243879917602),
  (196608, 0, 0, -2899400564548533609, 7893812546370111644),
  (212992, 0, 0, -4375927907969007723, 7316719628859524635),
  (229019, 0, 0, -5714245890856411520, 6858237799784240016),
  (229376, 0, 0, -5742978704110309261, 6849103258628110201),
  (261787, 0, 0, -8181059366527958178, 6190293175932467567),
  (262144, 0, 0, -8206198129660905290, 6184752684897288381),
  (294555, 0, 0, -10356567769784150349, 5813653624496049605),
  (294912, 0, 0, -10378911644638817588, 5810908021739150292),
  (327680, 0, 0, -12322470112452807330, 5666218405744934758),
  (360091, 0, 0, -14062353268335094786, 5705605829584653586),
  (360448, 0, 0, -14080632606922428734, 5706924763095087563),
  (393216, 0, 0, -15685709209751189268, 5900717012086101238),
  (425627, 0, 0, -17146770599772570678, 6218926201786726111),
  (458752, 0, 0, -18529287349312964921, 6654876576163874003),
  (524288, 0, 0, -20992506774863560949, 7789394854252826392),
  (556699, 0, 0, -22099007919274505171, 8462164289563888453),
  (589824, 0, 0, -23165220289841473247, 9214419042914462512),
  (655360, 0, 0, -25108778757655462990, 10868598278740021186),
  (786432, 0, 0, -28472017854953844928, 14700834588720736084),
  (818843, 0, 0, -29217010062957723223, 15735112960438864072),
  (917504, 0, 0, -31315595994515620581, 19052731856438057266)]

lemma n77_s9_b1_TD_0_ok : n77_s9_okD 2248586064774717761 n77_s9_b1_TD_0 = true := by
  decide +kernel

def n77_s9_b1_TD : List n77_s9_Ent :=
  n77_s9_b1_TD_0

lemma n77_s9_b1_TD_ok :
    n77_s9_okD 2248586064774717761 n77_s9_b1_TD = true := by
  unfold n77_s9_b1_TD
  exact n77_s9_b1_TD_0_ok

def n77_s9_b1_TI_0 : List n77_s9_Ent := [
  (4096, 1, 1006, 0, 17414135105771306428), (8192, 1, 491, 0, 29758535595843608646),
  (16384, 1, 240, 0, 49466449272161127841), (32768, 1, 119, 0, 79182660216451653490),
  (65536, 2, 60, 0, 120233854272911838332), (131072, 3, 31, 0, 169402461417598057152),
  (262144, 5, 17, 0, 215292097909311410683)]

lemma n77_s9_b1_TI_0_ok : n77_s9_okI 2248586064774717761 n77_s9_b1_TI_0 = true := by
  decide +kernel

def n77_s9_b1_TI : List n77_s9_Ent :=
  n77_s9_b1_TI_0

lemma n77_s9_b1_TI_ok :
    n77_s9_okI 2248586064774717761 n77_s9_b1_TI = true := by
  unfold n77_s9_b1_TI
  exact n77_s9_b1_TI_0_ok

/-- The quadtree of the band. -/
def n77_s9_b1_tree : n77_s9_QT :=
  (.node (.node (.node (.node (.node (.node (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf
  .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf
  .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node (.node
  .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf (.node .leaf .leaf .leaf .leaf)) (.node .leaf
  .leaf .leaf .leaf) (.node .leaf (.node .leaf .leaf .leaf .leaf) .leaf .leaf))) (.node (.node
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf (.node .leaf .leaf
  .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node (.node
  .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node
  .leaf .leaf .leaf .leaf))) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf
  .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node .leaf .leaf (.node .leaf .leaf .leaf
  .leaf) .leaf)) (.node (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf) (.node .leaf (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf
  .leaf .leaf .leaf))) (.node (.node .leaf (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf
  .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf .leaf .leaf) (.node
  .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf))
  (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf) (.node .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf
  .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf))) (.node
  (.node .leaf .leaf .leaf .leaf) (.node .leaf (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf
  .leaf .leaf .leaf)) (.node .leaf .leaf .leaf .leaf) (.node .leaf (.node .leaf .leaf .leaf
  .leaf) .leaf (.node .leaf .leaf .leaf .leaf))) (.node (.node (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf)) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf
  .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf)) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf
  .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)))) (.node (.node (.node (.node .leaf .leaf
  .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node
  .leaf .leaf .leaf .leaf) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf
  .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf))) (.node
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf)) (.node (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf
  .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf
  .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node (.node
  .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node
  .leaf .leaf .leaf .leaf))) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)))) (.node (.node (.node
  .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node
  .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node (.node .leaf
  .leaf .leaf .leaf) .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node (.node (.node
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf)) (.node (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf
  .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf)) (.node .leaf (.node .leaf .leaf .leaf .leaf) .leaf (.node
  .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf))) (.node .leaf (.node
  .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf .leaf
  .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf))) (.node (.node (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf
  .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) .leaf) (.node
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf .leaf .leaf) .leaf .leaf .leaf))
  (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf) (.node .leaf .leaf .leaf .leaf)) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf
  .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) (.node
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)
  .leaf)) (.node (.node .leaf .leaf .leaf .leaf) (.node (.node .leaf .leaf .leaf .leaf) (.node
  .leaf .leaf .leaf .leaf) .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf)) (.node (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) .leaf
  .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf)))) (.node (.node (.node .leaf .leaf (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf
  .leaf .leaf)) (.node .leaf .leaf .leaf .leaf) (.node (.node .leaf .leaf .leaf .leaf) (.node
  .leaf .leaf .leaf .leaf) (.node (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf
  .leaf) .leaf) (.node .leaf .leaf .leaf .leaf)) (.node .leaf .leaf .leaf .leaf)) (.node .leaf
  .leaf (.node .leaf .leaf .leaf .leaf) .leaf) (.node (.node (.node .leaf .leaf .leaf .leaf)
  (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf)) (.node .leaf .leaf .leaf .leaf) (.node (.node .leaf .leaf .leaf .leaf) .leaf .leaf
  .leaf) (.node .leaf .leaf .leaf .leaf)) (.node .leaf .leaf .leaf .leaf)) (.node (.node (.node
  .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) .leaf)
  (.node (.node .leaf (.node .leaf .leaf .leaf .leaf) .leaf .leaf) (.node (.node .leaf .leaf
  .leaf .leaf) .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf)) (.node .leaf .leaf .leaf .leaf) (.node .leaf (.node .leaf .leaf .leaf .leaf) .leaf
  .leaf)) (.node (.node (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf)
  .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) .leaf)) (.node (.node
  (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf) (.node .leaf .leaf
  .leaf .leaf) (.node .leaf .leaf .leaf .leaf) .leaf) (.node (.node (.node .leaf .leaf .leaf
  .leaf) (.node .leaf (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf))
  (.node .leaf .leaf .leaf .leaf) (.node .leaf (.node .leaf .leaf .leaf .leaf) .leaf .leaf))
  (.node (.node .leaf .leaf (.node .leaf .leaf .leaf .leaf) .leaf) .leaf (.node .leaf .leaf .leaf
  .leaf) .leaf) (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) .leaf
  .leaf) (.node (.node .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) (.node .leaf .leaf .leaf
  .leaf)) (.node (.node .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.node (.node (.node .leaf
  .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf
  .leaf .leaf .leaf)) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node
  .leaf .leaf .leaf .leaf)) (.node .leaf .leaf .leaf .leaf)) (.node .leaf .leaf .leaf .leaf)
  (.node (.node (.node .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.node .leaf .leaf .leaf
  .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) .leaf)

lemma n77_s9_b1_tree_ok :
    n77_s9_chkL 2248586064774717761 2727460097302298376 n77_s9_b1_T1 n77_s9_b1_T2 n77_s9_b1_TD
    n77_s9_b1_TI (489 / 500 : ℚ) 32411 0 1048576 n77_s9_b1_tree = true := by
  decide +kernel

/-- **v281 Lemma P390 on the band** `1222/10⁴ ≤ ε ≤ 1484/10⁴`. -/
theorem n77_s9_b1_P390 {ε : ℝ} (he1 : (1222 : ℝ) / 10000 ≤ ε)
    (he2 : ε ≤ (1484 : ℝ) / 10000) {a b : ℝ} (ha : Real.pi / (2 * Real.cos ε) ≤ a) (hb : 0 ≤ b) :
    n77_s9_Lam a b ε ≤ 1.01 * Real.cos ε - 0.02 :=
  n77_s9_band_eps (p1 := 1222) (p2 := 1484) (E := n77_s9_b1_E) (sN := 2248586064774717761)
    (hN := 2727460097302298376) (M := (489 / 500 : ℚ)) (A := 32411) (H := 1048576)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    n77_s9_b1_hE n77_s9_b1_hE1 n77_s9_b1_hE2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) n77_s9_b1_T1_ok n77_s9_b1_T2_ok n77_s9_b1_TD_ok
    n77_s9_b1_TI_ok n77_s9_b1_tree_ok (by decide +kernel)
    (by decide +kernel) (by exact_mod_cast he1) (by exact_mod_cast he2) ha hb

end MockTheta.N77
