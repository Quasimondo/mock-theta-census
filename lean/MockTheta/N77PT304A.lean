module

public import MockTheta.N77PT304Core

/-!
# v273 Theorem 304: certificates for the odd `r` with `3 ≤ r ≤ 15`

Data and kernel checks for `MockTheta.N77.n77_pp_cert_not_dvd` (see `N77PT304Core`).
-/

@[expose] public section

namespace MockTheta.N77

open QSeries.KronList

/-! ### `r = 3` -/

/-- `c_n(x) mod Φ_3`, `n ≤ 1`, packed at `2^16`. -/
noncomputable def n77_pp_Ac3 : List (List ℕ) :=
  [[1],
  [65538]]

/-- `c_n(x^2) mod Φ_3`, packed at `2^16`. -/
noncomputable def n77_pp_Bc3 : List (List ℕ) :=
  [[1],
  [4294901761]]

/-- Data block for `r = 3`. -/
noncomputable def n77_pp_d3_0 : List ℕ :=
  [1]

/-- The rows of `U` for `r = 3`. -/
noncomputable def n77_pp_Uc3 : List (List ℕ) :=
  [n77_pp_d3_0]

/-- The rows for `r = 3`. -/
noncomputable def n77_pp_A3 : List (List ℤ) := n77_pp_rows 16 2 n77_pp_Ac3

/-- The rows for `r = 3`. -/
noncomputable def n77_pp_B3 : List (List ℤ) := n77_pp_rows 16 2 n77_pp_Bc3

/-- The rows for `r = 3`. -/
noncomputable def n77_pp_U3 : List (List ℤ) :=
  n77_pp_rows 65 2 n77_pp_Uc3

/-- `V`, `c` for `r = 3`. -/
noncomputable def n77_pp_VC3 : List (List ℤ) × List ℤ :=
  n77_pp_VC 65 266 2 (n77_pp_tab.getD 3 []) n77_pp_U3
    n77_pp_A3 n77_pp_B3.reverse

lemma n77_pp_recA3 : n77_pp_recOK 64 ((n77_pp_tab.getD 3 []).length - 1 + 3)
    (n77_pp_tab.getD 3 []) 3 1 n77_pp_A3 = true := by
  decide +kernel

lemma n77_pp_recB3 : n77_pp_recOK 64 ((n77_pp_tab.getD 3 []).length - 1 + 3)
    (n77_pp_tab.getD 3 []) 3 (3 - 1) n77_pp_B3 = true := by
  decide +kernel

lemma n77_pp_main3 : n77_pp_mainOK 65 133 3 2 (n77_pp_tab.getD 3 [])
    n77_pp_A3 n77_pp_B3 n77_pp_U3 n77_pp_VC3.1 n77_pp_VC3.2 = true := by
  decide +kernel

/-- No prime `ℓ ∤ 3` other than 2 divides `R_3` in `ℤ[ρ]`. -/
theorem n77_pp_t304_3 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hlr : ¬ ℓ ∣ 3) {ρ : ℂ}
    (hρ : IsPrimitiveRoot ρ 3) : ¬ n77_pp_DvdR 3 ℓ ρ :=
  n77_pp_cert_not_dvd (by norm_num) hℓ hlr
    (fun h ↦ hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 h))
    (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA3 n77_pp_recB3 n77_pp_main3 hρ

/-! ### `r = 5` -/

/-- `c_n(x) mod Φ_5`, `n ≤ 2`, packed at `2^16`. -/
noncomputable def n77_pp_Ac5 : List (List ℕ) :=
  [[1],
  [281470681743360],
  [281474976841730]]

/-- `c_n(x^4) mod Φ_5`, packed at `2^16`. -/
noncomputable def n77_pp_Bc5 : List (List ℕ) :=
  [[1],
  [18446462603027808256],
  [18446181119461031936]]

/-- Data block for `r = 5`. -/
noncomputable def n77_pp_d5_0 : List ℕ :=
  [7588550360256754183124882021280507662619786241896736634801112638500418322467651572]

/-- Data block for `r = 5`. -/
noncomputable def n77_pp_d5_1 : List ℕ :=
  [25711008708143844409106954907117402873588662545942528028311555]

/-- The rows of `U` for `r = 5`. -/
noncomputable def n77_pp_Uc5 : List (List ℕ) :=
  [n77_pp_d5_0, n77_pp_d5_1]

/-- The rows for `r = 5`. -/
noncomputable def n77_pp_A5 : List (List ℤ) := n77_pp_rows 16 4 n77_pp_Ac5

/-- The rows for `r = 5`. -/
noncomputable def n77_pp_B5 : List (List ℤ) := n77_pp_rows 16 4 n77_pp_Bc5

/-- The rows for `r = 5`. -/
noncomputable def n77_pp_U5 : List (List ℤ) :=
  n77_pp_rows 68 4 n77_pp_Uc5

/-- `V`, `c` for `r = 5`. -/
noncomputable def n77_pp_VC5 : List (List ℤ) × List ℤ :=
  n77_pp_VC 68 550 4 (n77_pp_tab.getD 5 []) n77_pp_U5
    n77_pp_A5 n77_pp_B5.reverse

lemma n77_pp_recA5 : n77_pp_recOK 64 ((n77_pp_tab.getD 5 []).length - 1 + 5)
    (n77_pp_tab.getD 5 []) 5 1 n77_pp_A5 = true := by
  decide +kernel

lemma n77_pp_recB5 : n77_pp_recOK 64 ((n77_pp_tab.getD 5 []).length - 1 + 5)
    (n77_pp_tab.getD 5 []) 5 (5 - 1) n77_pp_B5 = true := by
  decide +kernel

lemma n77_pp_main5 : n77_pp_mainOK 68 416 5 1 (n77_pp_tab.getD 5 [])
    n77_pp_A5 n77_pp_B5 n77_pp_U5 n77_pp_VC5.1 n77_pp_VC5.2 = true := by
  decide +kernel

/-- No prime `ℓ ∤ 5` divides `R_5` in `ℤ[ρ]`. -/
theorem n77_pp_t304_5 {ℓ : ℕ} (hℓ : ℓ.Prime) (hlr : ¬ ℓ ∣ 5) {ρ : ℂ}
    (hρ : IsPrimitiveRoot ρ 5) : ¬ n77_pp_DvdR 5 ℓ ρ :=
  n77_pp_cert_not_dvd (by norm_num) hℓ hlr (Nat.Prime.not_dvd_one hℓ)
    (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA5 n77_pp_recB5 n77_pp_main5 hρ

/-! ### `r = 7` -/

/-- `c_n(x) mod Φ_7`, `n ≤ 3`, packed at `2^16`. -/
noncomputable def n77_pp_Ac7 : List (List ℕ) :=
  [[1],
  [281470681743360],
  [79226953569997978882069692414],
  [79226953569998260361341501441]]

/-- `c_n(x^6) mod Φ_7`, packed at `2^16`. -/
noncomputable def n77_pp_Bc7 : List (List ℕ) :=
  [[1],
  [79226953606891467038078795776],
  [79226953606891467038078861311],
  [79225744662624545376651116544]]

/-- Data block for `r = 7`. -/
noncomputable def n77_pp_d7_0 : List ℕ :=
  [20574609745898235437779982166257314482583985443071413512241077416119933246960999367089707810974,
   2841736525156338]

/-- Data block for `r = 7`. -/
noncomputable def n77_pp_d7_1 : List ℕ :=
  [93356984561334668795340599539856963714021327045759783886300396786633688148729043523449581993970,
   1479581827147514]

/-- Data block for `r = 7`. -/
noncomputable def n77_pp_d7_2 : List ℕ :=
  [20705029154387786992635785071011414280451349573377956194287399613750790850313250518413149732791,
   110906787764832594381586529261092618]

/-- The rows of `U` for `r = 7`. -/
noncomputable def n77_pp_Uc7 : List (List ℕ) :=
  [n77_pp_d7_0, n77_pp_d7_1, n77_pp_d7_2]

/-- The rows for `r = 7`. -/
noncomputable def n77_pp_A7 : List (List ℤ) := n77_pp_rows 16 6 n77_pp_Ac7

/-- The rows for `r = 7`. -/
noncomputable def n77_pp_B7 : List (List ℤ) := n77_pp_rows 16 6 n77_pp_Bc7

/-- The rows for `r = 7`. -/
noncomputable def n77_pp_U7 : List (List ℤ) :=
  n77_pp_rows 72 6 n77_pp_Uc7

/-- `V`, `c` for `r = 7`. -/
noncomputable def n77_pp_VC7 : List (List ℤ) × List ℤ :=
  n77_pp_VC 72 871 6 (n77_pp_tab.getD 7 []) n77_pp_U7
    n77_pp_A7 n77_pp_B7.reverse

lemma n77_pp_recA7 : n77_pp_recOK 64 ((n77_pp_tab.getD 7 []).length - 1 + 7)
    (n77_pp_tab.getD 7 []) 7 1 n77_pp_A7 = true := by
  decide +kernel

lemma n77_pp_recB7 : n77_pp_recOK 64 ((n77_pp_tab.getD 7 []).length - 1 + 7)
    (n77_pp_tab.getD 7 []) 7 (7 - 1) n77_pp_B7 = true := by
  decide +kernel

lemma n77_pp_main7 : n77_pp_mainOK 72 733 7 2 (n77_pp_tab.getD 7 [])
    n77_pp_A7 n77_pp_B7 n77_pp_U7 n77_pp_VC7.1 n77_pp_VC7.2 = true := by
  decide +kernel

/-- No prime `ℓ ∤ 7` other than 2 divides `R_7` in `ℤ[ρ]`. -/
theorem n77_pp_t304_7 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hlr : ¬ ℓ ∣ 7) {ρ : ℂ}
    (hρ : IsPrimitiveRoot ρ 7) : ¬ n77_pp_DvdR 7 ℓ ρ :=
  n77_pp_cert_not_dvd (by norm_num) hℓ hlr
    (fun h ↦ hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 h))
    (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA7 n77_pp_recB7 n77_pp_main7 hρ

/-! ### `r = 9` -/

/-- `c_n(x) mod Φ_9`, `n ≤ 4`, packed at `2^16`. -/
noncomputable def n77_pp_Ac9 : List (List ℕ) :=
  [[1],
  [281470681743360],
  [18446462598732972030],
  [79226953625337929628221767678],
  [196608]]

/-- `c_n(x^8) mod Φ_9`, packed at `2^16`. -/
noncomputable def n77_pp_Bc9 : List (List ℕ) :=
  [[1],
  [18446462598732906495],
  [79226953588445004430756020223],
  [1208944266640173566132223],
  [79224535736805493693134929920]]

/-- Data block for `r = 9`. -/
noncomputable def n77_pp_d9_0 : List ℕ :=
  [12815998817362363456411986913058293743019036636509020365181116527905328205953354391746317912307,
   691899228808687054967617]

/-- Data block for `r = 9`. -/
noncomputable def n77_pp_d9_1 : List ℕ :=
  [9540872673851210694706834784407353347168377227262649097841321638318961057100951721515262406171,
   119085256588592232943941554348849543679264159]

/-- Data block for `r = 9`. -/
noncomputable def n77_pp_d9_2 : List ℕ :=
  [26235152154590767932048471422123808865861195722037933093930313744014609542383669104530627237206,
   3102513967904101293174838]

/-- Data block for `r = 9`. -/
noncomputable def n77_pp_d9_3 : List ℕ :=
  [92446433315485564009175468312853441348866575114344060750270195585451263009987756155232275397463,
   119085256588592232946948715461758370332745256]

/-- The rows of `U` for `r = 9`. -/
noncomputable def n77_pp_Uc9 : List (List ℕ) :=
  [n77_pp_d9_0, n77_pp_d9_1, n77_pp_d9_2, n77_pp_d9_3]

/-- The rows for `r = 9`. -/
noncomputable def n77_pp_A9 : List (List ℤ) := n77_pp_rows 16 6 n77_pp_Ac9

/-- The rows for `r = 9`. -/
noncomputable def n77_pp_B9 : List (List ℤ) := n77_pp_rows 16 6 n77_pp_Bc9

/-- The rows for `r = 9`. -/
noncomputable def n77_pp_U9 : List (List ℤ) :=
  n77_pp_rows 77 6 n77_pp_Uc9

/-- `V`, `c` for `r = 9`. -/
noncomputable def n77_pp_VC9 : List (List ℤ) × List ℤ :=
  n77_pp_VC 77 931 6 (n77_pp_tab.getD 9 []) n77_pp_U9
    n77_pp_A9 n77_pp_B9.reverse

lemma n77_pp_recA9 : n77_pp_recOK 64 ((n77_pp_tab.getD 9 []).length - 1 + 9)
    (n77_pp_tab.getD 9 []) 9 1 n77_pp_A9 = true := by
  decide +kernel

lemma n77_pp_recB9 : n77_pp_recOK 64 ((n77_pp_tab.getD 9 []).length - 1 + 9)
    (n77_pp_tab.getD 9 []) 9 (9 - 1) n77_pp_B9 = true := by
  decide +kernel

lemma n77_pp_main9 : n77_pp_mainOK 77 788 9 1 (n77_pp_tab.getD 9 [])
    n77_pp_A9 n77_pp_B9 n77_pp_U9 n77_pp_VC9.1 n77_pp_VC9.2 = true := by
  decide +kernel

/-- No prime `ℓ ∤ 9` divides `R_9` in `ℤ[ρ]`. -/
theorem n77_pp_t304_9 {ℓ : ℕ} (hℓ : ℓ.Prime) (hlr : ¬ ℓ ∣ 9) {ρ : ℂ}
    (hρ : IsPrimitiveRoot ρ 9) : ¬ n77_pp_DvdR 9 ℓ ρ :=
  n77_pp_cert_not_dvd (by norm_num) hℓ hlr (Nat.Prime.not_dvd_one hℓ)
    (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA9 n77_pp_recB9 n77_pp_main9 hρ

/-! ### `r = 11` -/

/-- `c_n(x) mod Φ_11`, `n ≤ 5`, packed at `2^16`. -/
noncomputable def n77_pp_Ac11 : List (List ℕ) :=
  [[1],
  [281470681743360],
  [1461457035500213105442745019216839414326337929215],
  [1461457035500213105442743810309466543775167676415],
  [340277174782535044756901881567061671935],
  [1461457035159930738521805346827645473736076820480]]

/-- `c_n(x^10) mod Φ_11`, packed at `2^16`. -/
noncomputable def n77_pp_Bc11 : List (List ℕ) :=
  [[1],
  [1461479336925986754501481760461384978726194774016],
  [1208907372870551170252800],
  [44601830689812760941022406816475880764866561],
  [22301085491282137800695614363723627705204736],
  [1461457035840500664502086901386686466143541002240]]

/-- Data block for `r = 11`. -/
noncomputable def n77_pp_d11_0 : List ℕ :=
  [86927321984123469211625091860406211517076770426764617807290230852970710558921283779909336017476,
   80068537964004189436454703947864139103564508773451231510445772790820802320150531300137506900190,
   750751682880470022959336503195737928520335351910247889653666850056]

/-- Data block for `r = 11`. -/
noncomputable def n77_pp_d11_1 : List ℕ :=
  [41878907209110412305322261504294413628847921670526217565957128926740015598385128343778955641264,
   34720201197283519509210351640799072945403571333781030953701371687342919173346845413673226811394,
   750751682880470022975380846168810374939738965498482306712451783878]

/-- Data block for `r = 11`. -/
noncomputable def n77_pp_d11_2 : List ℕ :=
  [21117509400995330731150243861056924108119137335484826740247237100746395830779476499148143307748,
   32210755356982028047554774693401007256802384999087049410952714149605566358636531947833506329143,
   750751682880470022965735633455630683091509036920601050824369879318]

/-- Data block for `r = 11`. -/
noncomputable def n77_pp_d11_3 : List ℕ :=
  [3266447169419556939551860454313998228540978847770529167207497726099828196125386028065101390253,
   69244596310597608279881685651521351628600009430638472760024338252411180830011381626669256813461,
   3991737486542814019746609385352367044509828723]

/-- Data block for `r = 11`. -/
noncomputable def n77_pp_d11_4 : List ℕ :=
  [19383372901170564766559240773493618844671453591120798055136874257445190864513495375769151526034,
   89221231331686243535771451772827321128274088702977270703027523899062168968527018336952342594380,
   3368634350197924488624566290125545751054208304]

/-- The rows of `U` for `r = 11`. -/
noncomputable def n77_pp_Uc11 : List (List ℕ) :=
  [n77_pp_d11_0, n77_pp_d11_1, n77_pp_d11_2, n77_pp_d11_3, n77_pp_d11_4]

/-- The rows for `r = 11`. -/
noncomputable def n77_pp_A11 : List (List ℤ) := n77_pp_rows 16 10 n77_pp_Ac11

/-- The rows for `r = 11`. -/
noncomputable def n77_pp_B11 : List (List ℤ) := n77_pp_rows 16 10 n77_pp_Bc11

/-- The rows for `r = 11`. -/
noncomputable def n77_pp_U11 : List (List ℤ) :=
  n77_pp_rows 85 10 n77_pp_Uc11

/-- `V`, `c` for `r = 11`. -/
noncomputable def n77_pp_VC11 : List (List ℤ) × List ℤ :=
  n77_pp_VC 85 1707 10 (n77_pp_tab.getD 11 []) n77_pp_U11
    n77_pp_A11 n77_pp_B11.reverse

lemma n77_pp_recA11 : n77_pp_recOK 64 ((n77_pp_tab.getD 11 []).length - 1 + 11)
    (n77_pp_tab.getD 11 []) 11 1 n77_pp_A11 = true := by
  decide +kernel

lemma n77_pp_recB11 : n77_pp_recOK 64 ((n77_pp_tab.getD 11 []).length - 1 + 11)
    (n77_pp_tab.getD 11 []) 11 (11 - 1) n77_pp_B11 = true := by
  decide +kernel

lemma n77_pp_main11 : n77_pp_mainOK 85 1558 11 1 (n77_pp_tab.getD 11 [])
    n77_pp_A11 n77_pp_B11 n77_pp_U11 n77_pp_VC11.1 n77_pp_VC11.2 = true := by
  decide +kernel

/-- No prime `ℓ ∤ 11` divides `R_11` in `ℤ[ρ]`. -/
theorem n77_pp_t304_11 {ℓ : ℕ} (hℓ : ℓ.Prime) (hlr : ¬ ℓ ∣ 11) {ρ : ℂ}
    (hρ : IsPrimitiveRoot ρ 11) : ¬ n77_pp_DvdR 11 ℓ ρ :=
  n77_pp_cert_not_dvd (by norm_num) hℓ hlr (Nat.Prime.not_dvd_one hℓ)
    (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA11 n77_pp_recB11 n77_pp_main11 hρ

/-! ### `r = 13` -/

/-- `c_n(x) mod Φ_13`, `n ≤ 6`, packed at `2^16`. -/
noncomputable def n77_pp_Ac13 : List (List ℕ) :=
  [[1],
  [281470681743360],
  [1461479336585699195362912924684646178391641292800],
  [95782432828056810313579437128352236438879825664475138],
  [191563404109873438202904037393481257286055889926619138],
  [95782432828056810313579595585886190787169637631983618],
  [2923003275002088203486764453924469884889264685058]]

/-- `c_n(x^12) mod Φ_13`, packed at `2^16`. -/
noncomputable def n77_pp_Bc13 : List (List ℕ) :=
  [[1],
  [6277005955876878283113044944722154354494662292924830580736],
  [5192217630372294917730304052428800],
  [95779509824781127660642108488180274146469504572391425],
  [287342913956955651349635986818986577995490378190422018],
  [191563404176776354378806560046084084933876566607331331],
  [6277101735386636161664827627961048883747819154905214353408]]

/-- Data block for `r = 13`. -/
noncomputable def n77_pp_d13_0 : List ℕ :=
  [37031179788314777193191848665568227138294871533987902351714323769875702544651562068658872051254,
   3326659707587985941953853552089604410655598662028593341686273227002722048584058859290843056555,
   95532539893242549237156510003425562856577970935210193456107855615411182793322826788468144054666,
   28838469767942906750690652867797]

/-- Data block for `r = 13`. -/
noncomputable def n77_pp_d13_1 : List ℕ :=
  [88298604193161780306075004236348691974702190118274825480157198888589979404909563754628126096603,
   36705190745596184689819994609095150871313320235074390173463810524108760042673780243775725996741,
   65333876732617025173094824983907770112192475092702713529874870581853217011588630462542243269215,
   37446948055872964264340896937251]

/-- Data block for `r = 13`. -/
noncomputable def n77_pp_d13_2 : List ℕ :=
  [33031994526251493321237755829443320425000145097223000303435529429287061342179885140103197959803,
   87728020891952470313420122247566166104065205899325199132072892443332231064604021622038156421602,
   81661135360503095407175651885150183908725910364678181281129570130051784376801830609339229844606,
   41157187861368068525754787989789]

/-- Data block for `r = 13`. -/
noncomputable def n77_pp_d13_3 : List ℕ :=
  [58468424795908943403556289749587846252075018071499147813863285059324785784004588668529233228362,
   30195166854550171256834461788131224541198031295725111158914253314503733307237622494050543058283,
   14903385620157385207752672402930667139427315019817537332024149941276104767318498250383559293383,
   19918872099704081158384919638229]

/-- Data block for `r = 13`. -/
noncomputable def n77_pp_d13_4 : List ℕ :=
  [10576271219008795379029046095525984410576131101390272413248372156149181792956773401105708912862,
   30162157766868781570889741341070828384244598038782812581383766778874431360200733650298377139524,
   48097697656324592667563044295009996017079841717242797808532643559296232808851299633165052273442,
   890174523997805510164246241519265751172161214394384]

/-- Data block for `r = 13`. -/
noncomputable def n77_pp_d13_5 : List ℕ :=
  [90291766917588243780907614689458166184077478712135463100487760697860738914122855624966363170444,
   38635438845645600113581564870825263172930332132924604735885034576604291522385540984914223477413,
   57732513915354018723976136036295605495596477407197232937506423230670324086302712131080121011186,
   4980530312569007827039137396400]

/-- The rows of `U` for `r = 13`. -/
noncomputable def n77_pp_Uc13 : List (List ℕ) :=
  [n77_pp_d13_0, n77_pp_d13_1, n77_pp_d13_2, n77_pp_d13_3, n77_pp_d13_4, n77_pp_d13_5]

/-- The rows for `r = 13`. -/
noncomputable def n77_pp_A13 : List (List ℤ) := n77_pp_rows 16 12 n77_pp_Ac13

/-- The rows for `r = 13`. -/
noncomputable def n77_pp_B13 : List (List ℤ) := n77_pp_rows 16 12 n77_pp_Bc13

/-- The rows for `r = 13`. -/
noncomputable def n77_pp_U13 : List (List ℤ) :=
  n77_pp_rows 93 12 n77_pp_Uc13

/-- `V`, `c` for `r = 13`. -/
noncomputable def n77_pp_VC13 : List (List ℤ) × List ℤ :=
  n77_pp_VC 93 2239 12 (n77_pp_tab.getD 13 []) n77_pp_U13
    n77_pp_A13 n77_pp_B13.reverse

lemma n77_pp_recA13 : n77_pp_recOK 64 ((n77_pp_tab.getD 13 []).length - 1 + 13)
    (n77_pp_tab.getD 13 []) 13 1 n77_pp_A13 = true := by
  decide +kernel

lemma n77_pp_recB13 : n77_pp_recOK 64 ((n77_pp_tab.getD 13 []).length - 1 + 13)
    (n77_pp_tab.getD 13 []) 13 (13 - 1) n77_pp_B13 = true := by
  decide +kernel

lemma n77_pp_main13 : n77_pp_mainOK 93 2082 13 1 (n77_pp_tab.getD 13 [])
    n77_pp_A13 n77_pp_B13 n77_pp_U13 n77_pp_VC13.1 n77_pp_VC13.2 = true := by
  decide +kernel

/-- No prime `ℓ ∤ 13` divides `R_13` in `ℤ[ρ]`. -/
theorem n77_pp_t304_13 {ℓ : ℕ} (hℓ : ℓ.Prime) (hlr : ¬ ℓ ∣ 13) {ρ : ℂ}
    (hρ : IsPrimitiveRoot ρ 13) : ¬ n77_pp_DvdR 13 ℓ ρ :=
  n77_pp_cert_not_dvd (by norm_num) hℓ hlr (Nat.Prime.not_dvd_one hℓ)
    (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA13 n77_pp_recB13 n77_pp_main13 hρ

/-! ### `r = 15` -/

/-- `c_n(x) mod Φ_15`, `n ≤ 7`, packed at `2^16`. -/
noncomputable def n77_pp_Ac15 : List (List ℕ) :=
  [[1],
  [281470681743360],
  [340271982485676509910826888467704709120],
  [79228162495817312053447491586],
  [340282366683258811586966002087642202115],
  [340282366683260020494339435601650647044],
  [15576652892325902804555606517350398],
  [340277174940991369748537631556684021763]]

/-- `c_n(x^14) mod Φ_15`, packed at `2^16`. -/
noncomputable def n77_pp_Bc15 : List (List ℕ) :=
  [[1],
  [340282366920937254556001736872008155135],
  [340282366762484556268038417433615073280],
  [10384435263162478366770656169623553],
  [18446181140935868417],
  [340266790030364067906307786159909830658],
  [15576652892325902804555606517350398],
  [340282366762484556249591110409952165890]]

/-- Data block for `r = 15`. -/
noncomputable def n77_pp_d15_0 : List ℕ :=
  [22287824019041194598690310030704763750782143620266499074482469924257870731081485584528985901346,
   71458116604293106443009997577494500422519901858536852107157238725864589852735509596391860786446,
   45268252838808858553034842026649825811]

/-- Data block for `r = 15`. -/
noncomputable def n77_pp_d15_1 : List ℕ :=
  [79110408329512537675898585768879554170268454407246460714655217552233708557444794806898953225290,
   11705792334354919902711404717720429816303994940372687896747902833672615779532482674368995704406,
   11187071843154281720325331383633915442275508131354103036590]

/-- Data block for `r = 15`. -/
noncomputable def n77_pp_d15_2 : List ℕ :=
  [90042396765125162148390421027688200689997275933823123396490016488204883076425847990684950406847,
   99126163462187651039249901425042172935507226109220262405392565043015365774054825356723388124051,
   11187071843154281720422132613127132270415778834728836069321]

/-- Data block for `r = 15`. -/
noncomputable def n77_pp_d15_3 : List ℕ :=
  [57574853282003483288094295433003139653954362526765775853141948539678768904434253601236107569395,
   57364695286489986330976111526273262002106663683066546378767073287020957885300216897583634782886,
   11187071843154281720474645841468522364611035814456757587546]

/-- Data block for `r = 15`. -/
noncomputable def n77_pp_d15_4 : List ℕ :=
  [35987530525564408363889459577971471386562988004098905724435030214433473218200866384360842134938,
   65747247832275982008104303140664337214308081781230069616354536559901341948137740099752645776813,
   107197313477689015150065327093882079410]

/-- Data block for `r = 15`. -/
noncomputable def n77_pp_d15_5 : List ℕ :=
  [95319059296548799927452038344579798468726813295119311380228588439509328597901279977168441424468,
   20850173529943042970152991715588215734340391170030750982968466660280366236681033943755105787790,
   11187071843154281720448816158513582686898757893168454000027]

/-- Data block for `r = 15`. -/
noncomputable def n77_pp_d15_6 : List ℕ :=
  [58390822540866164161258579849005894925072069602345508255147235725430873796584461825662326829521,
   14825754450316664311458527354367572216835701617670785950245777293533186578546180963421571440830,
   748815109967063976915618940012817185]

/-- The rows of `U` for `r = 15`. -/
noncomputable def n77_pp_Uc15 : List (List ℕ) :=
  [n77_pp_d15_0, n77_pp_d15_1, n77_pp_d15_2, n77_pp_d15_3, n77_pp_d15_4, n77_pp_d15_5, n77_pp_d15_6]

/-- The rows for `r = 15`. -/
noncomputable def n77_pp_A15 : List (List ℤ) := n77_pp_rows 16 8 n77_pp_Ac15

/-- The rows for `r = 15`. -/
noncomputable def n77_pp_B15 : List (List ℤ) := n77_pp_rows 16 8 n77_pp_Bc15

/-- The rows for `r = 15`. -/
noncomputable def n77_pp_U15 : List (List ℤ) :=
  n77_pp_rows 103 8 n77_pp_Uc15

/-- `V`, `c` for `r = 15`. -/
noncomputable def n77_pp_VC15 : List (List ℤ) × List ℤ :=
  n77_pp_VC 103 1655 8 (n77_pp_tab.getD 15 []) n77_pp_U15
    n77_pp_A15 n77_pp_B15.reverse

lemma n77_pp_recA15 : n77_pp_recOK 64 ((n77_pp_tab.getD 15 []).length - 1 + 15)
    (n77_pp_tab.getD 15 []) 15 1 n77_pp_A15 = true := by
  decide +kernel

lemma n77_pp_recB15 : n77_pp_recOK 64 ((n77_pp_tab.getD 15 []).length - 1 + 15)
    (n77_pp_tab.getD 15 []) 15 (15 - 1) n77_pp_B15 = true := by
  decide +kernel

lemma n77_pp_main15 : n77_pp_mainOK 103 1487 15 1 (n77_pp_tab.getD 15 [])
    n77_pp_A15 n77_pp_B15 n77_pp_U15 n77_pp_VC15.1 n77_pp_VC15.2 = true := by
  decide +kernel

/-- No prime `ℓ ∤ 15` divides `R_15` in `ℤ[ρ]`. -/
theorem n77_pp_t304_15 {ℓ : ℕ} (hℓ : ℓ.Prime) (hlr : ¬ ℓ ∣ 15) {ρ : ℂ}
    (hρ : IsPrimitiveRoot ρ 15) : ¬ n77_pp_DvdR 15 ℓ ρ :=
  n77_pp_cert_not_dvd (by norm_num) hℓ hlr (Nat.Prime.not_dvd_one hℓ)
    (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA15 n77_pp_recB15 n77_pp_main15 hρ
end MockTheta.N77
