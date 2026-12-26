module

public import MockTheta.N77S9P390D

/-!
# v281 Lemma P390: the band 4451/10⁴ ≤ ε ≤ 5236/10⁴

Generated certificate (tables of `g₁`, `g₂`, `D`, `∫D` and a quadtree with 58 leaves),
checked by `decide +kernel`; see `MockTheta.N77S9P390D`.
-/

@[expose] public section

open QSeries.Ball QSeries.Ball.CBall

namespace MockTheta.N77

/-- The ball of `e^{iε}` on the band. -/
def n77_s9_b6_E : CBall := ⟨16324958943855773541, 8589416883721609751, 1120031301146356275⟩

lemma n77_s9_b6_hE : expB8 ⟨0, 8934680492101221325, 724034704893099904⟩ = some n77_s9_b6_E := by
  decide +kernel

lemma n77_s9_b6_hE1 : expB8 (mulI (ofRat 4451 10000)) =
    some ⟨16649433804878077405, 7942211335511135138, 2230⟩ := by
  decide +kernel

lemma n77_s9_b6_hE2 : expB8 (mulI (ofRat 5236 10000)) =
    some ⟨15975337691818128251, 9223391597092335369, 2339⟩ := by
  decide +kernel

def n77_s9_b6_zB : CBall := ⟨n77_s9_b6_E.im, -n77_s9_b6_E.re, n77_s9_b6_E.rad⟩

def n77_s9_b6_T1_0 : List n77_s9_Ent := [
  (16384, 1, 67, 0, 21358604788729488708), (24576, 1, 45, 0, 24066447513837963998),
  (32768, 2, 35, 0, 24536869505882845159), (40960, 2, 28, 0, 24363814446391455768),
  (49152, 2, 24, 0, 23617123300972490951), (57344, 3, 21, 0, 22164394766574330486),
  (65536, 3, 19, 0, 20905561126121107660), (81920, 3, 16, 0, 18772206705718952900)]

lemma n77_s9_b6_T1_0_ok : n77_s9_okM1 n77_s9_b6_zB n77_s9_b6_T1_0 = true := by
  decide +kernel

def n77_s9_b6_T1_1 : List n77_s9_Ent := [
  (98304, 4, 14, 0, 17198059149957729203), (114688, 5, 12, 0, 16607847256082893088),
  (131072, 5, 11, 0, 16744955400258954294), (163840, 6, 10, 0, 17194211242492953491),
  (196608, 7, 10, 0, 17235633261129310123), (229376, 9, 10, 0, 16890070284900818693)]

lemma n77_s9_b6_T1_1_ok : n77_s9_okM1 n77_s9_b6_zB n77_s9_b6_T1_1 = true := by
  decide +kernel

def n77_s9_b6_T1 : List n77_s9_Ent :=
  n77_s9_b6_T1_0 ++ n77_s9_b6_T1_1

lemma n77_s9_b6_T1_ok :
    n77_s9_okM1 n77_s9_b6_zB n77_s9_b6_T1 = true := by
  simp only [n77_s9_b6_T1,
    n77_s9_okM1_app, n77_s9_b6_T1_0_ok, n77_s9_b6_T1_1_ok, Bool.and_self]

def n77_s9_b6_T2_0 : List n77_s9_Ent := [
  (35642, 2, 32, 0, -11732848305166874516), (43834, 2, 27, 0, -11328394506904896650),
  (52026, 2, 23, 0, -9974985736706349969), (60218, 3, 20, 0, -8434151439526990534),
  (68410, 3, 18, 0, -6486663709086095254), (84794, 4, 15, 0, -3773874420228187121),
  (101178, 4, 13, 0, -2699628476283223151), (133946, 5, 11, 0, -4095334594455619615)]

lemma n77_s9_b6_T2_0_ok : n77_s9_okM2 n77_s9_b6_zB n77_s9_b6_T2_0 = true := by
  decide +kernel

def n77_s9_b6_T2_1 : List n77_s9_Ent := [
  (166714, 6, 10, 0, -5429243707718470217), (232250, 9, 10, 0, -5415782165204904072)]

lemma n77_s9_b6_T2_1_ok : n77_s9_okM2 n77_s9_b6_zB n77_s9_b6_T2_1 = true := by
  decide +kernel

def n77_s9_b6_T2 : List n77_s9_Ent :=
  n77_s9_b6_T2_0 ++ n77_s9_b6_T2_1

lemma n77_s9_b6_T2_ok :
    n77_s9_okM2 n77_s9_b6_zB n77_s9_b6_T2 = true := by
  simp only [n77_s9_b6_T2,
    n77_s9_okM2_app, n77_s9_b6_T2_0_ok, n77_s9_b6_T2_1_ok, Bool.and_self]

def n77_s9_b6_TD_0 : List n77_s9_Ent := [
  (16384, 0, 0, 19661272004362365159, 22838156538566818323),
  (24576, 0, 0, 12181760924272081180, 16947087725578760925),
  (32768, 0, 0, 6874963359159709500, 13228732427568615827),
  (35642, 0, 0, 5324103372573785086, 12235145765647217682),
  (40960, 0, 0, 2758691376367807459, 10700902711878940367),
  (43834, 0, 0, 1507747724911850408, 10007232385087509585),
  (49152, 0, 0, -604547720930574479, 8926105881682785011),
  (52026, 0, 0, -1652803434486270838, 8435123492791614921),
  (57344, 0, 0, -3448125860492350132, 7670970009223235940),
  (60218, 0, 0, -4350228712396352883, 7326140481983759458),
  (65536, 0, 0, -5911345286042946160, 6796192850774866493),
  (68410, 0, 0, -6703068525215713295, 6561742936266625627),
  (81920, 0, 0, -10027617268834848201, 5856805402187417615),
  (84794, 0, 0, -10663690967292716739, 5778005028394075346),
  (98304, 0, 0, -13390856366133230139, 5670450839093488841),
  (101178, 0, 0, -13922429251011130719, 5696151278880114530),
  (114688, 0, 0, -16234434505695005792, 6003757233736166351),
  (131072, 0, 0, -18697653931245601820, 6717422342390023486),
  (133946, 0, 0, -19097762760935942361, 6874586837364209214),
  (163840, 0, 0, -22813925914037503860, 8954919428007027772),
  (166714, 0, 0, -23134704234241531846, 9191414432467526055),
  (196608, 0, 0, -26177165011335885799, 11945449399117552160),
  (229376, 0, 0, -29020743150897661451, 15455640327964682834),
  (232250, 0, 0, -29250438304395584962, 15783218499131285592)]

lemma n77_s9_b6_TD_0_ok : n77_s9_okD 7942211335511132908 n77_s9_b6_TD_0 = true := by
  decide +kernel

def n77_s9_b6_TD : List n77_s9_Ent :=
  n77_s9_b6_TD_0

lemma n77_s9_b6_TD_ok :
    n77_s9_okD 7942211335511132908 n77_s9_b6_TD = true := by
  unfold n77_s9_b6_TD
  exact n77_s9_b6_TD_0_ok

def n77_s9_b6_TI_0 : List n77_s9_Ent := [
  (16384, 1, 67, 0, 31732864615759369550), (32768, 1, 35, 0, 45403674458197116248),
  (65536, 2, 19, 0, 58903543839875667730)]

lemma n77_s9_b6_TI_0_ok : n77_s9_okI 7942211335511132908 n77_s9_b6_TI_0 = true := by
  decide +kernel

def n77_s9_b6_TI : List n77_s9_Ent :=
  n77_s9_b6_TI_0

lemma n77_s9_b6_TI_ok :
    n77_s9_okI 7942211335511132908 n77_s9_b6_TI = true := by
  unfold n77_s9_b6_TI
  exact n77_s9_b6_TI_0_ok

/-- The quadtree of the band. -/
def n77_s9_b6_tree : n77_s9_QT :=
  (.node (.node (.node (.node .leaf .leaf (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf
  .leaf .leaf)) (.node .leaf .leaf .leaf .leaf) (.node (.node .leaf .leaf .leaf .leaf) .leaf
  (.node .leaf .leaf .leaf .leaf) .leaf) (.node .leaf .leaf .leaf .leaf)) (.node .leaf .leaf
  .leaf .leaf) (.node (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf)
  .leaf) .leaf) (.node .leaf .leaf .leaf .leaf) (.node (.node .leaf .leaf .leaf .leaf) .leaf
  (.node .leaf .leaf .leaf .leaf) .leaf) .leaf)

lemma n77_s9_b6_tree_ok :
    n77_s9_chkL 7942211335511132908 9223391597092337708 n77_s9_b6_T1 n77_s9_b6_T2 n77_s9_b6_TD
    n77_s9_b6_TI (427 / 500 : ℚ) 35642 0 262144 n77_s9_b6_tree = true := by
  decide +kernel

/-- **v281 Lemma P390 on the band** `4451/10⁴ ≤ ε ≤ 5236/10⁴`. -/
theorem n77_s9_b6_P390 {ε : ℝ} (he1 : (4451 : ℝ) / 10000 ≤ ε)
    (he2 : ε ≤ (5236 : ℝ) / 10000) {a b : ℝ} (ha : Real.pi / (2 * Real.cos ε) ≤ a) (hb : 0 ≤ b) :
    n77_s9_Lam a b ε ≤ 1.01 * Real.cos ε - 0.02 :=
  n77_s9_band_eps (p1 := 4451) (p2 := 5236) (E := n77_s9_b6_E) (sN := 7942211335511132908)
    (hN := 9223391597092337708) (M := (427 / 500 : ℚ)) (A := 35642) (H := 262144)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    n77_s9_b6_hE n77_s9_b6_hE1 n77_s9_b6_hE2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) n77_s9_b6_T1_ok n77_s9_b6_T2_ok n77_s9_b6_TD_ok
    n77_s9_b6_TI_ok n77_s9_b6_tree_ok (by decide +kernel)
    (by decide +kernel) (by exact_mod_cast he1) (by exact_mod_cast he2) ha hb

end MockTheta.N77
