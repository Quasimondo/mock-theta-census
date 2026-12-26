module

public import MockTheta.N77S9P390D

/-!
# v281 Lemma P390: the band 5236/10⁴ ≤ ε ≤ 6109/10⁴

Generated certificate (tables of `g₁`, `g₂`, `D`, `∫D` and a quadtree with 52 leaves),
checked by `decide +kernel`; see `MockTheta.N77S9P390D`.
-/

@[expose] public section

open QSeries.Ball QSeries.Ball.CBall

namespace MockTheta.N77

/-- The ball of `e^{iε}` on the band. -/
def n77_s9_b7_E : CBall := ⟨15557647815007753585, 9911708298024257997, 1324755046079892636⟩

lemma n77_s9_b7_hE : expB8 ⟨0, 10463915575811743154, 805200378817421932⟩ = some n77_s9_b7_E := by
  decide +kernel

lemma n77_s9_b7_hE1 : expB8 (mulI (ofRat 5236 10000)) =
    some ⟨15975337691818128251, 9223391597092335369, 2339⟩ := by
  decide +kernel

lemma n77_s9_b7_hE2 : expB8 (mulI (ofRat 6109 10000)) =
    some ⟨15110320307987010419, 10581142996433504448, 2459⟩ := by
  decide +kernel

def n77_s9_b7_zB : CBall := ⟨n77_s9_b7_E.im, -n77_s9_b7_E.re, n77_s9_b7_E.rad⟩

def n77_s9_b7_T1_0 : List n77_s9_Ent := [
  (16384, 1, 58, 0, 21966170722670430768), (24576, 2, 39, 0, 24624137789671118326),
  (32768, 2, 30, 0, 25755214658333852907), (40960, 2, 25, 0, 25925056837745835107),
  (49152, 3, 21, 0, 25221599793198134632), (57344, 3, 19, 0, 24427816272108198983),
  (65536, 3, 17, 0, 23506193967132540589), (81920, 4, 14, 0, 21516544964852367618)]

lemma n77_s9_b7_T1_0_ok : n77_s9_okM1 n77_s9_b7_zB n77_s9_b7_T1_0 = true := by
  decide +kernel

def n77_s9_b7_T1_1 : List n77_s9_Ent := [
  (98304, 5, 12, 0, 20193789635604377795), (114688, 5, 11, 0, 19643059893417035405),
  (131072, 6, 10, 0, 19404732700318942427), (163840, 7, 10, 0, 19517640407255372378),
  (196608, 9, 10, 0, 19484602881323051437), (229376, 10, 10, 0, 19346697077528540433)]

lemma n77_s9_b7_T1_1_ok : n77_s9_okM1 n77_s9_b7_zB n77_s9_b7_T1_1 = true := by
  decide +kernel

def n77_s9_b7_T1 : List n77_s9_Ent :=
  n77_s9_b7_T1_0 ++ n77_s9_b7_T1_1

lemma n77_s9_b7_T1_ok :
    n77_s9_okM1 n77_s9_b7_zB n77_s9_b7_T1 = true := by
  simp only [n77_s9_b7_T1,
    n77_s9_okM1_app, n77_s9_b7_T1_0_ok, n77_s9_b7_T1_1_ok, Bool.and_self]

def n77_s9_b7_T2_0 : List n77_s9_Ent := [
  (37146, 2, 27, 0, -11109653210730185067), (45338, 2, 23, 0, -10643340961813120165),
  (53530, 3, 20, 0, -9874758597487168517), (69914, 3, 16, 0, -7006441372693975027),
  (86298, 4, 13, 0, -5147621249486730511), (102682, 5, 12, 0, -4554332338470974228),
  (135450, 6, 10, 0, -5356191526112811240), (168218, 8, 10, 0, -6369790026402446713)]

lemma n77_s9_b7_T2_0_ok : n77_s9_okM2 n77_s9_b7_zB n77_s9_b7_T2_0 = true := by
  decide +kernel

def n77_s9_b7_T2_1 : List n77_s9_Ent := [
  (233754, 10, 10, 0, -6500622049849596795)]

lemma n77_s9_b7_T2_1_ok : n77_s9_okM2 n77_s9_b7_zB n77_s9_b7_T2_1 = true := by
  decide +kernel

def n77_s9_b7_T2 : List n77_s9_Ent :=
  n77_s9_b7_T2_0 ++ n77_s9_b7_T2_1

lemma n77_s9_b7_T2_ok :
    n77_s9_okM2 n77_s9_b7_zB n77_s9_b7_T2 = true := by
  simp only [n77_s9_b7_T2,
    n77_s9_okM2_app, n77_s9_b7_T2_0_ok, n77_s9_b7_T2_1_ok, Bool.and_self]

def n77_s9_b7_TD_0 : List n77_s9_Ent := [
  (16384, 0, 0, 16902541507660925087, 20591898146497858299),
  (24576, 0, 0, 9423030427570641108, 14957065385826040926),
  (32768, 0, 0, 4116232862458269427, 11494946140132135851),
  (37146, 0, 0, 1802943560323355763, 10167496887120030635),
  (40960, 0, 0, -39120333632613, 9223352476758700417),
  (45338, 0, 0, -1873297720845041228, 8335933925370100250),
  (49152, 0, 0, -3363278217632014552, 7704791698878785084),
  (53530, 0, 0, -4937241248613189238, 7116668717020418846),
  (57344, 0, 0, -6206856357193790204, 6705891878735476038),
  (65536, 0, 0, -8670075782744386233, 6087350772603346615),
  (69914, 0, 0, -9862958567381793694, 5880308037088747602),
  (81920, 0, 0, -12786347765536288273, 5660435428648377787),
  (86298, 0, 0, -13746745427150558946, 5685877816156915562),
  (98304, 0, 0, -16149586862834670212, 5986552970186929060),
  (102682, 0, 0, -16953350530234032363, 6168629351910375357),
  (114688, 0, 0, -18993165002396445864, 6832331469462086620),
  (131072, 0, 0, -21456384427947041893, 8058468682748423803),
  (135450, 0, 0, -22062466555948130824, 8438226603870143320),
  (163840, 0, 0, -25572656410738943933, 11320909977630388187),
  (168218, 0, 0, -26059104715104429225, 11820301722387711343),
  (196608, 0, 0, -28935895508037325871, 15336384158005872673),
  (229376, 0, 0, -31779473647599101524, 19871519296117963444),
  (233754, 0, 0, -32128240737894611498, 20508592254945261918)]

lemma n77_s9_b7_TD_0_ok : n77_s9_okD 9223391597092333030 n77_s9_b7_TD_0 = true := by
  decide +kernel

def n77_s9_b7_TD : List n77_s9_Ent :=
  n77_s9_b7_TD_0

lemma n77_s9_b7_TD_ok :
    n77_s9_okD 9223391597092333030 n77_s9_b7_TD = true := by
  unfold n77_s9_b7_TD
  exact n77_s9_b7_TD_0_ok

def n77_s9_b7_TI_0 : List n77_s9_Ent := [
  (16384, 1, 58, 0, 29722402964182722639), (32768, 1, 30, 0, 41742212418016956403),
  (65536, 2, 17, 0, 52824495983107942818)]

lemma n77_s9_b7_TI_0_ok : n77_s9_okI 9223391597092333030 n77_s9_b7_TI_0 = true := by
  decide +kernel

def n77_s9_b7_TI : List n77_s9_Ent :=
  n77_s9_b7_TI_0

lemma n77_s9_b7_TI_ok :
    n77_s9_okI 9223391597092333030 n77_s9_b7_TI = true := by
  unfold n77_s9_b7_TI
  exact n77_s9_b7_TI_0_ok

/-- The quadtree of the band. -/
def n77_s9_b7_tree : n77_s9_QT :=
  (.node (.node (.node (.node .leaf .leaf (.node .leaf .leaf .leaf .leaf) .leaf) .leaf (.node
  (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf) (.node .leaf .leaf
  .leaf .leaf)) (.node .leaf .leaf .leaf .leaf) (.node (.node .leaf .leaf .leaf .leaf) .leaf
  (.node .leaf .leaf .leaf .leaf) .leaf) .leaf) (.node .leaf .leaf .leaf .leaf) (.node (.node
  .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf) .leaf)

lemma n77_s9_b7_tree_ok :
    n77_s9_chkL 9223391597092333030 10581142996433506907 n77_s9_b7_T1 n77_s9_b7_T2 n77_s9_b7_TD
    n77_s9_b7_TI (807 / 1000 : ℚ) 37146 0 262144 n77_s9_b7_tree = true := by
  decide +kernel

/-- **v281 Lemma P390 on the band** `5236/10⁴ ≤ ε ≤ 6109/10⁴`. -/
theorem n77_s9_b7_P390 {ε : ℝ} (he1 : (5236 : ℝ) / 10000 ≤ ε)
    (he2 : ε ≤ (6109 : ℝ) / 10000) {a b : ℝ} (ha : Real.pi / (2 * Real.cos ε) ≤ a) (hb : 0 ≤ b) :
    n77_s9_Lam a b ε ≤ 1.01 * Real.cos ε - 0.02 :=
  n77_s9_band_eps (p1 := 5236) (p2 := 6109) (E := n77_s9_b7_E) (sN := 9223391597092333030)
    (hN := 10581142996433506907) (M := (807 / 1000 : ℚ)) (A := 37146) (H := 262144)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    n77_s9_b7_hE n77_s9_b7_hE1 n77_s9_b7_hE2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) n77_s9_b7_T1_ok n77_s9_b7_T2_ok n77_s9_b7_TD_ok
    n77_s9_b7_TI_ok n77_s9_b7_tree_ok (by decide +kernel)
    (by decide +kernel) (by exact_mod_cast he1) (by exact_mod_cast he2) ha hb

end MockTheta.N77
