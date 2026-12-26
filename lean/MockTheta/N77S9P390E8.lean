module

public import MockTheta.N77S9P390D

/-!
# v281 Lemma P390: the band 6109/10⁴ ≤ ε ≤ 6981/10⁴

Generated certificate (tables of `g₁`, `g₂`, `D`, `∫D` and a quadtree with 40 leaves),
checked by `decide +kernel`; see `MockTheta.N77S9P390D`.
-/

@[expose] public section

open QSeries.Ball QSeries.Ball.CBall

namespace MockTheta.N77

/-- The ball of `e^{iε}` on the band. -/
def n77_s9_b8_E : CBall := ⟨14634768841329754194, 11229688681427558905, 1403838384911396535⟩

lemma n77_s9_b8_hE : expB8 ⟨0, 12073393996242901532, 804278041613736454⟩ = some n77_s9_b8_E := by
  decide +kernel

lemma n77_s9_b8_hE1 : expB8 (mulI (ofRat 6109 10000)) =
    some ⟨15110320307987010419, 10581142996433504448, 2459⟩ := by
  decide +kernel

lemma n77_s9_b8_hE2 : expB8 (mulI (ofRat 6981 10000)) =
    some ⟨14131401671293024142, 11856890558890858980, 2586⟩ := by
  decide +kernel

def n77_s9_b8_zB : CBall := ⟨n77_s9_b8_E.im, -n77_s9_b8_E.re, n77_s9_b8_E.rad⟩

def n77_s9_b8_T1_0 : List n77_s9_Ent := [
  (16384, 1, 51, 0, 22205581728132070035), (24576, 2, 35, 0, 25071721890274008280),
  (32768, 2, 27, 0, 26445512809072749772), (40960, 2, 22, 0, 26839807071951826591),
  (49152, 3, 19, 0, 26451549607306268566), (65536, 3, 15, 0, 25278626882915589572),
  (81920, 4, 13, 0, 23695094488065150386), (98304, 5, 11, 0, 22596918727965577112)]

lemma n77_s9_b8_T1_0_ok : n77_s9_okM1 n77_s9_b8_zB n77_s9_b8_T1_0 = true := by
  decide +kernel

def n77_s9_b8_T1_1 : List n77_s9_Ent := [
  (114688, 6, 10, 0, 21932967538237837131), (131072, 6, 10, 0, 21714384374033813449),
  (163840, 8, 10, 0, 21578303483252707054), (196608, 9, 10, 0, 21593387207500995027),
  (229376, 11, 10, 0, 21507445458967607041)]

lemma n77_s9_b8_T1_1_ok : n77_s9_okM1 n77_s9_b8_zB n77_s9_b8_T1_1 = true := by
  decide +kernel

def n77_s9_b8_T1 : List n77_s9_Ent :=
  n77_s9_b8_T1_0 ++ n77_s9_b8_T1_1

lemma n77_s9_b8_T1_ok :
    n77_s9_okM1 n77_s9_b8_zB n77_s9_b8_T1 = true := by
  simp only [n77_s9_b8_T1,
    n77_s9_okM1_app, n77_s9_b8_T1_0_ok, n77_s9_b8_T1_1_ok, Bool.and_self]

def n77_s9_b8_T2_0 : List n77_s9_Ent := [
  (39273, 2, 23, 0, -10952561119690633762), (47465, 3, 19, 0, -10829599142610891616),
  (55657, 3, 17, 0, -10016904656753495299), (72041, 4, 14, 0, -8214457281991683422),
  (104809, 5, 11, 0, -6374855486803046740), (170345, 8, 10, 0, -7466622703066912452)]

lemma n77_s9_b8_T2_0_ok : n77_s9_okM2 n77_s9_b8_zB n77_s9_b8_T2_0 = true := by
  decide +kernel

def n77_s9_b8_T2 : List n77_s9_Ent :=
  n77_s9_b8_T2_0

lemma n77_s9_b8_T2_ok :
    n77_s9_okM2 n77_s9_b8_zB n77_s9_b8_T2 = true := by
  unfold n77_s9_b8_T2
  exact n77_s9_b8_T2_0_ok

def n77_s9_b8_TD_0 : List n77_s9_Ent := [
  (16384, 0, 0, 14369238482399762664, 18601695680973163460),
  (24576, 0, 0, 6889727402309478685, 13238413200169579879),
  (32768, 0, 0, 1582929837197107004, 10047844234343908596),
  (39273, 0, 0, -1757495685727219146, 8387846816688135435),
  (40960, 0, 0, -2533342145594795036, 8047800850838706953),
  (47465, 0, 0, -5252329809391975452, 7009241292310079527),
  (49152, 0, 0, -5896581242893176975, 6800790352827025412),
  (55657, 0, 0, -8189332938170092476, 6188466762818662901),
  (65536, 0, 0, -11203378808005548656, 5726449986288054527),
  (72041, 0, 0, -12949101032387346133, 5661155867174810039),
  (81920, 0, 0, -15319650790797450696, 5842635202069553282),
  (98304, 0, 0, -18682889888095832634, 6711853303344572140),
  (104809, 0, 0, -19864863686030628004, 7210307610678329759),
  (114688, 0, 0, -21526468027657608287, 8100732362356197283),
  (131072, 0, 0, -23989687453208204315, 9869970135379002050),
  (163840, 0, 0, -28105959436000106356, 14218612549733901600),
  (170345, 0, 0, -28824191726576124850, 15180808364426436096),
  (196608, 0, 0, -31469198533298488294, 19320287849582321254),
  (229376, 0, 0, -34312776672860263947, 24941624107167347192)]

lemma n77_s9_b8_TD_0_ok : n77_s9_okD 10581142996433501989 n77_s9_b8_TD_0 = true := by
  decide +kernel

def n77_s9_b8_TD : List n77_s9_Ent :=
  n77_s9_b8_TD_0

lemma n77_s9_b8_TD_ok :
    n77_s9_okD 10581142996433501989 n77_s9_b8_TD = true := by
  unfold n77_s9_b8_TD
  exact n77_s9_b8_TD_0_ok

def n77_s9_b8_TI_0 : List n77_s9_Ent := [
  (16384, 1, 51, 0, 27902654115578462476), (32768, 1, 27, 0, 38475569033351481277),
  (65536, 2, 15, 0, 47549083507745156085), (131072, 3, 10, 0, 52076266116579108690)]

lemma n77_s9_b8_TI_0_ok : n77_s9_okI 10581142996433501989 n77_s9_b8_TI_0 = true := by
  decide +kernel

def n77_s9_b8_TI : List n77_s9_Ent :=
  n77_s9_b8_TI_0

lemma n77_s9_b8_TI_ok :
    n77_s9_okI 10581142996433501989 n77_s9_b8_TI = true := by
  unfold n77_s9_b8_TI
  exact n77_s9_b8_TI_0_ok

/-- The quadtree of the band. -/
def n77_s9_b8_tree : n77_s9_QT :=
  (.node (.node (.node (.node .leaf .leaf (.node .leaf .leaf .leaf .leaf) .leaf) .leaf (.node
  (.node .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf) .leaf (.node (.node .leaf .leaf .leaf
  .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf) .leaf) .leaf (.node (.node .leaf .leaf
  .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf) .leaf)

lemma n77_s9_b8_tree_ok :
    n77_s9_chkL 10581142996433501989 11856890558890861566 n77_s9_b8_T1 n77_s9_b8_T2 n77_s9_b8_TD
    n77_s9_b8_TI (753 / 1000 : ℚ) 39273 0 262144 n77_s9_b8_tree = true := by
  decide +kernel

/-- **v281 Lemma P390 on the band** `6109/10⁴ ≤ ε ≤ 6981/10⁴`. -/
theorem n77_s9_b8_P390 {ε : ℝ} (he1 : (6109 : ℝ) / 10000 ≤ ε)
    (he2 : ε ≤ (6981 : ℝ) / 10000) {a b : ℝ} (ha : Real.pi / (2 * Real.cos ε) ≤ a) (hb : 0 ≤ b) :
    n77_s9_Lam a b ε ≤ 1.01 * Real.cos ε - 0.02 :=
  n77_s9_band_eps (p1 := 6109) (p2 := 6981) (E := n77_s9_b8_E) (sN := 10581142996433501989)
    (hN := 11856890558890861566) (M := (753 / 1000 : ℚ)) (A := 39273) (H := 262144)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    n77_s9_b8_hE n77_s9_b8_hE1 n77_s9_b8_hE2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) n77_s9_b8_T1_ok n77_s9_b8_T2_ok n77_s9_b8_TD_ok
    n77_s9_b8_TI_ok n77_s9_b8_tree_ok (by decide +kernel)
    (by decide +kernel) (by exact_mod_cast he1) (by exact_mod_cast he2) ha hb

end MockTheta.N77
