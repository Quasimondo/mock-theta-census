module

public import MockTheta.N77S9P390D

/-!
# v281 Lemma P390: the band 6981/10⁴ ≤ ε ≤ 7854/10⁴

Generated certificate (tables of `g₁`, `g₂`, `D`, `∫D` and a quadtree with 37 leaves),
checked by `decide +kernel`; see `MockTheta.N77S9P390D`.
-/

@[expose] public section

open QSeries.Ball QSeries.Ball.CBall

namespace MockTheta.N77

/-- The ball of `e^{iε}` on the band. -/
def n77_s9_b9_E : CBall := ⟨13600552432331482127, 12462236575203532362, 1486267206635500901⟩

lemma n77_s9_b9_hE : expB8 ⟨0, 13682872416674059911, 805200378817421932⟩ = some n77_s9_b9_E := by
  decide +kernel

lemma n77_s9_b9_hE1 : expB8 (mulI (ofRat 6981 10000)) =
    some ⟨14131401671293024142, 11856890558890858980, 2586⟩ := by
  decide +kernel

lemma n77_s9_b9_hE2 : expB8 (mulI (ofRat 7854 10000)) =
    some ⟨13043793869001681319, 13043841781619884843, 2702⟩ := by
  decide +kernel

def n77_s9_b9_zB : CBall := ⟨n77_s9_b9_E.im, -n77_s9_b9_E.re, n77_s9_b9_E.rad⟩

def n77_s9_b9_T1_0 : List n77_s9_Ent := [
  (16384, 1, 46, 0, 22447689286621025929), (24576, 2, 31, 0, 25507958954456205283),
  (32768, 2, 24, 0, 27101490549814321200), (49152, 3, 17, 0, 27587094752983248521),
  (65536, 4, 14, 0, 26717492465899154331), (81920, 4, 12, 0, 25695703737414184777),
  (98304, 5, 10, 0, 24787657300205697372), (114688, 6, 10, 0, 24205133143667829718)]

lemma n77_s9_b9_T1_0_ok : n77_s9_okM1 n77_s9_b9_zB n77_s9_b9_T1_0 = true := by
  decide +kernel

def n77_s9_b9_T1_1 : List n77_s9_Ent := [
  (131072, 7, 10, 0, 23884872441660690096), (163840, 8, 10, 0, 23724315777996750560),
  (196608, 10, 10, 0, 23684404342528802914), (229376, 11, 10, 0, 23653853570834965810)]

lemma n77_s9_b9_T1_1_ok : n77_s9_okM1 n77_s9_b9_zB n77_s9_b9_T1_1 = true := by
  decide +kernel

def n77_s9_b9_T1 : List n77_s9_Ent :=
  n77_s9_b9_T1_0 ++ n77_s9_b9_T1_1

lemma n77_s9_b9_T1_ok :
    n77_s9_okM1 n77_s9_b9_zB n77_s9_b9_T1 = true := by
  simp only [n77_s9_b9_T1,
    n77_s9_okM1_app, n77_s9_b9_T1_0_ok, n77_s9_b9_T1_1_ok, Bool.and_self]

def n77_s9_b9_T2_0 : List n77_s9_Ent := [
  (41993, 2, 19, 0, -10858763578173781054), (50185, 3, 17, 0, -10787328953344789275),
  (58377, 3, 15, 0, -10197415351436695092), (74761, 4, 12, 0, -9010832420281616907),
  (107529, 6, 10, 0, -7899860652913087874), (173065, 9, 10, 0, -8500019311275500811)]

lemma n77_s9_b9_T2_0_ok : n77_s9_okM2 n77_s9_b9_zB n77_s9_b9_T2_0 = true := by
  decide +kernel

def n77_s9_b9_T2 : List n77_s9_Ent :=
  n77_s9_b9_T2_0

lemma n77_s9_b9_T2_ok :
    n77_s9_okM2 n77_s9_b9_zB n77_s9_b9_T2 = true := by
  unfold n77_s9_b9_T2
  exact n77_s9_b9_T2_0_ok

def n77_s9_b9_TD_0 : List n77_s9_Ent := [
  (16384, 0, 0, 12269339977238072919, 17012096200794415477),
  (24576, 0, 0, 4789828897147788940, 11903963232482302777),
  (32768, 0, 0, -516968667964582741, 8968543779148102375),
  (41993, 0, 0, -5092692912098453336, 7063225184569118260),
  (49152, 0, 0, -7996479748054866720, 6231788922614160953),
  (50185, 0, 0, -8380146932430200206, 6147149276015542669),
  (58377, 0, 0, -11169401616023567051, 5729272704200347103),
  (65536, 0, 0, -13303277313167238401, 5667747581058131830),
  (74761, 0, 0, -15732653530998915294, 5908777012781341417),
  (81920, 0, 0, -17419549295959140441, 6294231821822572347),
  (98304, 0, 0, -20782788393257522380, 7673748948080532966),
  (107529, 0, 0, -22437384977178890279, 8689558013714051547),
  (114688, 0, 0, -23626366532819298032, 9572927032075099872),
  (131072, 0, 0, -26089585958369894061, 11852463830080846400),
  (163840, 0, 0, -30205857941161796101, 17221704294401629475),
  (173065, 0, 0, -31216313481909775867, 18881654403208536190),
  (196608, 0, 0, -33569097038460178039, 23343977644215932653),
  (229376, 0, 0, -36412675178021953692, 29985911951766842115)]

lemma n77_s9_b9_TD_0_ok : n77_s9_okD 11856890558890856394 n77_s9_b9_TD_0 = true := by
  decide +kernel

def n77_s9_b9_TD : List n77_s9_Ent :=
  n77_s9_b9_TD_0

lemma n77_s9_b9_TD_ok :
    n77_s9_okD 11856890558890856394 n77_s9_b9_TD = true := by
  unfold n77_s9_b9_TD
  exact n77_s9_b9_TD_0_ok

def n77_s9_b9_TI_0 : List n77_s9_Ent := [
  (16384, 1, 46, 0, 26415846149671838566), (32768, 1, 24, 0, 35844756161592940724),
  (65536, 2, 14, 0, 43414304917367539969), (131072, 3, 10, 0, 46737077976174016966)]

lemma n77_s9_b9_TI_0_ok : n77_s9_okI 11856890558890856394 n77_s9_b9_TI_0 = true := by
  decide +kernel

def n77_s9_b9_TI : List n77_s9_Ent :=
  n77_s9_b9_TI_0

lemma n77_s9_b9_TI_ok :
    n77_s9_okI 11856890558890856394 n77_s9_b9_TI = true := by
  unfold n77_s9_b9_TI
  exact n77_s9_b9_TI_0_ok

/-- The quadtree of the band. -/
def n77_s9_b9_tree : n77_s9_QT :=
  (.node (.node (.node (.node .leaf .leaf (.node .leaf .leaf .leaf .leaf) .leaf) .leaf (.node
  .leaf .leaf .leaf .leaf) .leaf) .leaf (.node (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf
  .leaf .leaf .leaf) .leaf) .leaf) .leaf (.node (.node .leaf .leaf .leaf .leaf) .leaf (.node
  .leaf .leaf .leaf .leaf) .leaf) .leaf)

lemma n77_s9_b9_tree_ok :
    n77_s9_chkL 11856890558890856394 13043841781619887545 n77_s9_b9_T1 n77_s9_b9_T2 n77_s9_b9_TD
    n77_s9_b9_TI (347 / 500 : ℚ) 41993 0 262144 n77_s9_b9_tree = true := by
  decide +kernel

/-- **v281 Lemma P390 on the band** `6981/10⁴ ≤ ε ≤ 7854/10⁴`. -/
theorem n77_s9_b9_P390 {ε : ℝ} (he1 : (6981 : ℝ) / 10000 ≤ ε)
    (he2 : ε ≤ (7854 : ℝ) / 10000) {a b : ℝ} (ha : Real.pi / (2 * Real.cos ε) ≤ a) (hb : 0 ≤ b) :
    n77_s9_Lam a b ε ≤ 1.01 * Real.cos ε - 0.02 :=
  n77_s9_band_eps (p1 := 6981) (p2 := 7854) (E := n77_s9_b9_E) (sN := 11856890558890856394)
    (hN := 13043841781619887545) (M := (347 / 500 : ℚ)) (A := 41993) (H := 262144)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    n77_s9_b9_hE n77_s9_b9_hE1 n77_s9_b9_hE2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) n77_s9_b9_T1_ok n77_s9_b9_T2_ok n77_s9_b9_TD_ok
    n77_s9_b9_TI_ok n77_s9_b9_tree_ok (by decide +kernel)
    (by decide +kernel) (by exact_mod_cast he1) (by exact_mod_cast he2) ha hb

end MockTheta.N77
