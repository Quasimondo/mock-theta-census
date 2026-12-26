module

public import MockTheta.N77S9P390D

/-!
# v281 Lemma P390: the band 9614/10⁴ ≤ ε ≤ 10500/10⁴

Generated certificate (tables of `g₁`, `g₂`, `D`, `∫D` and a quadtree with 13 leaves),
checked by `decide +kernel`; see `MockTheta.N77S9P390D`.
-/

@[expose] public section

open QSeries.Ball QSeries.Ball.CBall

namespace MockTheta.N77

/-- The ball of `e^{iε}` on the band. -/
def n77_s9_b12_E : CBall := ⟨9878179247922142152, 15578958298514660445, 1753661628254241795⟩

lemma n77_s9_b12_hE : expB8 ⟨0, 18551890514929696060, 817190762465333140⟩ = some n77_s9_b12_E := by
  decide +kernel

lemma n77_s9_b12_hE1 : expB8 (mulI (ofRat 9614 10000)) =
    some ⟨10558410059072940947, 15126213800730366450, 2914⟩ := by
  decide +kernel

lemma n77_s9_b12_hE2 : expB8 (mulI (ofRat 10500 10000)) =
    some ⟨9178565778946166354, 16001134246124454575, 3017⟩ := by
  decide +kernel

def n77_s9_b12_zB : CBall := ⟨n77_s9_b12_E.im, -n77_s9_b12_E.re, n77_s9_b12_E.rad⟩

def n77_s9_b12_T1_0 : List n77_s9_Ent := [
  (32768, 2, 20, 0, 29072247848235595368), (49152, 3, 14, 0, 30682975731046878048),
  (65536, 4, 11, 0, 30855517824543292802), (98304, 6, 10, 0, 30215377442399933623)]

lemma n77_s9_b12_T1_0_ok : n77_s9_okM1 n77_s9_b12_zB n77_s9_b12_T1_0 = true := by
  decide +kernel

def n77_s9_b12_T1 : List n77_s9_Ent :=
  n77_s9_b12_T1_0

lemma n77_s9_b12_T1_ok :
    n77_s9_okM1 n77_s9_b12_zB n77_s9_b12_T1 = true := by
  unfold n77_s9_b12_T1
  exact n77_s9_b12_T1_0_ok

def n77_s9_b12_T2_0 : List n77_s9_Ent := [
  (56204, 4, 13, 0, -11178595424965224885), (72588, 5, 11, 0, -11027679630348923001),
  (88972, 5, 10, 0, -10808466874467970559), (121740, 7, 10, 0, -10715277046410342853)]

lemma n77_s9_b12_T2_0_ok : n77_s9_okM2 n77_s9_b12_zB n77_s9_b12_T2_0 = true := by
  decide +kernel

def n77_s9_b12_T2 : List n77_s9_Ent :=
  n77_s9_b12_T2_0

lemma n77_s9_b12_T2_ok :
    n77_s9_okM2 n77_s9_b12_zB n77_s9_b12_T2 = true := by
  unfold n77_s9_b12_T2
  exact n77_s9_b12_T2_0_ok

def n77_s9_b12_TD_0 : List n77_s9_Ent := [
  (32768, 0, 0, -5009121106242171718, 7091849934342119111),
  (49152, 0, 0, -12488632186332455697, 5662824374543980547),
  (56204, 0, 0, -14961794381009377076, 5793911684817023124),
  (65536, 0, 0, -17795429751444827378, 6406512329723754280),
  (72588, 0, 0, -19680687160614167428, 7125504425504378187),
  (88972, 0, 0, -23435007152652872372, 9421669953757818657),
  (98304, 0, 0, -25274940831535111357, 11027972290217761130),
  (121740, 0, 0, -29219277236809836345, 15738370910185145513)]

lemma n77_s9_b12_TD_0_ok : n77_s9_okD 15126213800730363536 n77_s9_b12_TD_0 = true := by
  decide +kernel

def n77_s9_b12_TD : List n77_s9_Ent :=
  n77_s9_b12_TD_0

lemma n77_s9_b12_TD_ok :
    n77_s9_okD 15126213800730363536 n77_s9_b12_TD = true := by
  unfold n77_s9_b12_TD
  exact n77_s9_b12_TD_0_ok

def n77_s9_b12_TI_0 : List n77_s9_Ent := [
  (32768, 1, 20, 0, 30481315256324885378), (65536, 2, 11, 0, 35342920444640949663)]

lemma n77_s9_b12_TI_0_ok : n77_s9_okI 15126213800730363536 n77_s9_b12_TI_0 = true := by
  decide +kernel

def n77_s9_b12_TI : List n77_s9_Ent :=
  n77_s9_b12_TI_0

lemma n77_s9_b12_TI_ok :
    n77_s9_okI 15126213800730363536 n77_s9_b12_TI = true := by
  unfold n77_s9_b12_TI
  exact n77_s9_b12_TI_0_ok

/-- The quadtree of the band. -/
def n77_s9_b12_tree : n77_s9_QT :=
  (.node (.node .leaf .leaf (.node .leaf .leaf .leaf .leaf) .leaf) .leaf (.node .leaf .leaf .leaf
  .leaf) .leaf)

lemma n77_s9_b12_tree_ok :
    n77_s9_chkL 15126213800730363536 16001134246124457592 n77_s9_b12_T1 n77_s9_b12_T2
    n77_s9_b12_TD n77_s9_b12_TI (241 / 500 : ℚ) 56204 0 131072 n77_s9_b12_tree = true := by
  decide +kernel

/-- **v281 Lemma P390 on the band** `9614/10⁴ ≤ ε ≤ 10500/10⁴`. -/
theorem n77_s9_b12_P390 {ε : ℝ} (he1 : (9614 : ℝ) / 10000 ≤ ε)
    (he2 : ε ≤ (10500 : ℝ) / 10000) {a b : ℝ} (ha : Real.pi / (2 * Real.cos ε) ≤ a) (hb : 0 ≤ b) :
    n77_s9_Lam a b ε ≤ 1.01 * Real.cos ε - 0.02 :=
  n77_s9_band_eps (p1 := 9614) (p2 := 10500) (E := n77_s9_b12_E) (sN := 15126213800730363536)
    (hN := 16001134246124457592) (M := (241 / 500 : ℚ)) (A := 56204) (H := 131072)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    n77_s9_b12_hE n77_s9_b12_hE1 n77_s9_b12_hE2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) n77_s9_b12_T1_ok n77_s9_b12_T2_ok n77_s9_b12_TD_ok
    n77_s9_b12_TI_ok n77_s9_b12_tree_ok (by decide +kernel)
    (by decide +kernel) (by exact_mod_cast he1) (by exact_mod_cast he2) ha hb

end MockTheta.N77
