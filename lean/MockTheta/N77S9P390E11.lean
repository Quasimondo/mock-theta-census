module

public import MockTheta.N77S9P390D

/-!
# v281 Lemma P390: the band 8727/10⁴ ≤ ε ≤ 9614/10⁴

Generated certificate (tables of `g₁`, `g₂`, `D`, `∫D` and a quadtree with 13 leaves),
checked by `decide +kernel`; see `MockTheta.N77S9P390D`.
-/

@[expose] public section

open QSeries.Ball QSeries.Ball.CBall

namespace MockTheta.N77

/-- The ball of `e^{iε}` on the band. -/
def n77_s9_b11_E : CBall := ⟨11218655659970906264, 14643228199544703268, 1674343762126180254⟩

lemma n77_s9_b11_hE : expB8 ⟨0, 16916586652795344309, 818113099669018618⟩ = some n77_s9_b11_E := by
  decide +kernel

lemma n77_s9_b11_hE1 : expB8 (mulI (ofRat 8727 10000)) =
    some ⟨11856838651274133057, 14131445223988601639, 2804⟩ := by
  decide +kernel

lemma n77_s9_b11_hE2 : expB8 (mulI (ofRat 9614 10000)) =
    some ⟨10558410059072940947, 15126213800730366450, 2914⟩ := by
  decide +kernel

def n77_s9_b11_zB : CBall := ⟨n77_s9_b11_E.im, -n77_s9_b11_E.re, n77_s9_b11_E.rad⟩

def n77_s9_b11_T1_0 : List n77_s9_Ent := [
  (32768, 2, 21, 0, 28466803371227048174), (49152, 3, 15, 0, 29737979311536933574),
  (65536, 4, 12, 0, 29641443693039373598), (98304, 6, 10, 0, 28595007370725986871)]

lemma n77_s9_b11_T1_0_ok : n77_s9_okM1 n77_s9_b11_zB n77_s9_b11_T1_0 = true := by
  decide +kernel

def n77_s9_b11_T1 : List n77_s9_Ent :=
  n77_s9_b11_T1_0

lemma n77_s9_b11_T1_ok :
    n77_s9_okM1 n77_s9_b11_zB n77_s9_b11_T1 = true := by
  unfold n77_s9_b11_T1
  exact n77_s9_b11_T1_0_ok

def n77_s9_b11_T2_0 : List n77_s9_Ent := [
  (50049, 3, 15, 0, -10973107776348684854), (66433, 4, 12, 0, -10696984174572972415),
  (82817, 5, 10, 0, -10292697302216272929), (115585, 7, 10, 0, -9960824289241409419)]

lemma n77_s9_b11_T2_0_ok : n77_s9_okM2 n77_s9_b11_zB n77_s9_b11_T2_0 = true := by
  decide +kernel

def n77_s9_b11_T2 : List n77_s9_Ent :=
  n77_s9_b11_T2_0

lemma n77_s9_b11_T2_ok :
    n77_s9_okM2 n77_s9_b11_zB n77_s9_b11_T2 = true := by
  unfold n77_s9_b11_T2
  exact n77_s9_b11_T2_0_ok

def n77_s9_b11_TD_0 : List n77_s9_Ent := [
  (32768, 0, 0, -3754248505761086815, 7550907673429792253),
  (49152, 0, 0, -11233759585851370794, 5723974682934947808),
  (50049, 0, 0, -11567368731366731498, 5699835907681251488),
  (65536, 0, 0, -16540557150963742475, 6069755207418015661),
  (66433, 0, 0, -16791327926831747228, 6128454801811675292),
  (82817, 0, 0, -20857717737597415334, 7714643080641446720),
  (98304, 0, 0, -24020068231054026454, 9895400306518610750),
  (115585, 0, 0, -27007361119005752979, 12870155878423988143)]

lemma n77_s9_b11_TD_0_ok : n77_s9_okD 14131445223988598835 n77_s9_b11_TD_0 = true := by
  decide +kernel

def n77_s9_b11_TD : List n77_s9_Ent :=
  n77_s9_b11_TD_0

lemma n77_s9_b11_TD_ok :
    n77_s9_okD 14131445223988598835 n77_s9_b11_TD = true := by
  unfold n77_s9_b11_TD
  exact n77_s9_b11_TD_0_ok

def n77_s9_b11_TI_0 : List n77_s9_Ent := [
  (32768, 1, 21, 0, 31940808511501917336), (65536, 2, 12, 0, 37488187108318584347)]

lemma n77_s9_b11_TI_0_ok : n77_s9_okI 14131445223988598835 n77_s9_b11_TI_0 = true := by
  decide +kernel

def n77_s9_b11_TI : List n77_s9_Ent :=
  n77_s9_b11_TI_0

lemma n77_s9_b11_TI_ok :
    n77_s9_okI 14131445223988598835 n77_s9_b11_TI = true := by
  unfold n77_s9_b11_TI
  exact n77_s9_b11_TI_0_ok

/-- The quadtree of the band. -/
def n77_s9_b11_tree : n77_s9_QT :=
  (.node (.node .leaf .leaf (.node .leaf .leaf .leaf .leaf) .leaf) .leaf (.node .leaf .leaf .leaf
  .leaf) .leaf)

lemma n77_s9_b11_tree_ok :
    n77_s9_chkL 14131445223988598835 15126213800730369364 n77_s9_b11_T1 n77_s9_b11_T2
    n77_s9_b11_TD n77_s9_b11_TI (279 / 500 : ℚ) 50049 0 131072 n77_s9_b11_tree = true := by
  decide +kernel

/-- **v281 Lemma P390 on the band** `8727/10⁴ ≤ ε ≤ 9614/10⁴`. -/
theorem n77_s9_b11_P390 {ε : ℝ} (he1 : (8727 : ℝ) / 10000 ≤ ε)
    (he2 : ε ≤ (9614 : ℝ) / 10000) {a b : ℝ} (ha : Real.pi / (2 * Real.cos ε) ≤ a) (hb : 0 ≤ b) :
    n77_s9_Lam a b ε ≤ 1.01 * Real.cos ε - 0.02 :=
  n77_s9_band_eps (p1 := 8727) (p2 := 9614) (E := n77_s9_b11_E) (sN := 14131445223988598835)
    (hN := 15126213800730369364) (M := (279 / 500 : ℚ)) (A := 50049) (H := 131072)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    n77_s9_b11_hE n77_s9_b11_hE1 n77_s9_b11_hE2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) n77_s9_b11_T1_ok n77_s9_b11_T2_ok n77_s9_b11_TD_ok
    n77_s9_b11_TI_ok n77_s9_b11_tree_ok (by decide +kernel)
    (by decide +kernel) (by exact_mod_cast he1) (by exact_mod_cast he2) ha hb

end MockTheta.N77
