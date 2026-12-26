module

public import MockTheta.N77S9P390D

/-!
# v281 Lemma P390: the band 7854/10⁴ ≤ ε ≤ 8727/10⁴

Generated certificate (tables of `g₁`, `g₂`, `D`, `∫D` and a quadtree with 31 leaves),
checked by `decide +kernel`; see `MockTheta.N77S9P390D`.
-/

@[expose] public section

open QSeries.Ball QSeries.Ball.CBall

namespace MockTheta.N77

/-- The ball of `e^{iε}` on the band. -/
def n77_s9_b10_E : CBall := ⟨12462186617500856322, 13600598208590717269, 1566795971510096405⟩

lemma n77_s9_b10_hE : expB8 ⟨0, 15293273174308903767, 805200378817421932⟩ = some n77_s9_b10_E := by
  decide +kernel

lemma n77_s9_b10_hE1 : expB8 (mulI (ofRat 7854 10000)) =
    some ⟨13043793869001681319, 13043841781619884843, 2702⟩ := by
  decide +kernel

lemma n77_s9_b10_hE2 : expB8 (mulI (ofRat 8727 10000)) =
    some ⟨11856838651274133057, 14131445223988601639, 2804⟩ := by
  decide +kernel

def n77_s9_b10_zB : CBall := ⟨n77_s9_b10_E.im, -n77_s9_b10_E.re, n77_s9_b10_E.rad⟩

def n77_s9_b10_T1_0 : List n77_s9_Ent := [
  (16384, 1, 42, 0, 22711616685149542379), (32768, 2, 22, 0, 27738603708228158079),
  (49152, 3, 16, 0, 28637555818069112497), (65536, 4, 13, 0, 28195497906475607604),
  (81920, 5, 11, 0, 27394288027013820020), (98304, 5, 10, 0, 26759861636206300926),
  (131072, 7, 10, 0, 25981132130801076528), (163840, 9, 10, 0, 25753616580339361073)]

lemma n77_s9_b10_T1_0_ok : n77_s9_okM1 n77_s9_b10_zB n77_s9_b10_T1_0 = true := by
  decide +kernel

def n77_s9_b10_T1_1 : List n77_s9_Ent := [
  (196608, 10, 10, 0, 25711758728276817198), (229376, 12, 10, 0, 25687032676948998604)]

lemma n77_s9_b10_T1_1_ok : n77_s9_okM1 n77_s9_b10_zB n77_s9_b10_T1_1 = true := by
  decide +kernel

def n77_s9_b10_T1 : List n77_s9_Ent :=
  n77_s9_b10_T1_0 ++ n77_s9_b10_T1_1

lemma n77_s9_b10_T1_ok :
    n77_s9_okM1 n77_s9_b10_zB n77_s9_b10_T1 = true := by
  simp only [n77_s9_b10_T1,
    n77_s9_okM1_app, n77_s9_b10_T1_0_ok, n77_s9_b10_T1_1_ok, Bool.and_self]

def n77_s9_b10_T2_0 : List n77_s9_Ent := [
  (45495, 3, 17, 0, -11022030514323440254), (61879, 4, 13, 0, -10538947407716941828),
  (78263, 4, 11, 0, -9686104736178288432), (111031, 6, 10, 0, -9044425565953698665),
  (176567, 9, 10, 0, -9399590411964161047)]

lemma n77_s9_b10_T2_0_ok : n77_s9_okM2 n77_s9_b10_zB n77_s9_b10_T2_0 = true := by
  decide +kernel

def n77_s9_b10_T2 : List n77_s9_Ent :=
  n77_s9_b10_T2_0

lemma n77_s9_b10_T2_ok :
    n77_s9_okM2 n77_s9_b10_zB n77_s9_b10_T2 = true := by
  unfold n77_s9_b10_T2
  exact n77_s9_b10_T2_0_ok

def n77_s9_b10_TD_0 : List n77_s9_Ent := [
  (16384, 0, 0, 10509392426218220391, 15726929138866173248),
  (32768, 0, 0, -2276916218984435268, 8158157206311470445),
  (45495, 0, 0, -8330215293996182339, 6157811606755686265),
  (49152, 0, 0, -9756427299074719247, 5896182838869139323),
  (61879, 0, 0, -14004035975433090911, 5701527637966730550),
  (65536, 0, 0, -15063224864187090928, 5806921986404720498),
  (78263, 0, 0, -18337067037422462040, 6586033288625312277),
  (81920, 0, 0, -19179496846978992969, 6908186716260771313),
  (98304, 0, 0, -22542735944277374907, 8762484331610342232),
  (111031, 0, 0, -24788529701287954468, 10569644050055725562),
  (131072, 0, 0, -27849533509389746588, 13890760191793876264),
  (163840, 0, 0, -31965805492181648628, 20209561634297879936),
  (176567, 0, 0, -33345807631801046128, 22882512970134445327),
  (196608, 0, 0, -35329044589480030567, 27281395962295403710),
  (229376, 0, 0, -38172622729041806219, 34872891248029533771)]

lemma n77_s9_b10_TD_0_ok : n77_s9_okD 13043841781619882141 n77_s9_b10_TD_0 = true := by
  decide +kernel

def n77_s9_b10_TD : List n77_s9_Ent :=
  n77_s9_b10_TD_0

lemma n77_s9_b10_TD_ok :
    n77_s9_okD 13043841781619882141 n77_s9_b10_TD = true := by
  unfold n77_s9_b10_TD
  exact n77_s9_b10_TD_0_ok

def n77_s9_b10_TI_0 : List n77_s9_Ent := [
  (16384, 1, 42, 0, 25186439785548727592), (32768, 1, 22, 0, 33698384301079855873),
  (65536, 2, 13, 0, 40123474314052806079), (131072, 3, 10, 0, 42629080614099921732)]

lemma n77_s9_b10_TI_0_ok : n77_s9_okI 13043841781619882141 n77_s9_b10_TI_0 = true := by
  decide +kernel

def n77_s9_b10_TI : List n77_s9_Ent :=
  n77_s9_b10_TI_0

lemma n77_s9_b10_TI_ok :
    n77_s9_okI 13043841781619882141 n77_s9_b10_TI = true := by
  unfold n77_s9_b10_TI
  exact n77_s9_b10_TI_0_ok

/-- The quadtree of the band. -/
def n77_s9_b10_tree : n77_s9_QT :=
  (.node (.node (.node (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf)
  .leaf) .leaf (.node (.node .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf) .leaf (.node
  (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf) .leaf)

lemma n77_s9_b10_tree_ok :
    n77_s9_chkL 13043841781619882141 14131445223988604443 n77_s9_b10_T1 n77_s9_b10_T2
    n77_s9_b10_TD n77_s9_b10_TI (629 / 1000 : ℚ) 45495 0 262144 n77_s9_b10_tree = true := by
  decide +kernel

/-- **v281 Lemma P390 on the band** `7854/10⁴ ≤ ε ≤ 8727/10⁴`. -/
theorem n77_s9_b10_P390 {ε : ℝ} (he1 : (7854 : ℝ) / 10000 ≤ ε)
    (he2 : ε ≤ (8727 : ℝ) / 10000) {a b : ℝ} (ha : Real.pi / (2 * Real.cos ε) ≤ a) (hb : 0 ≤ b) :
    n77_s9_Lam a b ε ≤ 1.01 * Real.cos ε - 0.02 :=
  n77_s9_band_eps (p1 := 7854) (p2 := 8727) (E := n77_s9_b10_E) (sN := 13043841781619882141)
    (hN := 14131445223988604443) (M := (629 / 1000 : ℚ)) (A := 45495) (H := 262144)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    n77_s9_b10_hE n77_s9_b10_hE1 n77_s9_b10_hE2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) n77_s9_b10_T1_ok n77_s9_b10_T2_ok n77_s9_b10_TD_ok
    n77_s9_b10_TI_ok n77_s9_b10_tree_ok (by decide +kernel)
    (by decide +kernel) (by exact_mod_cast he1) (by exact_mod_cast he2) ha hb

end MockTheta.N77
