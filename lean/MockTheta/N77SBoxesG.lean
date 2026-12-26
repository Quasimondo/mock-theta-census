module

public import MockTheta.N77SSpecG
public import MockTheta.N77SBoxes362
import Mathlib.Tactic

/-!
# Lists of boxes with the bound `s_m`, and the table of `high.json` (v269 Lemma P364 (c))

`n77_ss_tboxG_spec`: as `n77_ss_tbox362_spec` of `MockTheta.N77SBoxes362` for the check
`n77_ss_boxG sm`, with boxes `[j/den, (j+1)/den]`. `n77_ss_tabH`: the 16 boxes of
`high.json` (v269 §1, all of case A), `j/400 ≤ a ≤ (j+1)/400`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Ball

/-- **Lemma P362 with the bound `s_m`** on a box `[j/den, (j+1)/den]` from a covering chain of
checked sub-boxes. -/
theorem n77_ss_tboxG_spec {sm : ℚ} {den : ℕ} (hden : 0 < den) {b : n77_ss_Box}
    {l : List n77_ss_Cfg} (h : n77_ss_tboxL den b l = true)
    (hb : ∀ c ∈ l, n77_ss_boxG sm b c = true) {a : ℝ} (ha0 : (b.j : ℝ) / den ≤ a)
    (ha1 : a ≤ ((b.j : ℝ) + 1) / den) : n77_ss_P362G sm b a := by
  obtain ⟨c, hc, h0, h1⟩ := n77_ss_tboxL_cover hden h ha0 ha1
  exact n77_ss_boxG_spec (hb c hc) h0 h1

/-- **The 16 boxes of `high.json`** (v269 §1): `⟨j, false, dr, di, η_L·10⁶⟩` for the box
`[j/400, (j+1)/400]`, `d = (dr + i·di)/2⁶⁰` (the double precision value of `e^{iθ}` used by
`certify_high.py` through `certify_contour.py`). -/
def n77_ss_tabH : List n77_ss_Box := [
  ⟨380, false, -1021827615948126208, 533944116055870080, 1306305⟩,
  ⟨381, false, -1022351131289863936, 532941047523317824, 1290597⟩,
  ⟨382, false, -1022873082623571328, 531938579752463936, 1274889⟩,
  ⟨383, false, -1023393504485470592, 530936654189426816, 1259181⟩,
  ⟨384, false, -1023912431089303424, 529935212309682496, 1243473⟩,
  ⟨385, false, -1024429896332034176, 528934195610430912, 1227765⟩,
  ⟨386, false, -1024945933799488256, 527933545602863552, 1212058⟩,
  ⟨387, false, -1025460576771931392, 526933203804328128, 1196350⟩,
  ⟨388, false, -1025973858229581952, 525933111730400256, 1180642⟩,
  ⟨389, false, -1026485810858057088, 524933210886864128, 1164934⟩,
  ⟨390, false, -1026996467053749504, 523933442761609344, 1149226⟩,
  ⟨391, false, -1027505858929133440, 522933748816443776, 1133518⟩,
  ⟨392, false, -1028014018317999744, 521934070478825216, 1117810⟩,
  ⟨393, false, -1028520976780612992, 520934349133525184, 1102102⟩,
  ⟨394, false, -1029026765608797184, 519934526114215168, 1086394⟩,
  ⟨395, false, -1029531415830938752, 518934542694990272, 1070686⟩]

/-- The `k`-th box of `high.json`. -/
def n77_ss_tabHk (k : ℕ) : n77_ss_Box := n77_ss_tabH.getD k ⟨0, false, 0, 0, 0⟩

lemma n77_ss_tabHk_j : ∀ k < 16, (n77_ss_tabHk k).j = 380 + k := by decide

end MockTheta.N77
