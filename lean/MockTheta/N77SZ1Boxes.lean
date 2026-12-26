module

public import MockTheta.N77SZ1Spec
public import MockTheta.N77SBoxes362
import Mathlib.Tactic

/-!
# The boxes of `z1.json` for v270 Lemma P365

`n77_ss_tboxZ_spec`: Lemma P365 on a box `[j/400, (j+1)/400]` from a covering chain of checked
sub-boxes. `n77_ss_tabZ`: the 20 boxes of `z1.json` (v270 §1).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Ball

/-- **Lemma P365 on a box** `[j/400, (j+1)/400]` from a covering chain of checked sub-boxes. -/
theorem n77_ss_tboxZ_spec {b : n77_ss_Box} {l : List n77_ss_Cfg}
    (h : n77_ss_tboxL 400 b l = true) (hb : ∀ c ∈ l, n77_ss_boxZ b c = true) {a : ℝ}
    (ha0 : (b.j : ℝ) / 400 ≤ a) (ha1 : a ≤ ((b.j : ℝ) + 1) / 400) (ha95 : 0.95 ≤ a) :
    n77_ss_P365 b a := by
  obtain ⟨c, hc, h0, h1⟩ := n77_ss_tboxL_cover (by norm_num) h (by exact_mod_cast ha0)
    (by exact_mod_cast ha1)
  exact n77_ss_boxZ_spec (hb c hc) h0 h1 ha95

/-- **The 20 boxes of `z1.json`** (v270 §1): `⟨j, false, dr, di, η_L·10⁶⟩` for the box
`[j/400, (j+1)/400]`, `d = (dr + i·di)/2⁶⁰` (the double precision value of `e^{iθ}` used by
`certify_z1.py`). -/
def n77_ss_tabZ : List n77_ss_Box := [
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
  ⟨395, false, -1029531415830938752, 518934542694990272, 1070686⟩,
  ⟨396, false, -1030034958216915584, 517934340081822336, 1054978⟩,
  ⟨397, false, -1030537423282940544, 516933859403960128, 1039270⟩,
  ⟨398, false, -1031038841296327040, 515933041705261696, 1023562⟩,
  ⟨399, false, -1031539242280166144, 514931827935481664, 1007854⟩]

/-- The `k`-th box of `z1.json`. -/
def n77_ss_tabZk (k : ℕ) : n77_ss_Box := n77_ss_tabZ.getD k ⟨0, false, 0, 0, 0⟩

lemma n77_ss_tabZk_j : ∀ k < 20, (n77_ss_tabZk k).j = 380 + k := by decide

end MockTheta.N77
