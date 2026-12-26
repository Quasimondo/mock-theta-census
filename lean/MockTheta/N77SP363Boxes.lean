module

public import MockTheta.N77SP363Spec
public import MockTheta.N77SBoxes362
import Mathlib.Tactic

/-!
# Lists of boxes for v268 Lemma P363, and the table of the 25 boxes

`n77_ss_tboxL3`: a chain of consecutive sub-boxes of `a` that covers the box `[j/100, (j+1)/100]`;
`n77_ss_tbox363_spec`: Lemma P363 on a box of the text from such a chain of checked sub-boxes;
`n77_ss_tab363`: the 25 boxes of `contours2.json` (v268 §1).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Ball

/-- Consecutive sub-boxes: each ends where the next one begins. -/
def n77_ss_chain3 : List n77_ss_Cfg3 → Bool
  | [] => true
  | [_] => true
  | cf :: cf' :: rest => decide (cf.x1 = cf'.x0) && n77_ss_chain3 (cf' :: rest)

theorem n77_ss_chain3_cover : ∀ (l : List n77_ss_Cfg3) (cf : n77_ss_Cfg3),
    n77_ss_chain3 (cf :: l) = true → ∀ t : ℝ, (cf.x0 : ℝ) ≤ t →
      t ≤ ((cf :: l).getLast (List.cons_ne_nil _ _)).x1 →
      ∃ c ∈ cf :: l, (c.x0 : ℝ) ≤ t ∧ t ≤ c.x1 := by
  intro l
  induction l with
  | nil => intro cf _ t h0 h1; exact ⟨cf, List.mem_singleton_self _, h0, h1⟩
  | cons cf' rest ih =>
    intro cf h t h0 h1
    simp only [n77_ss_chain3, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨he, hr⟩ := h
    rw [List.getLast_cons (List.cons_ne_nil _ _)] at h1
    rcases le_total t (cf.x1 : ℝ) with h2 | h2
    · exact ⟨cf, List.mem_cons_self, h0, h2⟩
    · obtain ⟨c, hc, h3⟩ := ih cf' hr t (by rw [← he]; exact h2) h1
      exact ⟨c, List.mem_cons_of_mem _ hc, h3⟩

/-- A chain of sub-boxes that covers the box `[j/100, (j+1)/100]` of `a`. -/
def n77_ss_tboxL3 (b : n77_ss_Box3) : List n77_ss_Cfg3 → Bool
  | [] => false
  | cf :: l => n77_ss_chain3 (cf :: l) && decide (100 * cf.x0 ≤ (b.j : ℤ) * S) &&
    decide (((b.j : ℤ) + 1) * S ≤ 100 * ((cf :: l).getLast (List.cons_ne_nil _ _)).x1)

theorem n77_ss_tboxL3_cover {b : n77_ss_Box3} {l : List n77_ss_Cfg3}
    (h : n77_ss_tboxL3 b l = true) {a : ℝ} (ha0 : (b.j : ℝ) / 100 ≤ a)
    (ha1 : a ≤ ((b.j : ℝ) + 1) / 100) :
    ∃ c ∈ l, (c.x0 : ℝ) ≤ a * S ∧ a * S ≤ c.x1 := by
  cases l with
  | nil => simp [n77_ss_tboxL3] at h
  | cons cf l =>
    simp only [n77_ss_tboxL3, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hb, h0⟩, h1⟩ := h
    have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
    have h0' : (100 : ℝ) * cf.x0 ≤ (b.j : ℝ) * S := by exact_mod_cast h0
    have h1' : ((b.j : ℝ) + 1) * S ≤ 100 * ((cf :: l).getLast (List.cons_ne_nil _ _)).x1 := by
      exact_mod_cast h1
    refine n77_ss_chain3_cover l cf hb (a * S) ?_ ?_
    · rw [div_le_iff₀ (by norm_num)] at ha0; nlinarith
    · rw [le_div_iff₀ (by norm_num)] at ha1; nlinarith

/-- A default configuration. -/
def n77_ss_cfg30 : n77_ss_Cfg3 := ⟨0, 0, 0, 0, [], [], 0, [], 0, [], 0, [], 0, [], 0, [], 0, []⟩

/-- All sub-boxes of a list pass a check `f` (by index, for separate kernel checks). -/
lemma n77_ss_all_of_idx3 {f : n77_ss_Cfg3 → Bool} {l : List n77_ss_Cfg3}
    (h : ∀ i < l.length, f (l.getD i n77_ss_cfg30) = true) : ∀ c ∈ l, f c = true := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have := h i hi
  rwa [List.getD_eq_getElem _ _ hi] at this

/-- **Lemma P363 on a box of the text** from a covering chain of checked sub-boxes. -/
theorem n77_ss_tbox363_spec {b : n77_ss_Box3} {l : List n77_ss_Cfg3}
    (h : n77_ss_tboxL3 b l = true) (hb : ∀ c ∈ l, n77_ss_box363 b c = true) {a : ℝ}
    (ha0 : (b.j : ℝ) / 100 ≤ a) (ha1 : a ≤ ((b.j : ℝ) + 1) / 100) : n77_ss_P363 b a := by
  obtain ⟨c, hc, h0, h1⟩ := n77_ss_tboxL3_cover h ha0 ha1
  exact n77_ss_box363_spec (hb c hc) h0 h1

/-- **The 25 boxes of `contours2.json`** (v268 §1): `⟨j, ε (degrees), dr, di, s₂·10⁶, R·10⁶,
η_L·10⁶⟩` with `d = (dr + i·di)/2⁶⁰` (the double precision direction of `certify_contour2.py`). -/
def n77_ss_tab363 : List n77_ss_Box3 := [
  ⟨5, 15, -1136211250290548992, 195581160897728512, 261415, 5924528, 6937610⟩,
  ⟨6, 15, -1129020481444785152, 233539607482545984, 261993, 5876363, 6874778⟩,
  ⟨7, 15, -1120553462095453952, 271270961163940032, 262693, 5827596, 6811946⟩,
  ⟨8, 15, -1110816022205928320, 308732506541690112, 263518, 5778233, 6749115⟩,
  ⟨9, 15, -1099815565227011200, 345881075326918848, 264470, 5728281, 6686283⟩,
  ⟨10, 20, -1087561186709527296, 382673047062215680, 265554, 5677746, 6623451⟩,
  ⟨11, 20, -1074063804820261760, 419064361357463104, 266773, 5626634, 6560619⟩,
  ⟨12, 20, -1059336302321019136, 455010543141305792, 268132, 5574951, 6497787⟩,
  ⟨13, 20, -1043393679444589440, 490466742481075008, 269637, 5522703, 6434955⟩,
  ⟨14, 20, -1026253216952412288, 525387790569728512, 271292, 5469895, 6372123⟩,
  ⟨15, 30, -1007934648484138112, 559728273513204544, 273104, 5416533, 6309292⟩,
  ⟨16, 30, -988460341106423424, 593442625571073280, 275080, 5362622, 6246460⟩,
  ⟨17, 30, -967855482734162944, 626485243502460032, 277226, 5308165, 6183628⟩,
  ⟨18, 30, -946148274828781056, 658810623641906176, 279550, 5253166, 6120796⟩,
  ⟨19, 30, -923370128471630464, 690373523269252224, 282062, 5197628, 6057964⟩,
  ⟨20, 40, -899555861562105728, 721129147735808512, 284769, 5141554, 5995132⟩,
  ⟨21, 40, -874743894495603584, 751033364656711040, 287683, 5084946, 5932300⟩,
  ⟨22, 40, -848976441231365248, 780042946265807744, 290812, 5027803, 5869469⟩,
  ⟨23, 40, -822299692159981440, 808115840742226688, 294169, 4970125, 5806637⟩,
  ⟨24, 40, -794763984620300160, 835211472942858496, 297766, 4911910, 5743805⟩,
  ⟨25, 50, -766423956291943296, 861291074496143488, 301614, 4853155, 5680973⟩,
  ⟨26, 50, -737338676000267520, 886318042611730048, 305729, 4793855, 5618141⟩,
  ⟨27, 50, -707571745716115840, 910258326217983104, 310124, 4734005, 5555309⟩,
  ⟨28, 50, -677191366718656768, 933080837133971840, 314815, 4673595, 5492477⟩,
  ⟨29, 50, -646270362029291904, 954757882893586688, 319817, 4612616, 5429646⟩]

/-- The box number `k` of the table. -/
def n77_ss_tab3k (k : ℕ) : n77_ss_Box3 := n77_ss_tab363.getD k ⟨0, 0, 0, 0, 0, 0, 0⟩

lemma n77_ss_tab3k_j : ∀ k < 25, (n77_ss_tab3k k).j = 5 + k := by decide

end MockTheta.N77
