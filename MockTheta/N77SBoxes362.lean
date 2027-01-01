module

public import MockTheta.N77SSpec362
import Mathlib.Tactic

/-!
# Lists of boxes for v267 Lemma P362, and the table of the 65 boxes

`n77_ss_tboxL`: a chain of consecutive sub-boxes of `a` that covers the box `[j/den, (j+1)/den]`;
`n77_ss_tbox362_spec`: Lemma P362 on a box of the text from such a chain of checked sub-boxes;
`n77_ss_tab362`: the 65 boxes of `contours.json` (v267 §1): `j`, the case, the direction `d` as
the double of `certify_contour.py` times `2⁶⁰` (`dr + i·di`) and `η_L` times `10⁶`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Ball

/-- Consecutive sub-boxes: each ends where the next one begins. -/
def n77_ss_chain : List n77_ss_Cfg → Bool
  | [] => true
  | [_] => true
  | cf :: cf' :: rest => decide (cf.x1 = cf'.x0) && n77_ss_chain (cf' :: rest)

theorem n77_ss_chain_cover : ∀ (l : List n77_ss_Cfg) (cf : n77_ss_Cfg),
    n77_ss_chain (cf :: l) = true → ∀ t : ℝ, (cf.x0 : ℝ) ≤ t →
      t ≤ ((cf :: l).getLast (List.cons_ne_nil _ _)).x1 →
      ∃ c ∈ cf :: l, (c.x0 : ℝ) ≤ t ∧ t ≤ c.x1 := by
  intro l
  induction l with
  | nil => intro cf _ t h0 h1; exact ⟨cf, List.mem_singleton_self _, h0, h1⟩
  | cons cf' rest ih =>
    intro cf h t h0 h1
    simp only [n77_ss_chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨he, hr⟩ := h
    rw [List.getLast_cons (List.cons_ne_nil _ _)] at h1
    rcases le_total t (cf.x1 : ℝ) with h2 | h2
    · exact ⟨cf, List.mem_cons_self, h0, h2⟩
    · obtain ⟨c, hc, h3⟩ := ih cf' hr t (by rw [← he]; exact h2) h1
      exact ⟨c, List.mem_cons_of_mem _ hc, h3⟩

/-- A chain of sub-boxes that covers the box `[j/den, (j+1)/den]` of `a` (the sub-boxes are
checked separately). -/
def n77_ss_tboxL (den : ℕ) (b : n77_ss_Box) : List n77_ss_Cfg → Bool
  | [] => false
  | cf :: l => n77_ss_chain (cf :: l) && decide ((den : ℤ) * cf.x0 ≤ (b.j : ℤ) * S) &&
    decide (((b.j : ℤ) + 1) * S ≤ (den : ℤ) * ((cf :: l).getLast (List.cons_ne_nil _ _)).x1)

theorem n77_ss_tboxL_cover {den : ℕ} (hden : 0 < den) {b : n77_ss_Box} {l : List n77_ss_Cfg}
    (h : n77_ss_tboxL den b l = true) {a : ℝ} (ha0 : (b.j : ℝ) / den ≤ a)
    (ha1 : a ≤ ((b.j : ℝ) + 1) / den) :
    ∃ c ∈ l, (c.x0 : ℝ) ≤ a * S ∧ a * S ≤ c.x1 := by
  cases l with
  | nil => simp [n77_ss_tboxL] at h
  | cons cf l =>
    simp only [n77_ss_tboxL, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hb, h0⟩, h1⟩ := h
    have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
    have hd : (0 : ℝ) < den := by exact_mod_cast hden
    have h0' : (den : ℝ) * cf.x0 ≤ (b.j : ℝ) * S := by exact_mod_cast h0
    have h1' : ((b.j : ℝ) + 1) * S ≤ den * ((cf :: l).getLast (List.cons_ne_nil _ _)).x1 := by
      exact_mod_cast h1
    refine n77_ss_chain_cover l cf hb (a * S) ?_ ?_
    · rw [div_le_iff₀ hd] at ha0; nlinarith
    · rw [le_div_iff₀ hd] at ha1; nlinarith

/-- A default configuration. -/
def n77_ss_cfg0 : n77_ss_Cfg := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, [], [], 0, [], 0, [], 0, []⟩

/-- All sub-boxes of a list pass a check `f` (by index, for separate kernel checks). -/
lemma n77_ss_all_of_idx {f : n77_ss_Cfg → Bool} {l : List n77_ss_Cfg}
    (h : ∀ i < l.length, f (l.getD i n77_ss_cfg0) = true) : ∀ c ∈ l, f c = true := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have := h i hi
  rwa [List.getD_eq_getElem _ _ hi] at this

/-- **Lemma P362 on a box of the text** from a covering chain of checked sub-boxes. -/
theorem n77_ss_tbox362_spec {b : n77_ss_Box} {l : List n77_ss_Cfg}
    (h : n77_ss_tboxL 100 b l = true) (hb : ∀ c ∈ l, n77_ss_box362 b c = true) {a : ℝ}
    (ha0 : (b.j : ℝ) / 100 ≤ a) (ha1 : a ≤ ((b.j : ℝ) + 1) / 100) : n77_ss_P362 b a := by
  obtain ⟨c, hc, h0, h1⟩ := n77_ss_tboxL_cover (by norm_num) h (by exact_mod_cast ha0)
    (by exact_mod_cast ha1)
  exact n77_ss_box362_spec (hb c hc) h0 h1

/-- **The 65 boxes of `contours.json`** (v267 §1): `⟨j, case B, dr, di, η_L·10⁶⟩` with
`d = (dr + i·di)/2⁶⁰` (the double precision value of `e^{iθ}` used by `certify_contour.py`). -/
def n77_ss_tab362 : List n77_ss_Box := [
  ⟨30, true, -862217712453074304, 765381350776920576, 5366814⟩,
  ⟨31, true, -858507950252255744, 769540184226000128, 5303982⟩,
  ⟨32, true, -855121094004959232, 773301952908873472, 5241150⟩,
  ⟨33, true, -852080144456280960, 776651416794097664, 5178318⟩,
  ⟨34, true, -849407528431728000, 779573502902977792, 5115486⟩,
  ⟨35, true, -847124707390687104, 782053531360327424, 5052655⟩,
  ⟨36, true, -845251728701972736, 784077490374033408, 4989823⟩,
  ⟨37, true, -843806723765565312, 785632362312639744, 4926991⟩,
  ⟨38, true, -842805361869895040, 786706500410585856, 4864159⟩,
  ⟨39, true, -842260274417105920, 787290051965435008, 4801327⟩,
  ⟨40, true, -842180470590154624, 787375419187988992, 4738495⟩,
  ⟨41, true, -842570772154769536, 786957743271791744, 4675663⟩,
  ⟨42, true, -843431301101851520, 786035391128512512, 4612832⟩,
  ⟨43, true, -844757058223890304, 784610418211378816, 4550000⟩,
  ⟨44, true, -846537632334571648, 782688975791976576, 4737168⟩,
  ⟨45, false, -848757077595071872, 780281628014647680, 4424336⟩,
  ⟨46, false, -851393989532788352, 777403544095573376, 4361504⟩,
  ⟨47, false, -854421798658603008, 774074535017083136, 4298672⟩,
  ⟨48, false, -857809284764985728, 770318912370648832, 4235840⟩,
  ⟨49, false, -861521296583099392, 766165159295756032, 4173009⟩,
  ⟨50, false, -865519642817591552, 761645418604894208, 4110177⟩,
  ⟨51, false, -869764104368141440, 756794819312077952, 4047345⟩,
  ⟨52, false, -874213506321709440, 751650677608700416, 3984513⟩,
  ⟨53, false, -878826783848700544, 746251619613026560, 3921681⟩,
  ⟨54, false, -883563979079882112, 740636679254708224, 3858849⟩,
  ⟨55, false, -888387115692640000, 734844424661593088, 3796017⟩,
  ⟨56, false, -893260912495884288, 728912160683258240, 3733186⟩,
  ⟨57, false, -898153314316264704, 722875244954220800, 3670354⟩,
  ⟨58, false, -903035835406183808, 716766542018509312, 3607522⟩,
  ⟨59, false, -907883725283726848, 710616026521959552, 3544690⟩,
  ⟨60, false, -912675977982201600, 704450534103813248, 3481858⟩,
  ⟨61, false, -917395212572600192, 698293648642023424, 3419026⟩,
  ⟨62, false, -922027455697264512, 692165707562390528, 3356194⟩,
  ⟨63, false, -926561856397397632, 686083903071864960, 3293363⟩,
  ⟨64, false, -930990360663731584, 680062456055420544, 3230531⟩,
  ⟨65, false, -935307368852130944, 674112840373048832, 3167699⟩,
  ⟨66, false, -939509394224726912, 668244037720055296, 3104867⟩,
  ⟨67, false, -943594736041552256, 662462806427341440, 3042035⟩,
  ⟨68, false, -947563176258603392, 656773951054411648, 2979203⟩,
  ⟨69, false, -951415705212386176, 651180582987648512, 2916372⟩,
  ⟨70, false, -955154278764279936, 645684365261544832, 2853540⟩,
  ⟨71, false, -958781607213649152, 640285737349917568, 2790708⟩,
  ⟨72, false, -962300974779569152, 634984117693668736, 2727876⟩,
  ⟨73, false, -965716087483220224, 629778083265063424, 2665044⟩,
  ⟨74, false, -969030946717775360, 624665526572555264, 2602212⟩,
  ⟨75, false, -972249745560541184, 619643791256217472, 2539380⟩,
  ⟨76, false, -975376784869830656, 614709787885232896, 2476549⟩,
  ⟨77, false, -978416406341363968, 609860091813660928, 2413717⟩,
  ⟨78, false, -981372939918355968, 605091025037488768, 2350885⟩,
  ⟨79, false, -984250663213652608, 600398723972995200, 2288053⟩,
  ⟨80, false, -987053770881828352, 595779194981562624, 2225221⟩,
  ⟨81, false, -989786352154495360, 591228359327944576, 2162389⟩,
  ⟨82, false, -992452375011074048, 586742089098604032, 2099557⟩,
  ⟨83, false, -995055675693198208, 582316235438845312, 2036726⟩,
  ⟨84, false, -997599952480828160, 577946650301881472, 1973894⟩,
  ⟨85, false, -1000088762831442816, 573629202746155648, 1911062⟩,
  ⟨86, false, -1002525523141512832, 569359790672604352, 1848230⟩,
  ⟨87, false, -1004913510523691136, 565134348763077056, 1785398⟩,
  ⟨88, false, -1007255866106227200, 560948853265170752, 1722566⟩,
  ⟨89, false, -1009555599455541376, 556799324167045248, 1659734⟩,
  ⟨90, false, -1011815593801142144, 552681825217509632, 1596903⟩,
  ⟨91, false, -1014038611806459904, 548592462170729664, 1534071⟩,
  ⟨92, false, -1016227301681816576, 544527379570035904, 1471239⟩,
  ⟨93, false, -1018384203478471936, 540482756330332992, 1408407⟩,
  ⟨94, false, -1020511755437105408, 536454800332323904, 1345575⟩]

/-- The `k`-th box of the table. -/
def n77_ss_tabk (k : ℕ) : n77_ss_Box := n77_ss_tab362.getD k ⟨0, false, 0, 0, 0⟩

lemma n77_ss_tabk_j : ∀ k < 65, (n77_ss_tabk k).j = 30 + k := by decide

end MockTheta.N77
