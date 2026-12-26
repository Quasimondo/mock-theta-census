module

public import MockTheta.N77SCHAll
import Mathlib.Tactic

/-!
# v269 Lemma P364 (c): the contour of v267 for `0.95 ≤ a ≤ 0.99`

`n77_ss_lemP364c`: the statements of Lemma P362 for `a ∈ [0.95, 0.99]`, with `|s| ≥ 0.09` in
(iii), for the contour of v267 with the directions `d` and heights `η_L` of `high.json` (16 boxes
of width `0.0025`, all of case A). The certificate: kernel-checked sub-boxes
(`MockTheta.N77SCHAA`–`N77SCHAC`, combined in `N77SCHAll`) through `n77_ss_boxG_spec`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Ball

/-- The box of `high.json` used for `a`: `[j/400, (j+1)/400]` with `j = ⌊400a⌋` (`j = 395` at
`a = 0.99`). -/
def n77_ss_boxOfH (a : ℝ) : n77_ss_Box := n77_ss_tabHk (min (⌊400 * a⌋₊ - 380) 15)

lemma n77_ss_certsH : ∀ k < 16, ∃ l, n77_ss_tboxL 400 (n77_ss_tabHk k) l = true ∧
    ∀ c ∈ l, n77_ss_boxG (9 / 100) (n77_ss_tabHk k) c = true := by
  intro k hk
  interval_cases k
  exacts [
    ⟨_, n77_ss_cH_0⟩,
    ⟨_, n77_ss_cH_1⟩,
    ⟨_, n77_ss_cH_2⟩,
    ⟨_, n77_ss_cH_3⟩,
    ⟨_, n77_ss_cH_4⟩,
    ⟨_, n77_ss_cH_5⟩,
    ⟨_, n77_ss_cH_6⟩,
    ⟨_, n77_ss_cH_7⟩,
    ⟨_, n77_ss_cH_8⟩,
    ⟨_, n77_ss_cH_9⟩,
    ⟨_, n77_ss_cH_10⟩,
    ⟨_, n77_ss_cH_11⟩,
    ⟨_, n77_ss_cH_12⟩,
    ⟨_, n77_ss_cH_13⟩,
    ⟨_, n77_ss_cH_14⟩,
    ⟨_, n77_ss_cH_15⟩]

/-- **Lemma P364 (c)** of v269. For every `a ∈ [0.95, 0.99]` the statements of Lemma P362 hold
for the contour `C_a` of v267 (`n77_ss_onC`), with `|s| ≥ 0.09` in (iii): (i)
`Im D(w) ≥ 0.05·min(|w − w₀|², |w − w₀|)` and `Re D(w) ≤ 0` on `C_a`; (ii) `0 ≤ Im w ≤ η_L` on
`C_a`, `η_L < 3π − 0.1`, `λ(w) ≤ 0` where `Im w > π`, `Im w < π` where `Re w > 0`, and
`π − Im w₀ > 1/2`; (iii) `s_R ≤ −0.09` and `s_T ≥ 0.09`.

Scope: `C_a` is the contour of v267 for the box `[j/400, (j+1)/400]` of `high.json` that contains
`a` (`n77_ss_boxOfH`, the lower box at a common end), all boxes of case A; `η_L` is the decimal of
`high.json`, and `d` is the double precision value of `e^{iθ}` used by `certify_high.py`
(through `certify_contour.py`; `|d − e^{iθ}| ≤ 2⁻⁵²`, the line is the one in the direction
`arg d`, and `s` in (iii) is the parameter of `w₀ + s·d`).
[formalises: v269 Lemma P364 (c)] -/
theorem n77_ss_lemP364c : ∀ a ∈ Icc (0.95 : ℝ) 0.99,
    n77_ss_P362G (9 / 100 : ℚ) (n77_ss_boxOfH a) a := by
  intro a ⟨ha0, ha1⟩
  set n := ⌊400 * a⌋₊ with hn
  have h400 : (0 : ℝ) ≤ 400 * a := by linarith
  have hn1 : (n : ℝ) ≤ 400 * a := Nat.floor_le h400
  have hn2 : 400 * a < n + 1 := Nat.lt_floor_add_one _
  have hn30 : 380 ≤ n := Nat.le_floor (by norm_num at ha0 ⊢; linarith)
  have hn95 : n ≤ 396 := by
    have : (n : ℝ) ≤ 396 := by norm_num at ha1; linarith
    exact_mod_cast this
  have hk : min (n - 380) 15 < 16 := by omega
  obtain ⟨l, hl, hb⟩ := n77_ss_certsH _ hk
  refine n77_ss_tboxG_spec (by norm_num) hl hb ?_ ?_ <;> rw [n77_ss_tabHk_j _ hk] <;>
    simp only [Nat.cast_ofNat]
  · rcases le_or_gt (n - 380) 15 with h | h
    · rw [min_eq_left h]
      have : ((380 + (n - 380) : ℕ) : ℝ) = n := by rw [Nat.add_sub_cancel' hn30]
      rw [this]; linarith
    · have hn' : (396 : ℝ) ≤ n := by exact_mod_cast (show 396 ≤ n by omega)
      rw [min_eq_right h.le]; norm_num; linarith
  · rcases le_or_gt (n - 380) 15 with h | h
    · rw [min_eq_left h]
      have : ((380 + (n - 380) : ℕ) : ℝ) = n := by rw [Nat.add_sub_cancel' hn30]
      rw [this]; linarith
    · rw [min_eq_right h.le]; norm_num at ha1 ⊢; linarith

end MockTheta.N77
