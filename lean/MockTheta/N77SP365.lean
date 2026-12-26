module

public import MockTheta.N77SCZAll
import Mathlib.Tactic

/-!
# v270 Lemma P365 for the contour of the text

`n77_ss_lemP365`: Lemma P365 of v270 for `a ∈ [0.95, 1]` (`z = 1` included) and the text's contour
`C_a` (left ray at the height `η_L`, the line `w₀ + s·d` down to the height `−1`, the ray `r − i`),
with the directions `d` and heights `η_L` of `z1.json` (20 boxes of width `0.0025`) and `w₀` from
the analytic branch of `W₀`. The certificate: kernel-checked sub-boxes
(`MockTheta.N77SCZAA`–`N77SCZAB`, combined in `N77SCZAll`) through `n77_ss_boxZ_spec`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Ball

/-- The box of `z1.json` used for `a`: `[j/400, (j+1)/400]` with `j = ⌊400a⌋` (`j = 399` at
`a = 1`). -/
def n77_ss_boxOfZ (a : ℝ) : n77_ss_Box := n77_ss_tabZk (min (⌊400 * a⌋₊ - 380) 19)

lemma n77_ss_certsZ : ∀ k < 20, ∃ l, n77_ss_tboxL 400 (n77_ss_tabZk k) l = true ∧
    ∀ c ∈ l, n77_ss_boxZ (n77_ss_tabZk k) c = true := by
  intro k hk
  interval_cases k
  exacts [
    ⟨_, n77_ss_cZ_0⟩,
    ⟨_, n77_ss_cZ_1⟩,
    ⟨_, n77_ss_cZ_2⟩,
    ⟨_, n77_ss_cZ_3⟩,
    ⟨_, n77_ss_cZ_4⟩,
    ⟨_, n77_ss_cZ_5⟩,
    ⟨_, n77_ss_cZ_6⟩,
    ⟨_, n77_ss_cZ_7⟩,
    ⟨_, n77_ss_cZ_8⟩,
    ⟨_, n77_ss_cZ_9⟩,
    ⟨_, n77_ss_cZ_10⟩,
    ⟨_, n77_ss_cZ_11⟩,
    ⟨_, n77_ss_cZ_12⟩,
    ⟨_, n77_ss_cZ_13⟩,
    ⟨_, n77_ss_cZ_14⟩,
    ⟨_, n77_ss_cZ_15⟩,
    ⟨_, n77_ss_cZ_16⟩,
    ⟨_, n77_ss_cZ_17⟩,
    ⟨_, n77_ss_cZ_18⟩,
    ⟨_, n77_ss_cZ_19⟩]

/-- **Lemma P365** of v270. For every `a ∈ [0.95, 1]`, with `W₀ = (−1 + (1 + 4e^{−2πia})^{1/2})/2`
(the analytic branch; `W₀(1) = 1/φ`), `w₀ = log W₀`, `D(w) = V(w; a) − V(w₀; a)` (principal value
of `Li₂(−e^w)`) and `C_a` the contour of the text for the box of `a`: (i)
`Im D(w) ≥ 0.05·min(|w − w₀|², |w − w₀|)` and `Re D(w) ≤ 0` on `C_a`; (ii) `−1 ≤ Im w ≤ η_L` on
`C_a` and `η_L < π − 1.8`; (iii) `w₀` is an interior point of the line, `s_R ≤ −2.2` and
`s_T ≥ 2.2`.

Scope: `C_a` (`n77_ss_onZ`) is, for the box `[j/400, (j+1)/400]` of `z1.json` that contains `a`
(`n77_ss_boxOfZ`, the lower box at a common end): the ray `r + i·η_L` up to the line; the line
`w₀ + s·d` from the height `η_L` down to the height `−1`; the ray `r − i` from there to `+∞`.
`η_L` is the decimal of `z1.json`, and `d` is the double precision value of `e^{iθ}` used by
`certify_z1.py` (`|d − e^{iθ}| ≤ 2⁻⁵²`; the line is the one in the direction `arg d`, and `s` in
(iii) is the parameter of `w₀ + s·d`).
[formalises: v270 Lemma P365] -/
theorem n77_ss_lemP365 : ∀ a ∈ Icc (0.95 : ℝ) 1, n77_ss_P365 (n77_ss_boxOfZ a) a := by
  intro a ⟨ha0, ha1⟩
  set n := ⌊400 * a⌋₊ with hn
  have h400 : (0 : ℝ) ≤ 400 * a := by linarith
  have hn1 : (n : ℝ) ≤ 400 * a := Nat.floor_le h400
  have hn2 : 400 * a < n + 1 := Nat.lt_floor_add_one _
  have hn30 : 380 ≤ n := Nat.le_floor (by norm_num at ha0 ⊢; linarith)
  have hn95 : n ≤ 400 := by
    have : (n : ℝ) ≤ 400 := by linarith
    exact_mod_cast this
  have hk : min (n - 380) 19 < 20 := by omega
  obtain ⟨l, hl, hb⟩ := n77_ss_certsZ _ hk
  refine n77_ss_tboxZ_spec hl hb ?_ ?_ ha0 <;> rw [n77_ss_tabZk_j _ hk]
  · rcases le_or_gt (n - 380) 19 with h | h
    · rw [min_eq_left h]
      have : ((380 + (n - 380) : ℕ) : ℝ) = n := by rw [Nat.add_sub_cancel' hn30]
      rw [this]; linarith
    · have hn' : (400 : ℝ) ≤ n := by exact_mod_cast (show 400 ≤ n by omega)
      rw [min_eq_right h.le]; norm_num; linarith
  · rcases le_or_gt (n - 380) 19 with h | h
    · rw [min_eq_left h]
      have : ((380 + (n - 380) : ℕ) : ℝ) = n := by rw [Nat.add_sub_cancel' hn30]
      rw [this]; linarith
    · rw [min_eq_right h.le]; norm_num at ha1 ⊢; linarith

end MockTheta.N77
