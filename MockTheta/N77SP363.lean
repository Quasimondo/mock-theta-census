module

public import MockTheta.N77SC363All
import Mathlib.Tactic

/-!
# v268 Lemma P363 for the contour of the text

`n77_ss_lemP363`: Lemma P363 of v268 for `a ∈ [0.05, 0.30]` and the text's contour `C_a` of seven
straight pieces, with the numbers of `contours2.json` (25 boxes of width `0.01`). The certificate:
kernel-checked sub-boxes (`MockTheta.N77SC363AA`–`N77SC363BF`, combined in `N77SC363All`) through
`n77_ss_box363_spec`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Ball

/-- The box of `contours2.json` used for `a`: `[j/100, (j+1)/100]` with `j = ⌊100a⌋` (`j = 29` at
`a = 0.30`). -/
def n77_ss_boxOf3 (a : ℝ) : n77_ss_Box3 := n77_ss_tab3k (min (⌊100 * a⌋₊ - 5) 24)

lemma n77_ss_certs3 : ∀ k < 25, ∃ l, n77_ss_tboxL3 (n77_ss_tab3k k) l = true ∧
    ∀ c ∈ l, n77_ss_box363 (n77_ss_tab3k k) c = true := by
  intro k hk
  interval_cases k
  exacts [
    ⟨_, n77_ss_c363_0⟩,
    ⟨_, n77_ss_c363_1⟩,
    ⟨_, n77_ss_c363_2⟩,
    ⟨_, n77_ss_c363_3⟩,
    ⟨_, n77_ss_c363_4⟩,
    ⟨_, n77_ss_c363_5⟩,
    ⟨_, n77_ss_c363_6⟩,
    ⟨_, n77_ss_c363_7⟩,
    ⟨_, n77_ss_c363_8⟩,
    ⟨_, n77_ss_c363_9⟩,
    ⟨_, n77_ss_c363_10⟩,
    ⟨_, n77_ss_c363_11⟩,
    ⟨_, n77_ss_c363_12⟩,
    ⟨_, n77_ss_c363_13⟩,
    ⟨_, n77_ss_c363_14⟩,
    ⟨_, n77_ss_c363_15⟩,
    ⟨_, n77_ss_c363_16⟩,
    ⟨_, n77_ss_c363_17⟩,
    ⟨_, n77_ss_c363_18⟩,
    ⟨_, n77_ss_c363_19⟩,
    ⟨_, n77_ss_c363_20⟩,
    ⟨_, n77_ss_c363_21⟩,
    ⟨_, n77_ss_c363_22⟩,
    ⟨_, n77_ss_c363_23⟩,
    ⟨_, n77_ss_c363_24⟩]

/-- **Lemma P363** of v268. For every `a ∈ [0.05, 0.30]`, with `ε = ε_m` the wedge angle of its
step, `w₀ = log W(a)`, `D(w) = V(w; a) − V(w₀; a)` (principal dilogarithm) and `C_a` the contour of
the text: (i) `Im D(w) ≥ 0.02·min(|w − w₀|², |w − w₀|)` and `Re D(w) ≤ 0` on `C_a`; (ii)
`0 ≤ Im w ≤ η_L < 3π − 0.1` on `C_a`, every point with `Im w ≥ π` has `Re(e^{−iε}(w − iπ)) ≤ 0`
and `Re w < 0`, and `π − Im w₀ > 0.08`; (iii) `w₀` is an interior point of the core.

Scope: `C_a` (`n77_ss_onC3`) is, for the box `[j/100, (j+1)/100]` of `contours2.json` that
contains `a` (`n77_ss_boxOf3`, the lower box at a common end): the left ray `r + i·η_L`,
`r ≤ Re U`; the ray of zeros `iπ + u·e` (`e = i·e^{iε}`) from `U` (at the height `η_L`) down to
`Y = iπ + 0.15·e`; the segments `Y → X` and `X → M(a)`; the core `w₀ + s·d`, `−1/4 ≤ s ≤ s₂`; the
segment `K(a) → R`; the real axis from `R`. `X` and `d` are the double precision numbers used by
`certify_contour2.py` (`X` the double of `iπ + 0.04·e^{i·190°}`, `d` the double of the direction
from `w₀(a_mid)` to `X`); `s₂`, `R`, `η_L` are the decimals of `contours2.json`.
[formalises: v268 Lemma P363] -/
theorem n77_ss_lemP363 : ∀ a ∈ Icc (0.05 : ℝ) 0.30, n77_ss_P363 (n77_ss_boxOf3 a) a := by
  intro a ⟨ha0, ha1⟩
  set n := ⌊100 * a⌋₊ with hn
  have h100 : (0 : ℝ) ≤ 100 * a := by linarith
  have hn1 : (n : ℝ) ≤ 100 * a := Nat.floor_le h100
  have hn2 : 100 * a < n + 1 := Nat.lt_floor_add_one _
  have hn30 : 5 ≤ n := Nat.le_floor (by norm_num at ha0 ⊢; linarith)
  have hn95 : n ≤ 30 := by
    have : (n : ℝ) ≤ 30 := by norm_num at ha1; linarith
    exact_mod_cast this
  have hk : min (n - 5) 24 < 25 := by omega
  obtain ⟨l, hl, hb⟩ := n77_ss_certs3 _ hk
  refine n77_ss_tbox363_spec hl hb ?_ ?_ <;> rw [n77_ss_tab3k_j _ hk]
  · rcases le_or_gt (n - 5) 24 with h | h
    · rw [min_eq_left h]
      have : ((5 + (n - 5) : ℕ) : ℝ) = n := by rw [Nat.add_sub_cancel' hn30]
      rw [this]; linarith
    · have hn' : (30 : ℝ) ≤ n := by exact_mod_cast (show 30 ≤ n by omega)
      rw [min_eq_right h.le]; norm_num; linarith
  · rcases le_or_gt (n - 5) 24 with h | h
    · rw [min_eq_left h]
      have : ((5 + (n - 5) : ℕ) : ℝ) = n := by rw [Nat.add_sub_cancel' hn30]
      rw [this]; linarith
    · rw [min_eq_right h.le]; norm_num at ha1 ⊢; linarith

end MockTheta.N77
