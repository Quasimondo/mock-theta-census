module

public import MockTheta.N77SC362A
public import MockTheta.N77SC362B
public import MockTheta.N77SC362C
public import MockTheta.N77SC362D
public import MockTheta.N77SC362E
public import MockTheta.N77SC362F
public import MockTheta.N77SC362G
public import MockTheta.N77SC362H
public import MockTheta.N77SC362I
public import MockTheta.N77SC362J
public import MockTheta.N77SC362K
public import MockTheta.N77SC362L
public import MockTheta.N77SC362M
public import MockTheta.N77SC362N
public import MockTheta.N77SC362O
public import MockTheta.N77SC362P
public import MockTheta.N77SC362Q
public import MockTheta.N77SC362R
public import MockTheta.N77SC362S
public import MockTheta.N77SC362T
import Mathlib.Tactic

/-!
# v267 Lemma P362 for the contour of the text

`n77_ss_lemP362`: Lemma P362 of v267 for the text's contour `C_a` (left ray at the height `η_L`,
in case B a piece of the ray of zeros, the line `w₀ + s·d`, the real axis), with the direction `d`,
the height `η_L` and the case of `contours.json` for each of the 65 boxes. The certificate:
472 sub-boxes of `a`, each kernel-checked ball arithmetic (`MockTheta.N77SC362A`–`T`), through
`n77_ss_box362_spec` (`MockTheta.N77SSpec362`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Ball

/-- The box of the text used for `a`: `[j/100, (j+1)/100]` with `j = ⌊100a⌋` (`j = 94` at
`a = 0.95`). -/
def n77_ss_boxOf (a : ℝ) : n77_ss_Box := n77_ss_tabk (min (⌊100 * a⌋₊ - 30) 64)

lemma n77_ss_certs : ∀ k < 65, ∃ l, n77_ss_tboxL 100 (n77_ss_tabk k) l = true ∧
    ∀ c ∈ l, n77_ss_box362 (n77_ss_tabk k) c = true := by
  intro k hk
  interval_cases k
  exacts [
    ⟨_, n77_ss_c362_0⟩,
    ⟨_, n77_ss_c362_1⟩,
    ⟨_, n77_ss_c362_2⟩,
    ⟨_, n77_ss_c362_3⟩,
    ⟨_, n77_ss_c362_4⟩,
    ⟨_, n77_ss_c362_5⟩,
    ⟨_, n77_ss_c362_6⟩,
    ⟨_, n77_ss_c362_7⟩,
    ⟨_, n77_ss_c362_8⟩,
    ⟨_, n77_ss_c362_9⟩,
    ⟨_, n77_ss_c362_10⟩,
    ⟨_, n77_ss_c362_11⟩,
    ⟨_, n77_ss_c362_12⟩,
    ⟨_, n77_ss_c362_13⟩,
    ⟨_, n77_ss_c362_14⟩,
    ⟨_, n77_ss_c362_15⟩,
    ⟨_, n77_ss_c362_16⟩,
    ⟨_, n77_ss_c362_17⟩,
    ⟨_, n77_ss_c362_18⟩,
    ⟨_, n77_ss_c362_19⟩,
    ⟨_, n77_ss_c362_20⟩,
    ⟨_, n77_ss_c362_21⟩,
    ⟨_, n77_ss_c362_22⟩,
    ⟨_, n77_ss_c362_23⟩,
    ⟨_, n77_ss_c362_24⟩,
    ⟨_, n77_ss_c362_25⟩,
    ⟨_, n77_ss_c362_26⟩,
    ⟨_, n77_ss_c362_27⟩,
    ⟨_, n77_ss_c362_28⟩,
    ⟨_, n77_ss_c362_29⟩,
    ⟨_, n77_ss_c362_30⟩,
    ⟨_, n77_ss_c362_31⟩,
    ⟨_, n77_ss_c362_32⟩,
    ⟨_, n77_ss_c362_33⟩,
    ⟨_, n77_ss_c362_34⟩,
    ⟨_, n77_ss_c362_35⟩,
    ⟨_, n77_ss_c362_36⟩,
    ⟨_, n77_ss_c362_37⟩,
    ⟨_, n77_ss_c362_38⟩,
    ⟨_, n77_ss_c362_39⟩,
    ⟨_, n77_ss_c362_40⟩,
    ⟨_, n77_ss_c362_41⟩,
    ⟨_, n77_ss_c362_42⟩,
    ⟨_, n77_ss_c362_43⟩,
    ⟨_, n77_ss_c362_44⟩,
    ⟨_, n77_ss_c362_45⟩,
    ⟨_, n77_ss_c362_46⟩,
    ⟨_, n77_ss_c362_47⟩,
    ⟨_, n77_ss_c362_48⟩,
    ⟨_, n77_ss_c362_49⟩,
    ⟨_, n77_ss_c362_50⟩,
    ⟨_, n77_ss_c362_51⟩,
    ⟨_, n77_ss_c362_52⟩,
    ⟨_, n77_ss_c362_53⟩,
    ⟨_, n77_ss_c362_54⟩,
    ⟨_, n77_ss_c362_55⟩,
    ⟨_, n77_ss_c362_56⟩,
    ⟨_, n77_ss_c362_57⟩,
    ⟨_, n77_ss_c362_58⟩,
    ⟨_, n77_ss_c362_59⟩,
    ⟨_, n77_ss_c362_60⟩,
    ⟨_, n77_ss_c362_61⟩,
    ⟨_, n77_ss_c362_62⟩,
    ⟨_, n77_ss_c362_63⟩,
    ⟨_, n77_ss_c362_64⟩]

/-- **Lemma P362** of v267. For every `a ∈ [0.30, 0.95]`, with `w₀ = log W(a)`,
`D(w) = V(w; a) − V(w₀; a)` (principal value of `Li₂(−e^w)`), `e = i·e^{iπ/3}`,
`λ(w) = Re(e^{−iπ/3}(w − iπ))` and `C_a` the contour of the text for the box of `a`:
(i) `Im D(w) ≥ 0.05·min(|w − w₀|², |w − w₀|)` and `Re D(w) ≤ 0` on `C_a`; (ii) `0 ≤ Im w ≤ η_L`
on `C_a`, `η_L < 3π − 0.1`, `λ(w) ≤ 0` where `Im w > π`, `Im w < π` where `Re w > 0`, and
`π − Im w₀ > 1/2`; (iii) `w₀` is an interior point of the line, `s_R ≤ −0.45` and `s_T ≥ 0.45`.

Scope: `C_a` (`n77_ss_onC`) is, for the box `[j/100, (j+1)/100]` of `a` (`n77_ss_boxOf`, the
lower box at a common end): the ray `r + i·η_L`, `r ≤` the corner; in case B the segment of
`iπ + u·e` from the height `η_L` down to the line; the segment of `w₀ + s·d` from there (case B)
or from the height `η_L` (case A) down to the real axis; the real axis to the right. `η_L` is the
decimal of `contours.json`, and `d` is the double precision value of `e^{iθ}` used by
`certify_contour.py` (`|d − e^{iθ}| ≤ 2⁻⁵²`; the line is the one in the direction `arg d`, and
`s` in (iii) is the parameter of `w₀ + s·d`).
[formalises: v267 Lemma P362] -/
theorem n77_ss_lemP362 : ∀ a ∈ Icc (0.30 : ℝ) 0.95, n77_ss_P362 (n77_ss_boxOf a) a := by
  intro a ⟨ha0, ha1⟩
  set n := ⌊100 * a⌋₊ with hn
  have h100 : (0 : ℝ) ≤ 100 * a := by linarith
  have hn1 : (n : ℝ) ≤ 100 * a := Nat.floor_le h100
  have hn2 : 100 * a < n + 1 := Nat.lt_floor_add_one _
  have hn30 : 30 ≤ n := Nat.le_floor (by norm_num at ha0 ⊢; linarith)
  have hn95 : n ≤ 95 := by
    have : (n : ℝ) ≤ 95 := by norm_num at ha1; linarith
    exact_mod_cast this
  have hk : min (n - 30) 64 < 65 := by omega
  obtain ⟨l, hl, hb⟩ := n77_ss_certs _ hk
  refine n77_ss_tbox362_spec hl hb ?_ ?_ <;> rw [n77_ss_tabk_j _ hk]
  · rcases le_or_gt (n - 30) 64 with h | h
    · rw [min_eq_left h]
      have : ((30 + (n - 30) : ℕ) : ℝ) = n := by congr 1; omega
      rw [this]; linarith
    · have hn' : (95 : ℝ) ≤ n := by exact_mod_cast (show 95 ≤ n by omega)
      rw [min_eq_right h.le]; norm_num; linarith
  · rcases le_or_gt (n - 30) 64 with h | h
    · rw [min_eq_left h]
      have : ((30 + (n - 30) : ℕ) : ℝ) = n := by congr 1; omega
      rw [this]; linarith
    · rw [min_eq_right h.le]; norm_num at ha1 ⊢; linarith

end MockTheta.N77
