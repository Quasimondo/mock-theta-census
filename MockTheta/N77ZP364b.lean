module

public import MockTheta.N77ZCWAll
public import MockTheta.N76DP364
public import MockTheta.N77SP364c
import Mathlib.Tactic

/-!
# v269 Lemma P364 (b): the window contours

`n77_zz_lemP364b`: for `a ∈ [0.05, 0.30]` and each window `[ε′, ε″] = [15°, 30°]`, `[30°, 60°]`,
both inequalities `Im(e^{−iε′}D) ≥ 0.05·min(d², d)` and `Im(e^{−iε″}D) ≥ 0.05·min(d², d)` hold on
the contour of v268 §1 with the ray of zeros of the angle `ε″`, together with the geometric facts
of Lemma P363 (ii) for `ε_m = ε″`. The certificate: kernel-checked sub-boxes
(`MockTheta.N77ZCWAA`–`N77ZCWBQ`, combined in `N77ZCWAll`) through `n77_zz_boxW_spec`.
`n77_zz_lemP364`: the whole lemma, from (a) (`N76.n76_lemmaP364a`), (b) and (c)
(`n77_ss_lemP364c`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Ball

lemma n77_zz_certsW : ∀ k < 50, ∃ l, n77_zz_tboxW (n77_zz_tabWk k) l = true ∧
    ∀ c ∈ l, n77_zz_boxWk (n77_zz_tabWk k) c = true := by
  intro k hk
  interval_cases k
  exacts [
    ⟨_, n77_zz_cW_0⟩,
    ⟨_, n77_zz_cW_1⟩,
    ⟨_, n77_zz_cW_2⟩,
    ⟨_, n77_zz_cW_3⟩,
    ⟨_, n77_zz_cW_4⟩,
    ⟨_, n77_zz_cW_5⟩,
    ⟨_, n77_zz_cW_6⟩,
    ⟨_, n77_zz_cW_7⟩,
    ⟨_, n77_zz_cW_8⟩,
    ⟨_, n77_zz_cW_9⟩,
    ⟨_, n77_zz_cW_10⟩,
    ⟨_, n77_zz_cW_11⟩,
    ⟨_, n77_zz_cW_12⟩,
    ⟨_, n77_zz_cW_13⟩,
    ⟨_, n77_zz_cW_14⟩,
    ⟨_, n77_zz_cW_15⟩,
    ⟨_, n77_zz_cW_16⟩,
    ⟨_, n77_zz_cW_17⟩,
    ⟨_, n77_zz_cW_18⟩,
    ⟨_, n77_zz_cW_19⟩,
    ⟨_, n77_zz_cW_20⟩,
    ⟨_, n77_zz_cW_21⟩,
    ⟨_, n77_zz_cW_22⟩,
    ⟨_, n77_zz_cW_23⟩,
    ⟨_, n77_zz_cW_24⟩,
    ⟨_, n77_zz_cW_25⟩,
    ⟨_, n77_zz_cW_26⟩,
    ⟨_, n77_zz_cW_27⟩,
    ⟨_, n77_zz_cW_28⟩,
    ⟨_, n77_zz_cW_29⟩,
    ⟨_, n77_zz_cW_30⟩,
    ⟨_, n77_zz_cW_31⟩,
    ⟨_, n77_zz_cW_32⟩,
    ⟨_, n77_zz_cW_33⟩,
    ⟨_, n77_zz_cW_34⟩,
    ⟨_, n77_zz_cW_35⟩,
    ⟨_, n77_zz_cW_36⟩,
    ⟨_, n77_zz_cW_37⟩,
    ⟨_, n77_zz_cW_38⟩,
    ⟨_, n77_zz_cW_39⟩,
    ⟨_, n77_zz_cW_40⟩,
    ⟨_, n77_zz_cW_41⟩,
    ⟨_, n77_zz_cW_42⟩,
    ⟨_, n77_zz_cW_43⟩,
    ⟨_, n77_zz_cW_44⟩,
    ⟨_, n77_zz_cW_45⟩,
    ⟨_, n77_zz_cW_46⟩,
    ⟨_, n77_zz_cW_47⟩,
    ⟨_, n77_zz_cW_48⟩,
    ⟨_, n77_zz_cW_49⟩]

/-- The box of the window `i` (`0`: `[15°, 30°]`, `1`: `[30°, 60°]`) used for `a`: the box
`[j/100, (j+1)/100]` of `contours2.json` with `j = ⌊100a⌋` (`j = 29` at `a = 0.30`), with the ray of
zeros of the angle `ε″`. -/
def n77_zz_boxOfW (i : ℕ) (a : ℝ) : ℕ × n77_ss_Box3 :=
  n77_zz_tabWk (min (⌊100 * a⌋₊ - 5) 24 + 25 * i)

/-- The windows: `ε′ = 15°`, `ε″ = 30°` and `ε′ = 30°`, `ε″ = 60°`; apart from the angle the
contours are those of Lemma P363 (`n77_ss_boxOf3`, i.e. `n77_ss_tab3k`). -/
lemma n77_zz_boxOfW_eq (a : ℝ) :
    (n77_zz_boxOfW 0 a).1 = 15 ∧ (n77_zz_boxOfW 0 a).2.ep = 30 ∧
    (n77_zz_boxOfW 1 a).1 = 30 ∧ (n77_zz_boxOfW 1 a).2.ep = 60 ∧
    ∀ i < 2, (n77_zz_boxOfW i a).2.j = (n77_ss_tab3k (min (⌊100 * a⌋₊ - 5) 24)).j ∧
      (n77_zz_boxOfW i a).2.dr = (n77_ss_tab3k (min (⌊100 * a⌋₊ - 5) 24)).dr ∧
      (n77_zz_boxOfW i a).2.di = (n77_ss_tab3k (min (⌊100 * a⌋₊ - 5) 24)).di ∧
      (n77_zz_boxOfW i a).2.s2 = (n77_ss_tab3k (min (⌊100 * a⌋₊ - 5) 24)).s2 ∧
      (n77_zz_boxOfW i a).2.R = (n77_ss_tab3k (min (⌊100 * a⌋₊ - 5) 24)).R ∧
      (n77_zz_boxOfW i a).2.eta = (n77_ss_tab3k (min (⌊100 * a⌋₊ - 5) 24)).eta := by
  have hk : min (⌊100 * a⌋₊ - 5) 24 < 25 := by omega
  obtain ⟨e1, e2, e3, e4⟩ := n77_zz_tabWk_e _ hk
  refine ⟨by simpa [n77_zz_boxOfW] using e1, by simpa [n77_zz_boxOfW] using e2, e3, e4,
    fun i hi ↦ ?_⟩
  have hk' : min (⌊100 * a⌋₊ - 5) 24 + 25 * i < 50 := by omega
  have h := n77_zz_tabWk_363 _ hk'
  have hm : (min (⌊100 * a⌋₊ - 5) 24 + 25 * i) % 25 = min (⌊100 * a⌋₊ - 5) 24 := by omega
  rw [hm] at h
  exact h

lemma n77_zz_lemP364b_i (i : ℕ) (hi : i < 2) : ∀ a ∈ Icc (0.05 : ℝ) 0.30,
    n77_zz_P364b (n77_zz_boxOfW i a).1 (n77_zz_boxOfW i a).2 a := by
  intro a ⟨ha0, ha1⟩
  set n := ⌊100 * a⌋₊ with hn
  have h100 : (0 : ℝ) ≤ 100 * a := by linarith
  have hn1 : (n : ℝ) ≤ 100 * a := Nat.floor_le h100
  have hn2 : 100 * a < n + 1 := Nat.lt_floor_add_one _
  have hn30 : 5 ≤ n := Nat.le_floor (by norm_num at ha0 ⊢; linarith)
  have hk : min (n - 5) 24 + 25 * i < 50 := by omega
  obtain ⟨l, hl, hb⟩ := n77_zz_certsW _ hk
  have hj : (n77_zz_tabWk (min (n - 5) 24 + 25 * i)).2.j = 5 + min (n - 5) 24 := by
    rw [n77_zz_tabWk_j _ hk]; congr 1; omega
  refine n77_zz_tboxW_spec hl hb ?_ ?_ <;> rw [hj]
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

/-- **Lemma P364 (b)** of v269. For every `a ∈ [0.05, 0.30]` and each window `[ε′, ε″]`,
`[15°, 30°]` (`i = 0`) and `[30°, 60°]` (`i = 1`), with `w₀ = log W(a)`, `D(w) = V(w; a) − V(w₀; a)`
and `C_a` the contour of v268 §1 with `e = i·e^{iε″}`: (i) `Im(e^{−iε′}D(w)) ≥ 0.05·min(d², d)` and
`Im(e^{−iε″}D(w)) ≥ 0.05·min(d², d)` on `C_a`, `d = |w − w₀|`; (ii) the geometric facts of Lemma
P363 (ii) with `ε_m = ε″`: `0 ≤ Im w ≤ η_L < 3π − 0.1` on `C_a`, every point with `Im w ≥ π` has
`Re(e^{−iε″}(w − iπ)) ≤ 0` and `Re w < 0`, and `π − Im w₀ > 0.08`; and `0 < s₂`.

Scope: `C_a` (`n77_ss_onC3`) is, for the box `[j/100, (j+1)/100]` that contains `a`
(`n77_zz_boxOfW`, the lower box at a common end): the left ray `r + i·η_L`, `r ≤ Re U`; the ray of
zeros `iπ + u·e` from `U` (at the height `η_L`) down to `Y = iπ + 0.15·e`; `Y → X`, `X → M(a)`;
the core `w₀ + s·d`, `−1/4 ≤ s ≤ s₂`; `K(a) → R`; the real axis from `R`. `X` and `d` are the
double precision numbers of `certify_contour2.py` (`d` the direction from `w₀(a_mid)` to `X`);
`s₂` (half the distance to `X`), `R`, `η_L` are the decimals of `contours2.json`, as in v268 §1 (the
text's version; `windows.json` caps `s₂` at `0.3` for `a ≥ 0.25`, stress test 23b).
[formalises: v269 Lemma P364 (b)] -/
theorem n77_zz_lemP364b : ∀ a ∈ Icc (0.05 : ℝ) 0.30,
    (n77_zz_boxOfW 0 a).1 = 15 ∧ (n77_zz_boxOfW 0 a).2.ep = 30 ∧
    (n77_zz_boxOfW 1 a).1 = 30 ∧ (n77_zz_boxOfW 1 a).2.ep = 60 ∧
    n77_zz_P364b 15 (n77_zz_boxOfW 0 a).2 a ∧ n77_zz_P364b 30 (n77_zz_boxOfW 1 a).2 a := by
  intro a ha
  obtain ⟨e1, e2, e3, e4, -⟩ := n77_zz_boxOfW_eq a
  have h0 := n77_zz_lemP364b_i 0 (by norm_num) a ha
  have h1 := n77_zz_lemP364b_i 1 (by norm_num) a ha
  rw [e1] at h0
  rw [e3] at h1
  exact ⟨e1, e2, e3, e4, h0, h1⟩

/-- **Lemma P364** of v269, all three parts: (a) the window lemma (`N76.n76_lemmaP364a`); (b) the
window contours for `a ∈ [0.05, 0.30]` (`n77_zz_lemP364b`); (c) Lemma P362 with `|s| ≥ 0.09` for
`a ∈ [0.95, 0.99]` (`n77_ss_lemP364c`).

Scope: as in the three parts (`c = 0.05`, `m = min(d², d)`; the contours and their decimals as
described in `n77_zz_lemP364b` and `n77_ss_lemP364c`).
[formalises: v269 Lemma P364] -/
theorem n77_zz_lemP364 :
    (∀ (D : ℂ) (c m ε₁ ε₂ : ℝ), 0 ≤ c → 0 ≤ m → 0 ≤ ε₁ → ε₁ < ε₂ → ε₂ ≤ π / 2 →
      c * m ≤ (cexp (-((ε₁ : ℂ) * I)) * D).im → c * m ≤ (cexp (-((ε₂ : ℂ) * I)) * D).im →
      ∀ ε : ℝ, ε₁ ≤ ε → ε ≤ ε₂ → (I * cexp (-((ε : ℂ) * I)) * D).re ≤ -(c * m)) ∧
    (∀ a ∈ Icc (0.05 : ℝ) 0.30,
      (n77_zz_boxOfW 0 a).1 = 15 ∧ (n77_zz_boxOfW 0 a).2.ep = 30 ∧
      (n77_zz_boxOfW 1 a).1 = 30 ∧ (n77_zz_boxOfW 1 a).2.ep = 60 ∧
      n77_zz_P364b 15 (n77_zz_boxOfW 0 a).2 a ∧ n77_zz_P364b 30 (n77_zz_boxOfW 1 a).2 a) ∧
    (∀ a ∈ Icc (0.95 : ℝ) 0.99, n77_ss_P362G (9 / 100 : ℚ) (n77_ss_boxOfH a) a) :=
  ⟨fun _ _ _ _ _ hc hm h0 h12 h2 hD1 hD2 _ hε1 hε2 ↦
    N76.n76_lemmaP364a hc hm h0 h12 h2 hD1 hD2 hε1 hε2, n77_zz_lemP364b, n77_ss_lemP364c⟩

end MockTheta.N77
