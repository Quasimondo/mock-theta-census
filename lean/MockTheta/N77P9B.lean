module

public import MockTheta.N49B
public import MockTheta.N77P9F
import Mathlib.Tactic

/-!
# v279 Lemma P382 (3) (i), (ii): v19 Lemma B (i), (ii) on every sector `|arg x| ≤ ε_max < 90°`

Notation of `N49B`: `Λ(w) = fadInt x w (1/2)` (so `1/Φ_b(w/(2πb)) = e^{−Λ(w)}` in the strip),
`t = −2πix`, `Li₂ = Li2c`. The proofs of `N49B` with the cone `‖x‖ ≤ 2·Re x`, `‖x‖ ≤ ¼` replaced
by `‖x‖ ≤ κ·Re x`, `2κ‖x‖ ≤ 1`, `κ ≥ 2`, and the constants `21π`, `63π`, `42π` of Lemma F by
`(10κ + 1)π`, `(30κ + 3)π`, `(20κ + 2)π` (`N77P9F`).

* `n77_p9_lemmaB_i_sector`: `|e^{−Λ(w)}| ≤ e^{(30κ+3)π}·|e^{Li₂(−e^w)/t}|` on `|Im w| ≤ π`;
* `n77_p9_lemmaB_ii_sector`: `e^{−Λ(w)} = e^{Li₂(−e^w)/t}·(1 + O(|t|))` on `|Im w| ≤ π − ε`;
* `n77_p9_lemmaP382_3i`, `n77_p9_lemmaP382_3ii` (tagged): the same on `|arg x| ≤ ε_max`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N47 MockTheta.N29 MockTheta.Z9 MockTheta.N49

/-- Lemma B (i) for `Re w ≤ 0` (Lemma F). -/
lemma n77_p9_B_left {x : ℂ} {κ : ℝ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re) {w : ℂ}
    (hre : w.re ≤ 0) (him : |w.im| ≤ π) :
    ‖cexp (-fadInt x w (1 / 2))‖ ≤
      Real.exp ((10 * κ + 1) * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ := by
  have hn : ‖-cexp w‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
  rw [n49_Li2c_eq_Li2_disc hn]
  set E := fadInt x w (1 / 2) + V210.Li2 (-cexp w) / (-2 * π * I * x)
  have hE := n77_p9_lemmaF_sector hx0 hκ hx hcone hre him
  have hE1 : ‖-E‖ ≤ (10 * κ + 1) * π := by
    rw [norm_neg]
    have : Real.exp (w.re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hk : 0 ≤ (10 * κ + 1) * π := mul_nonneg (by linarith) Real.pi_pos.le
    nlinarith [mul_le_mul_of_nonneg_left this hk]
  exact n49_norm_exp_le_of (by simp only [E]; ring) hE1

/-- Lemma B (i) for `Re w ≥ 0` in the open strip, in the form `e^{−Λ(w)} = e^{G(w)/t + E}`,
`|E| ≤ 63π` (inversion and Lemma F at `−w` and `0`). -/
lemma n77_p9_B_right_open {x : ℂ} {κ : ℝ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re)
    {w : ℂ} (hre : 0 ≤ w.re) (him : |w.im| < π) :
    ‖cexp (-fadInt x w (1 / 2))‖ ≤
      Real.exp ((30 * κ + 3) * π) * ‖cexp (n49_G w / (-2 * π * I * x))‖ := by
  have hxr := re_pos_sector hx0 hκ hcone
  have hcx := half_lt_inv_re_sector hx0 hκ hx hcone
  set t : ℂ := -2 * π * I * x
  have hinv := n49_inversion hxr hcx him
  set E1 := fadInt x (-w) (1 / 2) + V210.Li2 (-cexp (-w)) / t
  set E0 := fadInt x 0 (1 / 2) + V210.Li2 (-cexp 0) / t
  have hE1 : ‖E1‖ ≤ (10 * κ + 1) * π := by
    have h := n77_p9_lemmaF_sector hx0 hκ hx hcone (w := -w) (by simp; linarith)
      (by rw [neg_im, abs_neg]; exact him.le)
    have : Real.exp ((-w).re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by simp; linarith)
    have hk : 0 ≤ (10 * κ + 1) * π := mul_nonneg (by linarith) Real.pi_pos.le
    nlinarith [mul_le_mul_of_nonneg_left this hk]
  have hE0 : ‖E0‖ ≤ (10 * κ + 1) * π := by
    have h : ‖E0‖ ≤ (10 * κ + 1) * π * Real.exp ((0 : ℂ).re / 2) :=
      n77_p9_lemmaF_sector hx0 hκ hx hcone (by simp) (by simpa using Real.pi_pos.le)
    rwa [zero_re, zero_div, Real.exp_zero, mul_one] at h
  have hB : cexp (-fadInt x (-w) (1 / 2)) ≠ 0 := Complex.exp_ne_zero _
  have hA : cexp (-fadInt x w (1 / 2)) = cexp (-fadInt x 0 (1 / 2) + -fadInt x 0 (1 / 2) +
      -(w ^ 2 / (2 * t)) - -fadInt x (-w) (1 / 2)) := by
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, eq_div_iff hB, hinv]; ring
  rw [hA]
  refine n49_norm_exp_le_of (E := E1 - 2 * E0) ?_ ?_
  · simp only [E1, E0, n49_G, Complex.exp_zero, MockTheta.Z8.z8_Li2_neg_one]
    have hx0' : x ≠ 0 := hx0
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    simp only [t]
    field_simp
    ring
  · calc ‖E1 - 2 * E0‖ ≤ ‖E1‖ + 2 * ‖E0‖ := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Complex.norm_ofNat]
      _ ≤ (30 * κ + 3) * π := by linarith

/-- The same on the closed half-strip `Re w ≥ 0`, `|Im w| ≤ π` (continuity in `w`). -/
lemma n77_p9_B_right {x : ℂ} {κ : ℝ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re)
    {w : ℂ} (hre : 0 ≤ w.re) (him : |w.im| ≤ π) :
    ‖cexp (-fadInt x w (1 / 2))‖ ≤
      Real.exp ((30 * κ + 3) * π) * ‖cexp (n49_G w / (-2 * π * I * x))‖ := by
  rcases him.lt_or_eq with h | h
  · exact n77_p9_B_right_open hx0 hκ hx hcone hre h
  set ws : ℝ → ℂ := fun s ↦ (w.re : ℂ) + (s * w.im : ℝ) * I
  have hws1 : ws 1 = w := by simp [ws, Complex.re_add_im]
  have hlimw : Tendsto ws (𝓝[<] 1) (𝓝 w) := by
    rw [← hws1]
    exact ((by fun_prop : Continuous ws).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 ≤ s ∧ s < 1 := by
    have h2 : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s :=
      nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [h2, self_mem_nhdsWithin] with s hs1 hs2 using ⟨hs1.le, hs2⟩
  have hre_s : ∀ s : ℝ, (ws s).re = w.re := fun s ↦ by simp [ws]
  have him_s : ∀ s : ℝ, (ws s).im = s * w.im := fun s ↦ by simp [ws]
  have hpi := Real.pi_pos
  have hxr := re_pos_sector hx0 hκ hcone
  have hF : ContinuousAt (fun z : ℂ ↦ fadInt x z (1 / 2)) w := by
    have hmem : (x, w) ∈ fadDom (1 / 2) := by
      refine ⟨hxr, half_lt_inv_re_sector hx0 hκ hx hcone, ?_⟩
      simp only; rw [h]; nlinarith
    have hd := (differentiableOn_fadInt (c := 1 / 2) (by norm_num) (by norm_num)).differentiableAt
      ((isOpen_fadDom _).mem_nhds hmem)
    exact hd.continuousAt.comp (f := fun z : ℂ ↦ (x, z)) (by fun_prop)
  have hG := n49_tendsto_G hre hlimw (fun s ↦ by rw [hre_s]; exact hre)
  have hlim1 : Tendsto (fun s ↦ ‖cexp (-fadInt x (ws s) (1 / 2))‖) (𝓝[<] 1)
      (𝓝 ‖cexp (-fadInt x w (1 / 2))‖) :=
    ((hF.tendsto.comp hlimw).neg.cexp).norm
  have hlim2 : Tendsto
      (fun s ↦ Real.exp ((30 * κ + 3) * π) * ‖cexp (n49_G (ws s) / (-2 * π * I * x))‖)
      (𝓝[<] 1) (𝓝 (Real.exp ((30 * κ + 3) * π) * ‖cexp (n49_G w / (-2 * π * I * x))‖)) :=
    ((hG.div_const _).cexp.norm).const_mul _
  refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
  filter_upwards [hev] with s ⟨hs0, hs1⟩
  refine n77_p9_B_right_open hx0 hκ hx hcone (by rw [hre_s]; exact hre) ?_
  rw [him_s, abs_mul, abs_of_nonneg hs0, h]
  nlinarith

/-- **Lemma B (i)** on the closed strip, with `‖x‖ ≤ 2·Re x`. -/
theorem n77_p9_lemmaB_i_sector {x : ℂ} {κ : ℝ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re)
    {w : ℂ} (him : |w.im| ≤ π) :
    ‖cexp (-fadInt x w (1 / 2))‖ ≤
      Real.exp ((30 * κ + 3) * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  rcases le_or_gt w.re 0 with hre | hre
  · refine (n77_p9_B_left hx0 hκ hx hcone hre him).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) (norm_nonneg _)
  refine (n77_p9_B_right hx0 hκ hx hcone hre.le him).trans ?_
  gcongr
  rcases him.lt_or_eq with h | h
  · rw [n49_G_eq hre.le h]
  rcases abs_eq hpi.le |>.1 h with h1 | h1
  · rw [n49_G_edge_top hre h1]
  · rw [Complex.norm_exp, Complex.norm_exp]
    exact Real.exp_le_exp.2 (n49_G_edge_bot (re_pos_sector hx0 hκ hcone) hre h1)

/-- **Lemma B (ii)** with `‖x‖ ≤ 2·Re x`: for `0 < ε` there is `C` such that
`|e^{−Λ(w)} − e^{Li₂(−e^w)/t}| ≤ C|t|·|e^{Li₂(−e^w)/t}|` for `|Im w| ≤ π − ε`. -/
theorem n77_p9_lemmaB_ii_sector {κ : ℝ} (hκ : 2 ≤ κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ, x ≠ 0 → 2 * κ * ‖x‖ ≤ 1 → ‖x‖ ≤ κ * x.re → ∀ w : ℂ,
      |w.im| ≤ π - ε →
      ‖cexp (-fadInt x w (1 / 2)) - cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ≤
        C * ‖-2 * π * I * x‖ * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  set K : ℝ := (20 * κ + 2) * π / ε + 2 * (20 * κ + 2)
  have hK : 0 < K := by positivity
  refine ⟨(Real.exp (K / 4) + 2) * K / (2 * π), by positivity, ?_⟩
  intro x hx0 hx hcone w hw
  have hnt : ‖-2 * π * I * x‖ = 2 * π * ‖x‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hpi.le, Complex.norm_ofNat]; ring
  have hfin : ∀ E : ℂ, ‖E‖ ≤ K * ‖x‖ →
      ‖cexp (-fadInt x w (1 / 2)) - cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ≤
        (Real.exp (K / 4) + 2) * ‖E‖ * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ →
      ‖cexp (-fadInt x w (1 / 2)) - cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ≤
        (Real.exp (K / 4) + 2) * K / (2 * π) * ‖-2 * π * I * x‖ *
          ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ := by
    intro E hE h
    refine h.trans (le_of_eq_of_le rfl ?_)
    rw [hnt]
    have : (Real.exp (K / 4) + 2) * K / (2 * π) * (2 * π * ‖x‖) =
        (Real.exp (K / 4) + 2) * (K * ‖x‖) := by field_simp
    rw [this]
    gcongr
  have hx4 : ‖x‖ ≤ 1 / 4 := by nlinarith [norm_nonneg x]
  have hKx : K * ‖x‖ ≤ K / 4 := by nlinarith
  rcases le_or_gt w.re 0 with hre | hre
  · set E := fadInt x w (1 / 2) + Li2c (-cexp w) / (-2 * π * I * x)
    have hE := n77_p9_fad_small hx0 hκ hx hcone hε hw
    have hE' : ‖-E‖ ≤ K * ‖x‖ := by
      rw [norm_neg]
      have h1 : Real.exp (w.re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h2 : (20 * κ + 2) * π * ‖x‖ * Real.exp (w.re / 2) / ε ≤
          (20 * κ + 2) * π / ε * ‖x‖ := by
        rw [div_le_iff₀ hε, div_mul_eq_mul_div, div_mul_cancel₀ _ hε.ne']
        have := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 20 * κ + 2) hpi.le) (norm_nonneg x))
        linarith
      have h3 : (20 * κ + 2) * π / ε * ‖x‖ ≤ K * ‖x‖ := by
        gcongr; simp only [K]; linarith
      linarith
    exact hfin (-E) hE' (n49_exp_eq_mul (by simp only [E]; ring) (hE'.trans hKx))
  · have hxr := re_pos_sector hx0 hκ hcone
    have hcx := half_lt_inv_re_sector hx0 hκ hx hcone
    have him : |w.im| < π := by linarith
    set t : ℂ := -2 * π * I * x
    have hinv := n49_inversion hxr hcx him
    set E1 := fadInt x (-w) (1 / 2) + Li2c (-cexp (-w)) / t
    set E0 := fadInt x 0 (1 / 2) + Li2c (-cexp 0) / t
    have hE1 : ‖E1‖ ≤ (20 * κ + 2) * π / ε * ‖x‖ := by
      have h := n77_p9_fad_small hx0 hκ hx hcone hε (w := -w) (by rw [neg_im, abs_neg]; exact hw)
      have h1 : Real.exp ((-w).re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by simp; linarith)
      refine h.trans ?_
      rw [div_le_iff₀ hε, div_mul_eq_mul_div, div_mul_cancel₀ _ hε.ne']
      have := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 20 * κ + 2) hpi.le) (norm_nonneg x))
      linarith
    have hE0 : ‖E0‖ ≤ (20 * κ + 2) * ‖x‖ := by
      have h := n77_p9_fad_small hx0 hκ hx hcone hpi (w := 0) (by simp)
      simp only [zero_re, zero_div, Real.exp_zero, mul_one] at h
      refine h.trans (le_of_eq ?_); field_simp
    have hB : cexp (-fadInt x (-w) (1 / 2)) ≠ 0 := Complex.exp_ne_zero _
    have hA : cexp (-fadInt x w (1 / 2)) = cexp (-fadInt x 0 (1 / 2) + -fadInt x 0 (1 / 2) +
        -(w ^ 2 / (2 * t)) - -fadInt x (-w) (1 / 2)) := by
      rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, eq_div_iff hB, hinv]; ring
    have hrefl := n49_Li2c_reflect him
    have hEE : ‖E1 - 2 * E0‖ ≤ K * ‖x‖ := by
      calc ‖E1 - 2 * E0‖ ≤ ‖E1‖ + 2 * ‖E0‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Complex.norm_ofNat]
        _ ≤ K * ‖x‖ := by simp only [K]; nlinarith
    have heq : -fadInt x 0 (1 / 2) + -fadInt x 0 (1 / 2) + -(w ^ 2 / (2 * t)) -
        -fadInt x (-w) (1 / 2) = Li2c (-cexp w) / t + (E1 - 2 * E0) := by
      simp only [E1, E0, Complex.exp_zero, n49_Li2c_neg_one]
      have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have hLi : Li2c (-cexp w) = -((π : ℂ) ^ 2 / 6) - w ^ 2 / 2 - Li2c (-cexp (-w)) := by
        linear_combination hrefl
      rw [hLi]
      simp only [t]
      field_simp
      ring
    have hm := n49_exp_eq_mul heq (hEE.trans hKx)
    rw [← hA] at hm
    exact hfin (E1 - 2 * E0) hEE hm


/-- **v279 Lemma P382 (3) (i)** (v19 Lemma B (i) on `|arg x| ≤ ε_max`): for `0 ≤ ε_max < 90°`,
`x ≠ 0`, `|arg x| ≤ ε_max`, `|x| ≤ min(¼, ½cos ε_max)` and `|Im w| ≤ π`:
`|1/Φ_b(w/(2πb))| ≤ C·|e^{Li₂(−e^w)/t}|`, `C = e^{(30κ+3)π}`, `κ = max(2, 1/cos ε_max)`.

Scope: `1/Φ_b(w/(2πb)) = e^{−Λ(w)}`, `Λ(w) = fadInt x w (1/2)` (continuous up to the edges of the
strip), `Li₂ = Li2c` (on the cut the value from below); `|arg x| ≤ ε_max` (the text:
`0 ≤ arg x ≤ ε_max`); the range of `|x|` is `min(¼, ½cos ε_max)` (the text: `½cos ε_max`).
[formalises: v279 Lemma P382 (3, i)] -/
theorem n77_p9_lemmaP382_3i {εm : ℝ} (hεm : εm < π / 2) {x : ℂ} (hx0 : x ≠ 0)
    (harg : |arg x| ≤ εm) (hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) {w : ℂ}
    (him : |w.im| ≤ π) :
    ‖cexp (-fadInt x w (1 / 2))‖ ≤
      Real.exp ((30 * n77_p9_kap εm + 3) * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ := by
  obtain ⟨h1, h2⟩ := n77_p9_sector hεm harg hx
  exact n77_p9_lemmaB_i_sector hx0 (n77_p9_kap_ge εm) h1 h2 him

/-- **v279 Lemma P382 (3) (ii)** (v19 Lemma B (ii) on `|arg x| ≤ ε_max`): for `0 ≤ ε_max < 90°`
and `ε₁ > 0` there is `C` with `|e^{−Λ(w)} − e^{Li₂(−e^w)/t}| ≤ C|t|·|e^{Li₂(−e^w)/t}|` for
`x ≠ 0`, `|arg x| ≤ ε_max`, `|x| ≤ min(¼, ½cos ε_max)` and `|Im w| ≤ π − ε₁`.

Scope: as `n77_p9_lemmaP382_3i`; `1/Φ_b = e^{Li₂/t}(1 + O(|t|))` in the form of an absolute bound.
[formalises: v279 Lemma P382 (3, ii)] -/
theorem n77_p9_lemmaP382_3ii {εm : ℝ} (hεm : εm < π / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ, x ≠ 0 → |arg x| ≤ εm → ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) →
      ∀ w : ℂ, |w.im| ≤ π - ε →
      ‖cexp (-fadInt x w (1 / 2)) - cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ≤
        C * ‖-2 * π * I * x‖ * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ := by
  obtain ⟨C, hC, h⟩ := n77_p9_lemmaB_ii_sector (n77_p9_kap_ge εm) hε
  refine ⟨C, hC, fun x hx0 harg hx w hw ↦ ?_⟩
  obtain ⟨h1, h2⟩ := n77_p9_sector hεm harg hx
  exact h x hx0 h1 h2 w hw

end MockTheta.N77
