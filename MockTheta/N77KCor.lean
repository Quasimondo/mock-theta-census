module

public import MockTheta.N77KTgrow
public import MockTheta.N77JC137
import Mathlib.Tactic

/-!
# v267–v270 Corollaries 134, 135, 136, 137 with `T_grow` in closed form

The corollaries were formalised with the growing term `T_g = n76_h_Tg a W₀ x =
−i·P·e^{−πia}·n67_u_M a W₀ x` (`n77_c_cor134` etc.). By `n77_kk_swap` (`T_g = e^{t/6}·T_grow`,
`MockTheta.N77KTgrow`), `T_g·(1 + η) = T_grow·(1 + η′)` with `η′ = O(|x|)`, so each holds with the
closed form `T_grow = n77_kk_Tgrow a W₀ x` of v267 §0. `K = i·P·e^{−πia}·I(a/b)` stays as in
v265 Corollary 132 (the text's `K = T_ker·(1 + O(t))` uniformly in `a` is not derived here).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N76 MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33
  MockTheta.N45 MockTheta.N46 MockTheta.N51 MockTheta.N53 MockTheta.N54 MockTheta.N67

/-- The angle bound of Corollary 135 is at most `60°`. -/
lemma n77_kk_eps_le (a : ℝ) : (if a < 0.30 then n76_h_eps1 a else π / 3) ≤ π / 3 := by
  split_ifs
  · exact n76_h_eps1_le a
  · exact le_rfl

/-- **Corollary 134** of v267, from Theorem 299 and v265 Corollary 132. For `0.30 ≤ a ≤ 0.95`,
`ε₀ ≤ arg x ≤ 60°`, uniformly: `F = T_grow·(1 + O(|x|)) + p·T·K·(1 + δ₂) + 1/(1 − 2z) + O(|x|)`,
`δ₂` exponentially small; and on every compact set of `(a, arg x)` with also
`arg x > arctan(a/γ) − 45°`: `F = T_grow·(1 + O(|x|)) + K·(1 + δ₃) + 1/(1 − 2z) + O(|x|)`.

Scope: as `n77_c_cor134` with the closed form `T_grow = n77_kk_Tgrow a W₀ x` in place of `T_g`;
`K` unexpanded. Supersedes `n77_c_cor134`.
[formalises: v267 Corollary 134 (K unexpanded)] -/
theorem n77_kk_cor134 {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.30 : ℝ) 0.95, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n77_kk_Tgrow a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) ∧
    ∀ S : Set (ℝ × ℝ), IsCompact S → (∀ p ∈ S, p.1 ∈ Icc (0.30 : ℝ) 0.95 ∧ ε₀ ≤ p.2 ∧
      p.2 ≤ π / 3 ∧ Real.arctan (p.1 / n45_gamma) < p.2 + π / 4) →
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a : ℝ, ∀ x : ℂ, (a, arg x) ∈ S → x ≠ 0 → ‖x‖ ≤ x₁ →
      ∃ η δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n77_kk_Tgrow a (n46_W a) x * (1 + η) +
          I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) * (1 + δ₃) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₃‖ ≤ 2 * Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖ := by
  obtain ⟨h1', h2'⟩ := n77_c_cor134 hε₀
  refine ⟨?_, fun S hS hSp ↦ ?_⟩
  · obtain ⟨C, x₁, hx₁, h⟩ := h1'
    refine ⟨max C (2 * |C| + 3), min x₁ (1 / 4), lt_min hx₁ (by norm_num),
      fun a ha x hx0 h0 h1 hxx ↦ ?_⟩
    obtain ⟨η, δ, R, hF, hη, hδ, hR⟩ := h a ha x hx0 h0 h1 (hxx.trans (min_le_left _ _))
    obtain ⟨η', he, hη'⟩ := n77_kk_swap
      (n77_kk_good_W (a := a) (by linarith [ha.1]) (by linarith [ha.2])) hx0 (hε₀.le.trans h0)
      (h1.trans (by linarith [Real.pi_pos])) (hxx.trans (min_le_right _ _)) hη
    exact ⟨η', δ, R, by rw [hF, he], hη'.trans (by gcongr; exact le_max_right _ _), hδ,
      hR.trans (by gcongr; exact le_max_left _ _)⟩
  · obtain ⟨C, x₁, hx₁, h⟩ := h2' S hS hSp
    refine ⟨max C (2 * |C| + 3), min x₁ (1 / 4), lt_min hx₁ (by norm_num),
      fun a x hS' hx0 hxx ↦ ?_⟩
    obtain ⟨ha, h0, h1, -⟩ := hSp _ hS'
    replace ha : a ∈ Icc (0.30 : ℝ) 0.95 := ha
    replace h0 : ε₀ ≤ arg x := h0
    replace h1 : arg x ≤ π / 3 := h1
    obtain ⟨η, δ, R, hF, hη, hδ, hR⟩ := h a x hS' hx0 (hxx.trans (min_le_left _ _))
    obtain ⟨η', he, hη'⟩ := n77_kk_swap
      (n77_kk_good_W (a := a) (by linarith [ha.1]) (by linarith [ha.2])) hx0 (hε₀.le.trans h0)
      (h1.trans (by linarith [Real.pi_pos])) (hxx.trans (min_le_right _ _)) hη
    exact ⟨η', δ, R, by rw [hF, he], hη'.trans (by gcongr; exact le_max_right _ _), hδ,
      hR.trans (by gcongr; exact le_max_left _ _)⟩

/-- **Corollary 135** of v268, from Theorems 299 and 300 and v265 Corollary 132. For
`0.05 ≤ a ≤ 0.95` and `ε₀ ≤ arg x ≤ ε₁(a)` (`ε₁(a) = 60°` for `a ≥ 0.30`), uniformly:
`F = T_grow·(1 + O(|x|)) + p·T·K·(1 + δ₂) + 1/(1 − 2z) + O(|x|)`.

Scope: as `n77_c_cor135` with the closed form `T_grow = n77_kk_Tgrow a W₀ x` in place of `T_g`;
`K` unexpanded. Supersedes `n77_c_cor135`.
[formalises: v268 Corollary 135 (K unexpanded)] -/
theorem n77_kk_cor135 {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.95, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ (if a < 0.30 then n76_h_eps1 a else π / 3) → ‖x‖ ≤ x₁ →
      ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n77_kk_Tgrow a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖ := by
  obtain ⟨C, x₁, hx₁, h⟩ := n77_c_cor135 hε₀
  refine ⟨max C (2 * |C| + 3), min x₁ (1 / 4), lt_min hx₁ (by norm_num),
    fun a ha x hx0 h0 h1 hxx ↦ ?_⟩
  obtain ⟨η, δ, R, hF, hη, hδ, hR⟩ := h a ha x hx0 h0 h1 (hxx.trans (min_le_left _ _))
  obtain ⟨η', he, hη'⟩ := n77_kk_swap
    (n77_kk_good_W (a := a) (by linarith [ha.1]) (by linarith [ha.2])) hx0 (hε₀.le.trans h0)
    (h1.trans ((n77_kk_eps_le a).trans (by linarith [Real.pi_pos]))) (hxx.trans (min_le_right _ _))
    hη
  exact ⟨η', δ, R, by rw [hF, he], hη'.trans (by gcongr; exact le_max_right _ _), hδ,
    hR.trans (by gcongr; exact le_max_left _ _)⟩

/-- **Corollary 136** of v269, from Theorem 301 and v265 Corollary 132. For `0.05 ≤ a ≤ 0.99`
and `ε₀ ≤ arg x ≤ 60°`, uniformly: `F = T_grow·(1 + O(|x|)) + S + 1/(1 − 2z) + O(|x|)` with
`S = K·(1 + δ₃)` where `arg x ≥ arctan(a/γ) − 40°` and `S = p·T·K·(1 + δ₂)` where
`arg x ≤ arctan(a/γ) − 40°`.

Scope: as `n77_c_cor136` with the closed form `T_grow = n77_kk_Tgrow a W₀ x` in place of `T_g`;
`K` unexpanded. Supersedes `n77_c_cor136`.
[formalises: v269 Corollary 136 (K unexpanded)] -/
theorem n77_kk_cor136 {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.99, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      (Real.arctan (a / n45_gamma) - 2 * π / 9 ≤ arg x →
        ∃ η δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n77_kk_Tgrow a (n46_W a) x * (1 + η) +
          I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) * (1 + δ₃) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₃‖ ≤ 2 * Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) ∧
      (arg x ≤ Real.arctan (a / n45_gamma) - 2 * π / 9 →
        ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n77_kk_Tgrow a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) := by
  obtain ⟨C, x₁, hx₁, h⟩ := n77_c_cor136 hε₀
  refine ⟨max C (2 * |C| + 3), min x₁ (1 / 4), lt_min hx₁ (by norm_num),
    fun a ha x hx0 h0 h1 hxx ↦ ?_⟩
  obtain ⟨hA, hB⟩ := h a ha x hx0 h0 h1 (hxx.trans (min_le_left _ _))
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨η, δ, R, hF, hη, hδ, hR⟩ := hA hc
    obtain ⟨η', he, hη'⟩ := n77_kk_swap
      (n77_kk_good_W (a := a) (by linarith [ha.1]) (by linarith [ha.2])) hx0 (hε₀.le.trans h0)
      (h1.trans (by linarith [Real.pi_pos])) (hxx.trans (min_le_right _ _)) hη
    exact ⟨η', δ, R, by rw [hF, he], hη'.trans (by gcongr; exact le_max_right _ _), hδ,
      hR.trans (by gcongr; exact le_max_left _ _)⟩
  · obtain ⟨η, δ, R, hF, hη, hδ, hR⟩ := hB hc
    obtain ⟨η', he, hη'⟩ := n77_kk_swap
      (n77_kk_good_W (a := a) (by linarith [ha.1]) (by linarith [ha.2])) hx0 (hε₀.le.trans h0)
      (h1.trans (by linarith [Real.pi_pos])) (hxx.trans (min_le_right _ _)) hη
    exact ⟨η', δ, R, by rw [hF, he], hη'.trans (by gcongr; exact le_max_right _ _), hδ,
      hR.trans (by gcongr; exact le_max_left _ _)⟩

/-- **Corollary 137 (ii)** of v270, from Theorem 302 and v265 Corollary 132: the statement of
Corollary 136 on `0.05 ≤ a ≤ a₂` for every `a₂ < 1`.

Scope: as `n77_c_cor137_ii` with the closed form `T_grow = n77_kk_Tgrow a W₀ x` in place of
`T_g`; `K` unexpanded. Supersedes `n77_c_cor137_ii`.
[formalises: v270 Corollary 137 (ii with K unexpanded)] -/
theorem n77_kk_cor137_ii {ε₀ a₂ : ℝ} (hε₀ : 0 < ε₀) (ha₂ : a₂ < 1) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) a₂, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      (Real.arctan (a / n45_gamma) - 2 * π / 9 ≤ arg x →
        ∃ η δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n77_kk_Tgrow a (n46_W a) x * (1 + η) +
          I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) * (1 + δ₃) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₃‖ ≤ 2 * Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) ∧
      (arg x ≤ Real.arctan (a / n45_gamma) - 2 * π / 9 →
        ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n77_kk_Tgrow a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) := by
  obtain ⟨C, x₁, hx₁, h⟩ := n77_c_cor137_ii hε₀ ha₂
  refine ⟨max C (2 * |C| + 3), min x₁ (1 / 4), lt_min hx₁ (by norm_num),
    fun a ha x hx0 h0 h1 hxx ↦ ?_⟩
  obtain ⟨hA, hB⟩ := h a ha x hx0 h0 h1 (hxx.trans (min_le_left _ _))
  have hg : n77_kk_good a (n46_W a) := n77_kk_good_W (by linarith [ha.1]) (by linarith [ha.2])
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨η, δ, R, hF, hη, hδ, hR⟩ := hA hc
    obtain ⟨η', he, hη'⟩ := n77_kk_swap hg hx0 (hε₀.le.trans h0)
      (h1.trans (by linarith [Real.pi_pos])) (hxx.trans (min_le_right _ _)) hη
    exact ⟨η', δ, R, by rw [hF, he], hη'.trans (by gcongr; exact le_max_right _ _), hδ,
      hR.trans (by gcongr; exact le_max_left _ _)⟩
  · obtain ⟨η, δ, R, hF, hη, hδ, hR⟩ := hB hc
    obtain ⟨η', he, hη'⟩ := n77_kk_swap hg hx0 (hε₀.le.trans h0)
      (h1.trans (by linarith [Real.pi_pos])) (hxx.trans (min_le_right _ _)) hη
    exact ⟨η', δ, R, by rw [hF, he], hη'.trans (by gcongr; exact le_max_right _ _), hδ,
      hR.trans (by gcongr; exact le_max_left _ _)⟩

/-- **Corollary 137 (i)** of v270. Uniformly for `0.95 ≤ a ≤ 1` and `40° ≤ arg x ≤ 60°`:
`K = i·P·e^{−πia}·I(a/b) = O(|x|)` and `F(z; q) = T_grow·(1 + O(|x|)) + 1/(1 − 2z) + O(|x|)`.

Scope: as `n77_jj_cor137_i` (Theorem 298 (a) used at `θ_s = 85°`, the text: `84.5°`) with the
closed form `T_grow = n77_kk_Tgrow a W₀ x`, `W₀ = n76_h_W1 a` the analytic branch, in place of
`T_g`. Supersedes `n77_jj_cor137_i`.
[formalises: v270 Corollary 137 (i)] -/
theorem n77_kk_cor137_i :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.95 : ℝ) 1, ∀ x : ℂ, x ≠ 0 → 2 * π / 9 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      ‖I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)‖ ≤ C * ‖x‖ ∧
      ∃ η R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n77_kk_Tgrow a (n76_h_W1 a) x * (1 + η) + 1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ C * ‖x‖ := by
  obtain ⟨C, x₁, hx₁, h⟩ := n77_jj_cor137_i
  refine ⟨max C (2 * |C| + 3), min x₁ (1 / 4), lt_min hx₁ (by norm_num),
    fun a ha x hx0 h0 h1 hxx ↦ ?_⟩
  have hxn := norm_nonneg x
  obtain ⟨hK, η, R, hF, hη, hR⟩ := h a ha x hx0 h0 h1 (hxx.trans (min_le_left _ _))
  obtain ⟨η', he, hη'⟩ := n77_kk_swap (n77_kk_good_W1 ha.1 ha.2) hx0
    ((by positivity : (0 : ℝ) ≤ 2 * π / 9).trans h0) (h1.trans (by linarith [Real.pi_pos]))
    (hxx.trans (min_le_right _ _)) hη
  exact ⟨hK.trans (by gcongr; exact le_max_left _ _), η', R, by rw [hF, he],
    hη'.trans (by gcongr; exact le_max_right _ _), hR.trans (by gcongr; exact le_max_left _ _)⟩

/-- **Corollary 137** of v270: (i) `n77_kk_cor137_i` and (ii) `n77_kk_cor137_ii`.

Scope: as in the parts: `T_grow` in closed form, in (ii) `K` unexpanded. Supersedes
`n77_jj_cor137`.
[formalises: v270 Corollary 137 (K unexpanded)] -/
theorem n77_kk_cor137 :
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.95 : ℝ) 1, ∀ x : ℂ, x ≠ 0 → 2 * π / 9 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      ‖I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)‖ ≤ C * ‖x‖ ∧
      ∃ η R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n77_kk_Tgrow a (n76_h_W1 a) x * (1 + η) + 1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ C * ‖x‖) ∧
    ∀ {ε₀ a₂ : ℝ}, 0 < ε₀ → a₂ < 1 →
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) a₂, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      (Real.arctan (a / n45_gamma) - 2 * π / 9 ≤ arg x →
        ∃ η δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n77_kk_Tgrow a (n46_W a) x * (1 + η) +
          I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) * (1 + δ₃) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₃‖ ≤ 2 * Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) ∧
      (arg x ≤ Real.arctan (a / n45_gamma) - 2 * π / 9 →
        ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n77_kk_Tgrow a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) :=
  ⟨n77_kk_cor137_i, fun hε₀ ha₂ ↦ n77_kk_cor137_ii hε₀ ha₂⟩

end MockTheta.N77
