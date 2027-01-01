module

public import MockTheta.N77EP285e
public import MockTheta.N76KP285
public import MockTheta.N76SK
public import MockTheta.N76SRay
import Mathlib.Tactic

/-!
# v225 Lemma P285: all parts together

(a) `n76_lemP285_a`, (b) `n76_lemP285_b`, (c) `n76_lemP285_c`, (d) `n76_lemP285_d`,
(e) `n77_lemP285_e`, (f) `n76_lemP285_f`.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N75 MockTheta.N76

/-- **Lemma P285** of v225, parts (a) to (f): (a) `|f| ≥ 0.482` on `∂G″`, the zero count and
the lifts in `G″`; (b) the points `x_♭ = −1.47` and `p`; (c) the ray `Γ_R`; (d) the statement
(K); (e) the seven inequalities in `σ`; (f) `γ < 0.3975`, the sets in `|Ξ| ≤ 0.46` and the two
half-plane bounds.

Scope: as in the parts; in (a) the winding number 2 is replaced by the zero count of `f` in
`Ḡ″` and the inverse `n75_c2_U`, and in (f) the last bound is `0.0101` (the text's `0.0102` is
slightly too large).

[formalises: v225 Lemma P285 (with the zero count for the winding number, 0.0101 for 0.0102)] -/
theorem n77_lemP285 :
    ((∀ u ∈ n76_kk_Gppc, u ∉ n76_kk_Gpp → 0.482 ≤ ‖n71_fi u‖) ∧
      (∀ u ∈ n76_kk_Gppc, n71_fi u = 0 ↔ u = n71_b_x0) ∧ n71_b_x0 ∈ n76_kk_Gpp ∧
      (∀ w, n75_c2_sg w ^ 2 = 2 * n71_fi w) ∧ HasDerivAt n75_c2_sg V211.cc n71_b_x0 ∧
      V211.cc ≠ 0 ∧
      (∀ s ∈ ball (0 : ℂ) (√(2 * n75_c2_rho)), n75_c2_U s ∈ n76_kk_Gpp ∧
        n75_c2_sg (n75_c2_U s) = s ∧ n71_fi (n75_c2_U s) = s ^ 2 / 2 ∧
        ∀ w ∈ n76_kk_Gpp, n75_c2_sg w = s → w = n75_c2_U s)) ∧
    (0.1007 < -1.47 + π / 2 ∧ -1.47 + π / 2 < 0.1009 ∧
      0 < (n71_fi (-1.47)).re ∧ 0 < (n71_fi (-1.47)).im ∧ ‖n71_fi (-1.47)‖ ≤ 0.4790 ∧
      n76_kk_p ∈ n76_kk_Gpp ∧ |‖n71_fi n76_kk_p‖ - 0.47| < 1e-9 ∧
      |arg (n71_fi n76_kk_p) - π / 3| < 1e-9 ∧ 0.3 < n76_kk_p.im ∧
      π / 3 < n76_kk_p.re + π / 2) ∧
    (∀ r : ℝ, 0 ≤ r →
      0.468 ≤ ‖n71_fi (n76_kk_p + r * n71_c_w6)‖ ∧
      199 / 600 * π ≤ arg (n71_fi (n76_kk_p + r * n71_c_w6)) ∧
      arg (n71_fi (n76_kk_p + r * n71_c_w6)) ≤ 11 / 30 * π ∧
      (16 ≤ r → ∃ δ : ℂ, ‖δ‖ ≤ 0.08 ∧ n71_fi (n76_kk_p + r * n71_c_w6) =
        (r ^ 2 / 2 : ℝ) * cexp (((π / 3 : ℝ) : ℂ) * I) * (1 + δ))) ∧
    (∀ σ : ℝ, 0.35 ≤ σ → σ ≤ 20 → ∀ u ∈ n76_kk_Gppc, n76_ss_ell σ u ≤ 0.004 →
      n71_fi u ∉ n76_ss_Y1 σ ∪ n76_ss_Y2 σ) ∧
    (∀ σ : ℝ, 0.35 ≤ σ → σ ≤ 20 →
      n76_ss_gam σ + 0.03 ≤ n76_ss_rot σ (n71_fi (-1.47)) ∧
      n76_ss_gam σ + 0.06 ≤ ‖n71_fi n76_kk_p‖ * Real.cos (n76_ss_th - Real.arctan σ) ∧
      n76_ss_gam σ + 0.06 ≤ 0.468 * min (Real.cos (199 / 600 * π - Real.arctan σ))
        (Real.cos (11 / 30 * π - Real.arctan σ)) ∧
      n76_ss_gam σ + 0.09 ≤ π ^ 2 / 3 * Real.cos (Real.arctan σ) ∧
      (∀ x : ℝ, -1.47 + π / 2 ≤ x + π / 2 → x + π / 2 ≤ π / 3 →
        n76_ss_gam σ + 0.007 ≤
          n76_ss_rot σ (n71_fi x) + π * (x + π / 2) * Real.cos (Real.arctan σ)) ∧
      n76_ss_gam σ + 0.2 ≤ 0.411 * Real.cos (Real.arctan σ) +
        V210.Vcl / 2 * Real.sin (Real.arctan σ) ∧
      n76_ss_gam σ + 0.3 ≤ 6.5 * Real.cos (Real.arctan σ)) ∧
    ((∀ σ : ℝ, 0.35 ≤ σ → σ ≤ 20 → n76_ss_gam σ < 0.3975) ∧
      (∀ σ : ℝ, 0.35 ≤ σ → σ ≤ 20 → ∀ Ξ ∈ n76_ss_Y1 σ ∪ n76_ss_Y2 σ, ‖Ξ‖ ≤ 0.46) ∧
      (∀ σ : ℝ, 0.35 ≤ σ → ∀ u ∈ n76_kk_Gppc,
        0.17 ≤ ((u + π / 2 - 2 * π) * cexp (-((Real.arctan σ : ℝ) * I))).im) ∧
      (∀ σ : ℝ, 0.35 ≤ σ → ∀ u ∈ n76_kk_Gppc, u.im ≤ 0 → 0.0101 ≤ n76_ss_ell σ u)) :=
  ⟨n76_lemP285_a, n76_lemP285_b, fun _ hr ↦ n76_lemP285_c hr,
    fun _ h0 h1 _ hu hl ↦ n76_lemP285_d h0 h1 hu hl, fun _ h0 h1 ↦ n77_lemP285_e h0 h1,
    n76_lemP285_f⟩

end MockTheta.N77
