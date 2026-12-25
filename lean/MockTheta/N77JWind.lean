module

public import MockTheta.N77EP285
public import MockTheta.N75C2P281
public import QSeries.Analytic.RectWinding
import Mathlib.Tactic

/-!
# v222 Lemma P281 and v225 Lemma P285 (a) with the winding number

The winding number of `f = n71_fi` along the boundary of the rectangles
`G′ = [−1.54, 0.75] × [−1.4, 1.2]` and `G″ = [−1.54, 0.75] × [−1.2, 1.2]`, in the sense of
`QSeries.Analytic.rectWinding` (the loop `t ↦ arg f(γ(t))` in `ℝ/2πℤ` along the boundary loop
`γ`, whose range is the boundary, and Mathlib's `AddCircle.windingNumber`), is `2`:
`2f = (u − x₀)²·g` on the strip `−π/2 < Re u < 3π/2` with `g = 2·dslope (dslope f x₀) x₀`
holomorphic there, `g(x₀) = c² ≠ 0`, and `x₀` is the only zero of `f` in `Ḡ′ ⊇ Ḡ″`
(`n75_c2_zero_iff`), so `QSeries.Analytic.rectWinding_of_factor` applies. Combined with the
existing parts this gives the lemmas without the qualifier "winding number replaced by the zero
count".
-/

@[expose] public section

open Complex Set Metric Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N75 MockTheta.N76

lemma n77_jj_x0_re : n71_b_x0.re = -(π / 6) := by simp [n71_b_x0]

lemma n77_jj_x0_im : n71_b_x0.im = 0 := by simp [n71_b_x0]

/-- The rectangle `G′` with the marked point `x₀`. -/
def n77_jj_R1 : Rect where
  x₁ := -1.54
  x₂ := 0.75
  y₁ := -1.4
  y₂ := 1.2
  c := n71_b_x0
  h₁ := by rw [n77_jj_x0_re]; linarith [Real.pi_lt_d2]
  h₂ := by rw [n77_jj_x0_re]; linarith [Real.pi_pos]
  h₃ := by rw [n77_jj_x0_im]; norm_num
  h₄ := by rw [n77_jj_x0_im]; norm_num

/-- The rectangle `G″` with the marked point `x₀`. -/
def n77_jj_R2 : Rect where
  x₁ := -1.54
  x₂ := 0.75
  y₁ := -1.2
  y₂ := 1.2
  c := n71_b_x0
  h₁ := by rw [n77_jj_x0_re]; linarith [Real.pi_lt_d2]
  h₂ := by rw [n77_jj_x0_re]; linarith [Real.pi_pos]
  h₃ := by rw [n77_jj_x0_im]; norm_num
  h₄ := by rw [n77_jj_x0_im]; norm_num

lemma n77_jj_R1_closed : n77_jj_R1.closed = n75_c2_Gbar := rfl
lemma n77_jj_R1_bdry : n77_jj_R1.bdry = n75_c2_Gbar \ n75_c2_G := rfl
lemma n77_jj_R2_closed : n77_jj_R2.closed = n76_kk_Gppc := rfl
lemma n77_jj_R2_bdry : n77_jj_R2.bdry = n76_kk_Gppc \ n76_kk_Gpp := rfl

/-- `g = n75_c2_g/2` is holomorphic on the strip, and `f = (u − x₀)²·g`. -/
lemma n77_jj_g_facts : ContinuousOn (fun u ↦ n75_c2_g u / 2) n71_b_strip ∧
    (∀ u, n71_fi u = (u - n71_b_x0) ^ 2 * (n75_c2_g u / 2)) ∧ n75_c2_g n71_b_x0 / 2 ≠ 0 := by
  have hx0 : n71_b_x0 ∈ n71_b_strip := n75_c2_Gbar_strip (n75_c2_G_sub n75_c2_x0_mem)
  have hn : n71_b_strip ∈ 𝓝 n71_b_x0 := n71_b_isOpen_strip.mem_nhds hx0
  have h1 : DifferentiableOn ℂ (dslope n71_fi n71_b_x0) n71_b_strip :=
    (differentiableOn_dslope hn).2 n71_b_differentiableOn_fi
  have h2 : DifferentiableOn ℂ (dslope (dslope n71_fi n71_b_x0) n71_b_x0) n71_b_strip :=
    (differentiableOn_dslope hn).2 h1
  refine ⟨?_, fun u ↦ ?_, ?_⟩
  · exact ((h2.const_mul 2).continuousOn).div_const 2
  · have := n75_c2_fi_eq u
    linear_combination this / 2
  · rw [n75_c2_g_x0]
    exact div_ne_zero (pow_ne_zero 2 V211.cc_ne) two_ne_zero

/-- The winding number of `f` along `∂G′` is `2` (and the range of the boundary loop is `∂G′`). -/
theorem n77_jj_wind281 : range n77_jj_R1.loop = n75_c2_Gbar \ n75_c2_G ∧
    (ContinuousOn n71_fi n77_jj_R1.bdry ∧ ∀ u ∈ n77_jj_R1.bdry, n71_fi u ≠ 0) ∧
    rectWinding n71_fi n77_jj_R1 = 2 := by
  obtain ⟨hgc, hfg, hg0⟩ := n77_jj_g_facts
  refine ⟨n77_jj_R1.range_loop, rectWinding_of_factor n77_jj_R1 2 n71_b_isOpen_strip
    (fun _ hu ↦ n75_c2_Gbar_strip hu) n71_b_differentiableOn_fi.continuousOn hgc
    (fun u _ ↦ hfg u) (fun u hu h0 ↦ (n75_c2_zero_iff hu).1 h0) hg0⟩

/-- The winding number of `f` along `∂G″` is `2` (and the range of the boundary loop is `∂G″`). -/
theorem n77_jj_wind285 : range n77_jj_R2.loop = n76_kk_Gppc \ n76_kk_Gpp ∧
    (ContinuousOn n71_fi n77_jj_R2.bdry ∧ ∀ u ∈ n77_jj_R2.bdry, n71_fi u ≠ 0) ∧
    rectWinding n71_fi n77_jj_R2 = 2 := by
  obtain ⟨hgc, hfg, hg0⟩ := n77_jj_g_facts
  refine ⟨n77_jj_R2.range_loop, rectWinding_of_factor n77_jj_R2 2 n71_b_isOpen_strip
    (fun _ hu ↦ n75_c2_Gbar_strip (n76_kk_Gppc_sub hu)) n71_b_differentiableOn_fi.continuousOn hgc
    (fun u _ ↦ hfg u) (fun u hu h0 ↦ (n75_c2_zero_iff (n76_kk_Gppc_sub hu)).1 h0) hg0⟩

/-- **Lemma P281** of v222: the statement of `n75_c2_P281` (parts (a), (b), (c) with the zero count)
together with the winding number `2` of `f` along `∂G′` (`n77_jj_wind281`).

Scope: as `n75_c2_P281`, with the winding number of (a) now stated: `rectWinding n71_fi n77_jj_R1`
(the winding number of the loop `t ↦ arg f(γ(t))` in `ℝ/2πℤ`, `γ` the boundary loop of `G′`
with range `∂G′`); it is derived from the zero count, not from the text's ball arithmetic.
Supersedes `n75_c2_P281`.
[formalises: v222 Lemma P281] -/
theorem n77_jj_P281 :
    ((n75_c2_Gbar ⊆ n71_b_strip ∧ IsOpen n71_b_strip ∧ DifferentiableOn ℂ n71_fi n71_b_strip) ∧
      (∀ u ∈ n75_c2_Gbar, HasDerivAt n71_fi (n71_b_fD u) u ∧ ‖n71_b_fD u‖ ≤ 6) ∧
      (∀ u ∈ n75_c2_Gbar, u ∉ n75_c2_G → 0.482 ≤ ‖n71_fi u‖) ∧
      (∀ u ∈ n75_c2_Gbar, n71_fi u = 0 ↔ u = n71_b_x0) ∧
      n71_b_fD n71_b_x0 = 0 ∧ HasDerivAt n71_b_fD ((3 + (√3 : ℝ) * I) / 4) n71_b_x0 ∧
      (∃ σ u : ℂ → ℂ, DifferentiableOn ℂ σ n75_c2_G ∧ (∀ w, σ w ^ 2 = 2 * n71_fi w) ∧
        σ n71_b_x0 = 0 ∧
        HasDerivAt σ (((√(√3 / 2) : ℝ) : ℂ) * cexp (((Real.pi / 12 : ℝ) : ℂ) * I)) n71_b_x0 ∧
        DifferentiableOn ℂ u (ball 0 (√(2 * 0.482))) ∧
        MapsTo u (ball 0 (√(2 * 0.482))) n75_c2_G ∧
        (∀ s ∈ ball (0 : ℂ) (√(2 * 0.482)), σ (u s) = s ∧ n71_fi (u s) = s ^ 2 / 2) ∧
        u 0 = n71_b_x0 ∧
        (∀ w ∈ n75_c2_G, ‖n71_fi w‖ < 0.482 → u (σ w) = w) ∧
        (∀ (ρ : ℝ) (M : n71_MorseInv ρ), ρ ≤ 0.482 → ∀ s ∈ ball (0 : ℂ) (√(2 * ρ)),
          u s = M.u s)) ∧
      (∀ u ∈ n75_c2_Gbar,
        Metric.infDist (u + ((Real.pi / 2 : ℝ) : ℂ)) V210.S2pi = ‖u + ((Real.pi / 2 : ℝ) : ℂ)‖ ∧
        0.0307 ≤ ‖u + ((Real.pi / 2 : ℝ) : ℂ)‖ ∧
        1 / 2 ≤ Real.pi * ‖u + ((Real.pi / 2 : ℝ) : ℂ)‖ + ‖n71_fi u‖)) ∧
    range n77_jj_R1.loop = n75_c2_Gbar \ n75_c2_G ∧
    (ContinuousOn n71_fi n77_jj_R1.bdry ∧ ∀ u ∈ n77_jj_R1.bdry, n71_fi u ≠ 0) ∧
    rectWinding n71_fi n77_jj_R1 = 2 :=
  ⟨n75_c2_P281, n77_jj_wind281⟩

/-- **Lemma P285 (a)** of v225: the statement of `n76_lemP285_a` together with the winding number
`2` of `f` along `∂G″` (`n77_jj_wind285`).

Scope: as `n76_lemP285_a`, with the winding number now stated (`rectWinding n71_fi n77_jj_R2`,
derived from the zero count). Supersedes `n76_lemP285_a`.
[formalises: v225 Lemma P285 (a)] -/
theorem n77_jj_P285a :
    ((∀ u ∈ n76_kk_Gppc, u ∉ n76_kk_Gpp → 0.482 ≤ ‖n71_fi u‖) ∧
      (∀ u ∈ n76_kk_Gppc, n71_fi u = 0 ↔ u = n71_b_x0) ∧ n71_b_x0 ∈ n76_kk_Gpp ∧
      (∀ w, n75_c2_sg w ^ 2 = 2 * n71_fi w) ∧ HasDerivAt n75_c2_sg V211.cc n71_b_x0 ∧
      V211.cc ≠ 0 ∧
      (∀ s ∈ ball (0 : ℂ) (√(2 * n75_c2_rho)), n75_c2_U s ∈ n76_kk_Gpp ∧
        n75_c2_sg (n75_c2_U s) = s ∧ n71_fi (n75_c2_U s) = s ^ 2 / 2 ∧
        ∀ w ∈ n76_kk_Gpp, n75_c2_sg w = s → w = n75_c2_U s)) ∧
    range n77_jj_R2.loop = n76_kk_Gppc \ n76_kk_Gpp ∧
    (ContinuousOn n71_fi n77_jj_R2.bdry ∧ ∀ u ∈ n77_jj_R2.bdry, n71_fi u ≠ 0) ∧
    rectWinding n71_fi n77_jj_R2 = 2 :=
  ⟨n76_lemP285_a, n77_jj_wind285⟩

/-- **Lemma P285** of v225, parts (a) to (f), with the winding number of (a): the statement of
`n77_lemP285` together with `n77_jj_wind285`.

Scope: as `n77_lemP285`; in (a) the winding number `2` along `∂G″` is now stated; in (f) the last
bound is `0.0101` (the text's `0.0102` is slightly too large). Supersedes `n77_lemP285`.
[formalises: v225 Lemma P285 (0.0101 for 0.0102)] -/
theorem n77_jj_P285 :
    (((∀ u ∈ n76_kk_Gppc, u ∉ n76_kk_Gpp → 0.482 ≤ ‖n71_fi u‖) ∧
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
        (∀ σ : ℝ, 0.35 ≤ σ → ∀ u ∈ n76_kk_Gppc, u.im ≤ 0 → 0.0101 ≤ n76_ss_ell σ u))) ∧
    range n77_jj_R2.loop = n76_kk_Gppc \ n76_kk_Gpp ∧
    (ContinuousOn n71_fi n77_jj_R2.bdry ∧ ∀ u ∈ n77_jj_R2.bdry, n71_fi u ≠ 0) ∧
    rectWinding n71_fi n77_jj_R2 = 2 :=
  ⟨n77_lemP285, n77_jj_wind285⟩

end MockTheta.N77
