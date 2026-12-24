module

public import MockTheta.N59G
import Mathlib.Tactic

/-!
# v254 Observation M102: the Stokes line at odd roots of unity

Notation of `N59G.lean` (v257 §6): `X` odd, `ζ = e^{2πi/X}`, `a ∈ ℝ`, `z = e^{2πia}`,
`θ = arg z^X` (`n59_th X a`), `F(z; e^{−s}ζ)` (`n59_F`), the dual series `𝒲(T; p)`, `𝒲(p²T; p)`
(`n59_W1`, `n59_W2`), `θ_c` (`n53_h_thetac`, the zero of `σ(θ) = Re S_θ(u₊)` on `(0, π)`).

* part 1 (`|θ| > θ_c`): `F → S_X(z)/(1 − 2z^X)` (Theorem 287 of v257, `n53_h287`) and both dual
  series tend to `1/(1 − 2z^X)` (Corollary 119 (a) of v257);
* part 2 (`|θ| < θ_c`): both dual series grow exponentially, `|𝒲| ≥ e^{c/s}` (from
  Corollary 119 (a)), and so does `F` when `c_X(a) ≠ 0` (Corollary 119 (b)).

`n76_m102` combines them, with `σ(0) = π²/120` and the sign of `σ` about `θ_c`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.N21 MockTheta.N45 MockTheta.N47 MockTheta.N50 MockTheta.N53 MockTheta.N56
  MockTheta.N59

/-- A two-sided bound `log|f| = 2σ/(X²s) + ½·log(1/s) + O(1)` with `σ > 0` gives
`|f(s)| ≥ e^{σ/(X²s)}` for small `s > 0`. -/
lemma n76_exp_growth {f : ℝ → ℂ} {X : ℕ} (hX : 0 < X) {σ : ℝ} (hσ : 0 < σ)
    (h : ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |Real.log ‖f s‖ - 2 * σ / (X ^ 2 * s) - 1 / 2 * Real.log (1 / s)| ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.exp (c / s) ≤ ‖f s‖ := by
  obtain ⟨C, hC⟩ := h
  have hX2 : (0 : ℝ) < (X : ℝ) ^ 2 := by positivity
  set δ := min 1 (σ / (X ^ 2 * (|C| + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨σ / X ^ 2, by positivity, ?_⟩
  filter_upwards [hC, Ioo_mem_nhdsGT hδ] with s hs hsI
  obtain ⟨hs0, hsδ⟩ := hsI
  have hs1 : s ≤ 1 := (hsδ.trans_le (min_le_left _ _)).le
  have hs2 : s ≤ σ / (X ^ 2 * (|C| + 1)) := (hsδ.trans_le (min_le_right _ _)).le
  have hlog : 0 ≤ Real.log (1 / s) := Real.log_nonneg (by rw [le_div_iff₀ hs0]; linarith)
  have hCs : C ≤ σ / (X ^ 2 * s) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hs2
    nlinarith [le_abs_self C, abs_nonneg C, mul_pos hX2 hs0]
  have hsplit : 2 * σ / (X ^ 2 * s) = σ / X ^ 2 / s + σ / (X ^ 2 * s) := by
    field_simp; ring
  have hpos : 0 < σ / X ^ 2 / s := by positivity
  have hge : σ / X ^ 2 / s ≤ Real.log ‖f s‖ := by
    have := (abs_le.1 hs).1
    linarith
  have hf : 0 < ‖f s‖ := by
    rcases (norm_nonneg (f s)).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at hge; linarith
  calc Real.exp (σ / X ^ 2 / s) ≤ Real.exp (Real.log ‖f s‖) := Real.exp_le_exp.2 hge
    _ = ‖f s‖ := Real.exp_log hf

/-- If `|g| ≥ k|f|` eventually (`k > 0`) and `|f| ≥ e^{c/s}`, then `|g| ≥ e^{(c/2)/s}`. -/
lemma n76_exp_growth_mul {f g : ℝ → ℂ} {k c : ℝ} (hk : 0 < k) (hc : 0 < c)
    (hg : ∀ᶠ s in 𝓝[>] (0 : ℝ), k * ‖f s‖ ≤ ‖g s‖)
    (hf : ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.exp (c / s) ≤ ‖f s‖) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.exp (c / 2 / s) ≤ ‖g s‖ := by
  filter_upwards [hg, hf, Ioo_mem_nhdsGT (show 0 < c / 2 * k by positivity)] with s h1 h2 hs
  obtain ⟨hs0, hsk⟩ := hs
  have he : Real.exp (c / s) = Real.exp (c / 2 / s) * Real.exp (c / 2 / s) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : 1 ≤ k * Real.exp (c / 2 / s) := by
    have h4 : c / 2 / s + 1 ≤ Real.exp (c / 2 / s) := Real.add_one_le_exp _
    have h5 : 1 / k ≤ c / 2 / s := by
      rw [div_le_div_iff₀ hk hs0]; linarith
    have h6 : 1 ≤ k * (c / 2 / s) := by
      have := mul_le_mul_of_nonneg_left h5 hk.le
      rwa [mul_one_div_cancel hk.ne'] at this
    nlinarith
  have hE := Real.exp_pos (c / 2 / s)
  calc Real.exp (c / 2 / s) ≤ Real.exp (c / 2 / s) * (k * Real.exp (c / 2 / s)) := by
        nlinarith
    _ = k * Real.exp (c / s) := by rw [he]; ring
    _ ≤ k * ‖f s‖ := mul_le_mul_of_nonneg_left h2 hk.le
    _ ≤ ‖g s‖ := h1

/-- **Observation M102** of v254 (the Stokes line), for `X` odd, `z = e^{2πia}`, `θ = arg z^X`,
along `s → 0⁺`:
1. if `θ_c < |θ|`, then `F(z; ζe^{−s}) → S_X(z)/(1 − 2z^X)`, and `𝒲(T; p)`, `𝒲(p²T; p)` tend to
   `1/(1 − 2z^X)`;
2. if `|θ| < θ_c`, then `𝒲(T; p)` and `𝒲(p²T; p)` grow exponentially (`|𝒲| ≥ e^{c/s}`, `c > 0`),
   and so does `F(z; ζe^{−s})` when `c_X(a) ≠ 0`.
Also: `θ_c ∈ (0, π)` is the zero of `σ(θ) = Re S_θ(u₊)`, positive below and negative above
`θ_c`, and `σ(0) = π²/120`.

Scope: notation of `N59G.lean`; `θ_c` is `n53_h_thetac`, its numerical value `0.6745994…` is
not formalised. Part 2 for `F` is proved only under `c_X(a) ≠ 0` (`N56.n56_cX (π/18) X a`), the
condition of v257 Corollary 119 (b); v258 Observation M104 says it fails at `z = ζ` when `5 ∣ X`
(where `F` still grows, by the text, which is not formalised). "Grows exponentially" is written
`e^{c/s} ≤ |·|` for small `s > 0`. The proof uses v257 Theorem 287 and Corollary 119 instead of
v236 Theorem 247 and v231 Theorem 241.

[formalises: v254 Observation M102 (1, and 2 given c_X(a) ≠ 0 for F)] -/
theorem n76_m102 {X : ℕ} (hX : Odd X) (a : ℝ) :
    (n53_h_thetac ∈ Ioo 0 π ∧ n50_p347_sigma n53_h_thetac = 0 ∧
      (∀ θ ∈ Icc 0 π, θ < n53_h_thetac → 0 < n50_p347_sigma θ) ∧
      (∀ θ ∈ Icc 0 π, n53_h_thetac < θ → n50_p347_sigma θ < 0) ∧
      n50_p347_sigma 0 = π ^ 2 / 120) ∧
    (n53_h_thetac < |n59_th X a| →
      Tendsto (n59_F X a) (𝓝[>] 0)
        (𝓝 (n50_t282_S X (cexp (2 * π * I * a)) / (1 - 2 * cexp (2 * π * I * a) ^ X))) ∧
      Tendsto (n59_W1 X a) (𝓝[>] 0) (𝓝 (1 / (1 - 2 * cexp (2 * π * I * a) ^ X))) ∧
      Tendsto (n59_W2 X a) (𝓝[>] 0) (𝓝 (1 / (1 - 2 * cexp (2 * π * I * a) ^ X)))) ∧
    (|n59_th X a| < n53_h_thetac →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.exp (c / s) ≤ ‖n59_W1 X a s‖) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.exp (c / s) ≤ ‖n59_W2 X a s‖) ∧
      (n56_cX (π / 18) X a ≠ 0 →
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.exp (c / s) ≤ ‖n59_F X a s‖)) := by
  obtain ⟨h1a, h1b, h1c, h1d⟩ := n53_h_thetac_spec
  refine ⟨⟨h1a, h1b, h1c, h1d, n50_p347_sigma_zero⟩, fun hθ ↦ ?_, fun hθ ↦ ?_⟩
  · have hF := (n53_h287 hX a hθ).1
    have hW := (n59_c119_a hX a).2 hθ
    exact ⟨hF, hW.1, hW.2⟩
  · have hσ := n59_sigma_pos hθ
    obtain ⟨-, hrat, hlog, -⟩ := (n59_c119_a hX a).1 hθ
    obtain ⟨c, hc, hW1⟩ := n76_exp_growth hX.pos hσ hlog
    refine ⟨⟨c, hc, hW1⟩, ?_, fun hcX ↦ ?_⟩
    · have hY : n45_Yp (n59_th X a) ≠ 0 := n59_Yp_ne (n59_th_le X a)
      set k := ‖1 / n45_Yp (n59_th X a)‖ / 2
      have hk : 0 < k := by
        have : 0 < ‖1 / n45_Yp (n59_th X a)‖ := norm_pos_iff.2 (one_div_ne_zero hY)
        positivity
      have hr : ∀ᶠ s in 𝓝[>] (0 : ℝ), k < ‖n59_W2 X a s / n59_W1 X a s‖ :=
        hrat.norm.eventually (lt_mem_nhds (by
          have : 0 < ‖1 / n45_Yp (n59_th X a)‖ := norm_pos_iff.2 (one_div_ne_zero hY)
          change ‖1 / n45_Yp (n59_th X a)‖ / 2 < _; linarith))
      have hg : ∀ᶠ s in 𝓝[>] (0 : ℝ), k * ‖n59_W1 X a s‖ ≤ ‖n59_W2 X a s‖ := by
        filter_upwards [hr, hW1] with s h1 h2
        have hne : n59_W1 X a s ≠ 0 := by
          intro h; rw [h, norm_zero] at h2; linarith [Real.exp_pos (c / s)]
        have e : n59_W2 X a s = n59_W2 X a s / n59_W1 X a s * n59_W1 X a s := by
          field_simp
        rw [e, norm_mul]
        exact mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)
      exact ⟨c / 2, by positivity, n76_exp_growth_mul hk hc hg hW1⟩
    · exact n76_exp_growth hX.pos hσ ((n59_c119_b hX a hθ).2 hcX).1

end MockTheta.N76
