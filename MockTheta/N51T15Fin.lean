module

public import MockTheta.N51T15
public import MockTheta.N51Dec
public import MockTheta.N51GrowThm
import Mathlib.Tactic

/-!
# v23 Theorem 15: assembling

`n51_PI_bound`: `|P·I(a/b)| ≤ C·x^{−1/2}·e^{Im V(w₀)/(2πx)}` at real `x`, from Theorem 7 of v19
at the root `W₇ = −1 − W` in the lower half-plane (`n51_dec_thm7`) and
`Im V₇(Log W₇) = −Im V(w₀)` (`n51_vol_rel`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N51

open MockTheta.N33 MockTheta.N29 MockTheta.N47 MockTheta.N43 MockTheta.Z9 QSeries.Modular

/-- The bound on `P·I(a/b)` from Theorem 7 of v19. -/
theorem n51_PI_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {W : ℂ}
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n33_P x * n29_FI (π / 18) x (a / z9_b x)‖ ≤
        C * Real.sqrt (1 / x) * Real.exp ((n51_V13 a (Complex.log W)).im / (2 * π * x)) := by
  have hpi := Real.pi_pos
  have hW7 : (-1 - W) ^ 2 + (-1 - W) = cexp (-(2 * π * I * a)) := by rw [← hW]; ring
  have hW7i : (-1 - W).im < 0 := by simp; linarith
  obtain ⟨C, x₁, hx₁, h⟩ := n51_dec_thm7 ha0 ha1 hW7 hW7i (δ := π / 18) (by positivity)
    (by linarith)
  have hrel := n51_vol_rel ha0 ha1 hW hWi
  set r := ‖1 + (-1 - W)‖ / ‖1 + 2 * (-1 - W)‖ with hr
  refine ⟨(1 + |C| * x₁) * Real.sqrt r / Real.sqrt 2, x₁, hx₁, fun x hx hxx ↦ ?_⟩
  have hk := h x hx hxx
  set Mx := 1 / (2 * π * z9_b x) *
      (2 * π * (-2 * π * I * x) * (1 + (-1 - W)) / (1 + 2 * (-1 - W))) ^ (1 / 2 : ℂ) *
      cexp ((-(Complex.log (-1 - W) ^ 2 / 2) - 2 * π * I * a * Complex.log (-1 - W) +
        MockTheta.V189.Li2c (-cexp (Complex.log (-1 - W)))) / (-2 * π * I * x)) with hMx
  have hFI : ‖n29_FI (π / 18) x (a / z9_b x)‖ ≤ (1 + |C| * x₁) * ‖Mx‖ := by
    have := norm_le_insert' (n29_FI (π / 18) x (a / z9_b x)) Mx
    have h2 : C * x * ‖Mx‖ ≤ |C| * x₁ * ‖Mx‖ := by
      gcongr
      · exact le_abs_self C
    nlinarith [norm_nonneg Mx]
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hnM : ‖Mx‖ = Real.sqrt r *
      Real.exp ((n51_V13 a (Complex.log W)).im / (2 * π * x)) := by
    rw [hMx, norm_mul, norm_mul]
    have e1 : ‖1 / (2 * π * z9_b x)‖ = 1 / (2 * π * Real.sqrt x) := by
      rw [n29_b_real hx, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hpi.le, Real.norm_of_nonneg hs.le]
      simp
    have e2 : ‖(2 * π * (-2 * π * I * x) * (1 + (-1 - W)) / (1 + 2 * (-1 - W))) ^
        (1 / 2 : ℂ)‖ = 2 * π * Real.sqrt x * Real.sqrt r := by
      have hn : ‖2 * π * (-2 * π * I * x) * (1 + (-1 - W)) / (1 + 2 * (-1 - W))‖ =
          (2 * π) ^ 2 * x * r := by
        have : (2 : ℂ) * π * (-2 * π * I * x) = ((-(2 * π) ^ 2 * x : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [this, norm_div, norm_mul, norm_mul, norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by nlinarith [sq_nonneg (2 * π)]), hr]
        ring
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real,
        ← Real.sqrt_eq_rpow, hn, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have e3 : ‖cexp ((-(Complex.log (-1 - W) ^ 2 / 2) - 2 * π * I * a * Complex.log (-1 - W) +
        MockTheta.V189.Li2c (-cexp (Complex.log (-1 - W)))) / (-2 * π * I * x))‖ =
        Real.exp ((n51_V13 a (Complex.log W)).im / (2 * π * x)) := by
      rw [Complex.norm_exp]
      congr 1
      set V := -(Complex.log (-1 - W) ^ 2 / 2) - 2 * π * I * a * Complex.log (-1 - W) +
        MockTheta.V189.Li2c (-cexp (Complex.log (-1 - W))) with hV
      have : V / (-2 * π * I * x) = V * (I * ((1 / (2 * π * x) : ℝ) : ℂ)) := by
        push_cast; field_simp; ring_nf; rw [I_sq]; ring
      rw [this]
      simp only [mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_im]
      rw [hrel, n51_V13]
      field_simp
      ring
    rw [e1, e2, e3]
    field_simp
  rw [norm_mul, n51_norm_P hx]
  have hsq : Real.sqrt (1 / x) = 1 / Real.sqrt x := by
    rw [Real.sqrt_div' _ hx.le, Real.sqrt_one]
  rw [hsq]
  calc 1 / (Real.sqrt 2 * Real.sqrt x) * ‖n29_FI (π / 18) x (a / z9_b x)‖
      ≤ 1 / (Real.sqrt 2 * Real.sqrt x) * ((1 + |C| * x₁) * ‖Mx‖) := by gcongr
    _ = _ := by rw [hnM]; field_simp

/-- Theorem 13 (a) of v22 in the notation `n51_M13`. -/
theorem n51_I13_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {W : ℂ}
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI (π / 18) x ((a - 1) / z9_b x) - n51_M13 a W x‖ ≤ C * x * ‖n51_M13 a W x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, x₁, hx₁, h⟩ := n51_grow_thm13 ha0 ha1 hW hWi (δ := π / 18) (by positivity)
    (by linarith)
  refine ⟨C, x₁, hx₁, fun x hx hxx ↦ ?_⟩
  have e : n51_M13 a W x = 1 / (2 * π * z9_b x) * (-I) *
      (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
      cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
        MockTheta.V189.Li2c (-cexp (Complex.log W))) / (-2 * π * I * x)) := by
    rw [n51_M13, n29_b_real hx, n51_V13, n51_t]
  rw [e]; exact h x hx hxx

/-- **Theorem 15** of v23: let `0 < a < 1`, `z = e^{2πia}`, `W` the root of `W² + W = 1/z` with
`Im W > 0`, `w₀ = Log W`, `V(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)`, `Vol(z) = −Im V(w₀) > 0`.
For even `X = 2M` and `t = −2πi/X`, `F(z; e^{2πi/X}) = Main·(1 + O(1/X)) + E`,
`Main = (1 + W)·W^{1/2}·(π/(t(1 + 2W)))^{1/2}·e^{(V(w₀) + π²/12)/t}` (principal roots,
`W^{1/2} = e^{w₀/2}`), `|E| ≤ 1/(2√2·sin πa) + O(X^{1/2}·e^{−Vol(z)·X/2π})`; and
`(1/X)·log|F(z; e^{2πi/X})| → Vol(z)/2π` along even `X`.

Scope: the first statement is written as one bound
`|F − Main| ≤ K/X·|Main| + 1/(2√2 sin πa) + K·X^{1/2}·e^{Im V(w₀)·X/2π}` for `X ≥ X₀`;
`F = Σ_{n<M} q₀^{n(n+1)/2}zⁿ(−q₀; q₀)_n` (`n51_F`); `Li₂ = V189.Li2c`; `Vol(z) > 0` is
`n51_vol_pos` (the text's `|D(−W)|` is not used); the formula `|Main|` of the text is
`n51_norm_Main15`.
[formalises: v23 Theorem 15] -/
theorem n51_thm15 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {W : ℂ}
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) :
    (∃ K : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ‖n51_F a M - n51_Main15 a W (1 / (2 * M))‖ ≤
        K / (2 * M) * ‖n51_Main15 a W (1 / (2 * M))‖ + 1 / (2 * Real.sqrt 2 * Real.sin (π * a)) +
        K * Real.sqrt (2 * M) *
          Real.exp ((n51_V13 a (Complex.log W)).im * (2 * M) / (2 * π))) ∧
    (n51_V13 a (Complex.log W)).im < 0 ∧
    Tendsto (fun M : ℕ ↦ Real.log ‖n51_F a M‖ / (2 * M)) atTop
      (𝓝 (-(n51_V13 a (Complex.log W)).im / (2 * π))) :=
  ⟨n51_thm15_of ha0 ha1 hW hWi (n51_I13_bound ha0 ha1 hW hWi) (n51_PI_bound ha0 ha1 hW hWi),
    n51_vol_pos ha0 ha1 hW hWi,
    n51_thm15_lim_of ha0 ha1 hW hWi (n51_I13_bound ha0 ha1 hW hWi)
      (n51_PI_bound ha0 ha1 hW hWi)⟩

end MockTheta.N51
