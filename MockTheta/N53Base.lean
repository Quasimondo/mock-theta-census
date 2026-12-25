module

public import MockTheta.N46P342
public import MockTheta.Clausen
import Mathlib.Tactic

/-!
# Shared notation for v252–v263: the potential `V`, the volume, `Π(a, X)`

Notation of v252 §1 and v23 Theorem 15, at real `0 < a < 1`: `W = W(a)` the root of
`W² + W = e^{−2πia}` with `Im W > 0` (`N46.n46_W`), `W₁ = −1 − W`, `w₀ = Log W`, `w₁ = Log W₁`,

  `V_α(w) = −w²/2 − 2πiαw + Li₂(−e^w)`,  `V = V_{a−1}`,  `Vol(a) = −Im V(w₀(a))`,

with `Li₂ = V189.Li2c`, the principal dilogarithm on `ℂ` (on the cut `[1, ∞)` the value from
below). At `w₀` the argument `−e^{w₀} = −W` has `Im < 0`, so it is off the cut. For real
`X > 0`, `t = −2πi/X` and

  `Π(a, X) = (1 + W)·W^{1/2}·(π/(t(1 + 2W)))^{1/2}·e^{(V(w₀) + π²/12)/t}`

(principal square roots), `κ = X·Vol(a)/(2π)`, `T_dec = |W|·e^{−2κ}`,
`T_J = e^{−κ}|(1 + 2W)/(1 + W)|^{1/2}/(2X^{1/2} sin πa)`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N53

open MockTheta.V189 MockTheta.N46

/-- `V_α(w) = −w²/2 − 2πiαw + Li₂(−e^w)`. -/
def n53_Va (α : ℝ) (w : ℂ) : ℂ := -(w ^ 2 / 2) - 2 * π * I * α * w + Li2c (-cexp w)

/-- `V(w) = V_{a−1}(w)`, the potential of `I((a − 1)/b)`. -/
def n53_V (a : ℝ) (w : ℂ) : ℂ := n53_Va (a - 1) w

/-- The growing saddle `w₀(a) = Log W(a)`. -/
def n53_w0 (a : ℝ) : ℂ := Complex.log (n46_W a)

/-- The decaying saddle `w₁(a) = Log W₁(a)`, `W₁ = −1 − W`. -/
def n53_w1 (a : ℝ) : ℂ := Complex.log (n46_W1 a)

/-- The volume `Vol(a) = −Im V(w₀(a))`. -/
def n53_Vol (a : ℝ) : ℝ := -(n53_V a (n53_w0 a)).im

/-- `t = −2πi/X`. -/
def n53_t (X : ℝ) : ℂ := -2 * π * I / X

/-- `Π(a, X) = (1 + W)·W^{1/2}·(π/(t(1 + 2W)))^{1/2}·e^{(V(w₀) + π²/12)/t}`. -/
def n53_Pi (a X : ℝ) : ℂ :=
  (1 + n46_W a) * n46_W a ^ (1 / 2 : ℂ) * (π / (n53_t X * (1 + 2 * n46_W a))) ^ (1 / 2 : ℂ) *
    cexp ((n53_V a (n53_w0 a) + π ^ 2 / 12) / n53_t X)

/-- `κ = X·Vol(a)/(2π)`. -/
def n53_kappa (a X : ℝ) : ℝ := X * n53_Vol a / (2 * π)

/-- `T_dec = |W|·e^{−2κ}`. -/
def n53_Tdec (a X : ℝ) : ℝ := ‖n46_W a‖ * Real.exp (-(2 * n53_kappa a X))

/-- `T_J = e^{−κ}·|(1 + 2W)/(1 + W)|^{1/2}/(2X^{1/2}·sin πa)`. -/
def n53_TJ (a X : ℝ) : ℝ :=
  Real.exp (-n53_kappa a X) * Real.sqrt ‖(1 + 2 * n46_W a) / (1 + n46_W a)‖ /
    (2 * Real.sqrt X * Real.sin (π * a))

lemma n53_V_eq (a : ℝ) (w : ℂ) :
    n53_V a w = -(w ^ 2 / 2) - 2 * π * I * (a - 1) * w + Li2c (-cexp w) := by
  simp [n53_V, n53_Va]

lemma n53_exp_w0 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : cexp (n53_w0 a) = n46_W a :=
  Complex.exp_log (n46_W_ne h0 h1)

lemma n53_t_ne {X : ℝ} (hX : X ≠ 0) : n53_t X ≠ 0 := by
  unfold n53_t
  have : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  simp [hpi, this, I_ne_zero]

/-- `|e^{V/t}| = e^{X·(−Im V)/(2π)}`: `Re(V/t) = −X·Im V/(2π)`. -/
lemma n53_re_div_t (X : ℝ) (hX : X ≠ 0) (V : ℂ) : (V / n53_t X).re = -(X * V.im / (2 * π)) := by
  unfold n53_t
  have hpi := Real.pi_pos
  have e : V / (-2 * π * I / X) = V * X * I / (2 * π) := by
    have : (X : ℂ) ≠ 0 := by exact_mod_cast hX
    have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    field_simp
    rw [I_sq]; ring
  rw [e]
  have h2 : ((2 : ℂ) * π) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
  rw [h2, Complex.div_ofReal_re]
  simp
  ring

end MockTheta.N53
