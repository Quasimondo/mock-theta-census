module

public import MockTheta.N49B
public import MockTheta.N29PropE
import Mathlib.Tactic

/-!
# v22 Theorem 13: definitions for the growing state integral at real `x`

Notation of v22 §1–§2: `0 < a < 1`, `W` the root of `W² + W = e^{−2πia}` with `Im W > 0`,
`w₀ = Log W = r₀ + iη₀`, `V(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)` (`n51_gV`, `Li₂ = Li2c`),
`V′(w) = −w − 2πi(a − 1) − log(1 + e^w)` (`n51_gV1`) in the strip.

* `n51_gE x u w = e^{−πiy² + 2πuy}·Ψ(y)` at `y = w/(2πb)`, the integrand of `I(u)` in the
  variable `w = 2πby` (`Ψ = n29_Psi x (n29_c x)`, the continuation of `1/Φ_b`);
* `n51_gGam r₀ η₀ s`: the contour `C = C₁ ∪ … ∪ C₅` of v22 §2 parametrised by `s ∈ ℝ`, with the
  saddle `r₀ + iη₀` at `s = 0`:
  `C₁`: `2πi + (s − s₃)` for `s ≤ s₃ = η₀ − 2π − 1`; `C₂`: `i(η₀ − 1 − s)` on `[s₃, s₂]`,
  `s₂ = η₀ − π − 1`; `C₃`: `iπ + r₀(s − s₂)` on `[s₂, s₁]`, `s₁ = η₀ − π`; `C₄`:
  `r₀ + i(η₀ − s)` on `[s₁, η₀]`; `C₅`: `r₀ + (s − η₀)` for `s ≥ η₀`;
* `n51_gDGam r₀ η₀ s`: its derivative `1, −i, r₀, −i, 1` on the five pieces;
* `n51_gcrit`: `Log W + Log(1 + W) = 2πi(1 − a)`, so `V′(w₀) = 0` (`n51_gV1_w0`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N51

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N47 MockTheta.N49

/-- `V(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)`. -/
def n51_gV (a : ℝ) (w : ℂ) : ℂ := -(w ^ 2 / 2) - 2 * π * I * (a - 1) * w + Li2c (-cexp w)

/-- `V′(w) = −w − 2πi(a − 1) − log(1 + e^w)`. -/
def n51_gV1 (a : ℝ) (w : ℂ) : ℂ := -w - 2 * π * I * (a - 1) - Complex.log (1 + cexp w)

/-- The integrand `e^{−πiy² + 2πuy}·Ψ(y)` of `I(u)` at `y = w/(2πb)`. -/
def n51_gE (x : ℝ) (u w : ℂ) : ℂ :=
  cexp (-(π * I * (w / (2 * π * z9_b x)) ^ 2) + 2 * π * u * (w / (2 * π * z9_b x))) *
    n29_Psi x (n29_c x) (w / (2 * π * z9_b x))

/-- The contour `C₁ ∪ … ∪ C₅` of v22 §2, saddle `r₀ + iη₀` at `s = 0`. -/
def n51_gGam (r₀ η₀ : ℝ) (s : ℝ) : ℂ :=
  if s ≤ η₀ - 2 * π - 1 then 2 * π * I + ((s - (η₀ - 2 * π - 1) : ℝ) : ℂ)
  else if s ≤ η₀ - π - 1 then ((η₀ - 1 - s : ℝ) : ℂ) * I
  else if s ≤ η₀ - π then π * I + ((r₀ * (s - (η₀ - π - 1)) : ℝ) : ℂ)
  else if s ≤ η₀ then (r₀ : ℂ) + ((η₀ - s : ℝ) : ℂ) * I
  else (r₀ : ℂ) + ((s - η₀ : ℝ) : ℂ)

/-- The derivative of `n51_gGam` (piecewise constant). -/
def n51_gDGam (r₀ η₀ : ℝ) (s : ℝ) : ℂ :=
  if s ≤ η₀ - 2 * π - 1 then 1
  else if s ≤ η₀ - π - 1 then -I
  else if s ≤ η₀ - π then (r₀ : ℂ)
  else if s ≤ η₀ then -I
  else 1

lemma n51_gV_hasDeriv (a : ℝ) {w : ℂ} (hw : |w.im| < π) :
    HasDerivAt (n51_gV a) (n51_gV1 a w) w := by
  have h1 := (hasDerivAt_Li2c (n47_neg_exp_mem_Ud hw)).comp w (hasDerivAt_exp w).neg
  have h2 : HasDerivAt (fun z : ℂ ↦ -(z ^ 2 / 2) - 2 * π * I * (a - 1) * z)
      (-w - 2 * π * I * (a - 1)) w := by
    have := (((hasDerivAt_pow 2 w).div_const 2).neg).sub
      ((hasDerivAt_id w).const_mul (2 * π * I * (a - 1)))
    convert this using 1
    · funext z; simp
    · simp
  refine (h2.add h1).congr_deriv ?_
  have hne : -cexp w ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero w)
  rw [fL_eq hne, n51_gV1]
  field_simp
  ring_nf

/-! ### The root `W` -/

section W

variable {a : ℝ} {W : ℂ}

lemma n51_gW_ne (hWi : 0 < W.im) : W ≠ 0 := fun h ↦ by simp [h] at hWi

lemma n51_gW_one_ne (hWi : 0 < W.im) : 1 + W ≠ 0 := fun h ↦ by
  have := congrArg Complex.im h; simp at this; linarith

lemma n51_gW_arg (hWi : 0 < W.im) : 0 < arg W ∧ arg W < π := by
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 hWi.le) fun h ↦ ?_,
    arg_lt_pi_iff.2 (Or.inr hWi.ne')⟩
  linarith [(arg_eq_zero_iff.1 h.symm).2]

lemma n51_gW_arg1 (hWi : 0 < W.im) : 0 < arg (1 + W) ∧ arg (1 + W) < π :=
  n51_gW_arg (W := 1 + W) (by simpa using hWi)

/-- **The critical point**: `Log W + Log(1 + W) = 2πi(1 − a)`. -/
lemma n51_gcrit (ha0 : 0 < a) (ha1 : a < 1) (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
    (hWi : 0 < W.im) : Complex.log W + Complex.log (1 + W) = 2 * π * I * (1 - a) := by
  have h0 := n51_gW_ne hWi
  have h1 := n51_gW_one_ne hWi
  have he : cexp (Complex.log W + Complex.log (1 + W)) = cexp (-(2 * π * I * a)) := by
    rw [Complex.exp_add, Complex.exp_log h0, Complex.exp_log h1, ← hW]; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have e : -(2 * π * I * a) + n * (2 * π * I) = ((-(2 * π * a) + n * (2 * π) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e] at hn
  have him := congrArg Complex.im hn
  simp only [add_im, log_im, mul_I_im, ofReal_re] at him
  have hA := n51_gW_arg hWi
  have hB := n51_gW_arg1 hWi
  have hpi := Real.pi_pos
  have hn1 : n = 1 := by
    have hlo : (0 : ℝ) < n := by
      by_contra hc; push Not at hc; nlinarith
    have hhi : (n : ℝ) < 2 := by
      by_contra hc; push Not at hc; nlinarith
    have : (0 : ℤ) < n := by exact_mod_cast hlo
    have : n < (2 : ℤ) := by exact_mod_cast hhi
    omega
  rw [hn, hn1]; push_cast; ring

/-- `η₀ + arg(1 + W) = 2π(1 − a)` and `|W|·|1 + W| = 1`. -/
lemma n51_gcrit_re_im (ha0 : 0 < a) (ha1 : a < 1) (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
    (hWi : 0 < W.im) : arg W + arg (1 + W) = 2 * π * (1 - a) ∧
      Real.log ‖W‖ + Real.log ‖1 + W‖ = 0 := by
  have h := n51_gcrit ha0 ha1 hW hWi
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [add_re, log_re, add_im, log_im] at hre him
  refine ⟨?_, ?_⟩
  · rw [him]; simp
  · rw [hre]; simp

/-- `V′(w₀) = 0` at `w₀ = Log W`. -/
lemma n51_gV1_w0 (ha0 : 0 < a) (ha1 : a < 1) (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
    (hWi : 0 < W.im) : n51_gV1 a (Complex.log W) = 0 := by
  rw [n51_gV1, Complex.exp_log (n51_gW_ne hWi)]
  linear_combination -(n51_gcrit ha0 ha1 hW hWi)

end W

end MockTheta.N51
