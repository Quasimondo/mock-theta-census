module

public import MockTheta.N51GrowDefs
public import QSeries.Analytic.TaylorBall
import Mathlib.Tactic

/-!
# v22 Theorem 13: the Taylor expansion of `V` at the growing saddle along `C₄`

`0 < a < 1`, `W² + W = e^{−2πia}`, `Im W > 0`, `w₀ = Log W`. On the vertical piece `C₄` the
contour is `w₀ − is` (direction `d = −i`), and with `V″(w₀) = −(1 + 2W)/(1 + W)`:

* `n51_g_taylor`: `|V(w₀ − is) − V(w₀) − A₂s²/2 − A₃s³| ≤ C₄s⁴` for `|s| ≤ r`, with
  `A₂ = V″(w₀)·d² = (1 + 2W)/(1 + W)` (`V′(w₀) = 0`).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N51

open MockTheta.V189 MockTheta.N47 MockTheta.N49 QSeries.Analytic

lemma n51_gV1_hasDeriv (a : ℝ) {w : ℂ} (hw : |w.im| < π) :
    HasDerivAt (n51_gV1 a) (-1 - cexp w / (1 + cexp w)) w := by
  have h := ((hasDerivAt_exp w).const_add 1).clog (one_add_exp_mem_slitPlane hw)
  have h2 := ((hasDerivAt_id w).neg.sub_const (2 * π * I * (a - 1))).sub h
  convert h2 using 1
  funext z; simp [n51_gV1]

section W

variable {a : ℝ} {W : ℂ}

/-- **Taylor at `w₀` along `C₄`**: `|V(w₀ − is) − V(w₀) − A₂s²/2 − A₃s³| ≤ C₄s⁴` for `|s| ≤ r`,
`A₂ = (1 + 2W)/(1 + W) = −V″(w₀)·(−i)²`. -/
theorem n51_g_taylor (ha0 : 0 < a) (ha1 : a < 1) (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
    (hWi : 0 < W.im) :
    ∃ r > 0, ∃ C₄ ≥ 0, ∃ A3 : ℂ, ∀ s : ℝ, |s| ≤ r →
      ‖n51_gV a (Complex.log W - I * s) - n51_gV a (Complex.log W) -
        ((1 + 2 * W) / (1 + W)) / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4 := by
  have hA := n51_gW_arg hWi
  set R : ℝ := (π - arg W) / 2 with hRdef
  have hR : 0 < R := by simp only [R]; linarith
  set f : ℂ → ℂ := fun z ↦ n51_gV a (Complex.log W + z) with hf
  have hstrip : ∀ z ∈ closedBall (0 : ℂ) R, |(Complex.log W + z).im| < π := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have h1 := abs_im_le_norm z
    rw [abs_le] at h1
    rw [add_im, log_im, abs_lt]; constructor <;> linarith
  have hfd : ∀ z ∈ closedBall (0 : ℂ) R,
      HasDerivAt f (n51_gV1 a (Complex.log W + z)) z := fun z hz ↦ by
    have := (n51_gV_hasDeriv a (hstrip z hz)).comp z ((hasDerivAt_id z).const_add _)
    rw [mul_one] at this; exact this
  have hdiff : DifferentiableOn ℂ f (closedBall 0 R) := fun z hz ↦
    (hfd z hz).differentiableAt.differentiableWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hdiff.continuousOn
  have hball : ball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 hR
  have hd1 : deriv f =ᶠ[𝓝 0] fun z ↦ n51_gV1 a (Complex.log W + z) := by
    filter_upwards [hball] with z hz
    exact (hfd z (ball_subset_closedBall hz)).deriv
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR.le
  have hD1 : iteratedDeriv 1 f 0 = 0 := by
    rw [iteratedDeriv_one, (hfd 0 h0).deriv, add_zero, n51_gV1_w0 ha0 ha1 hW hWi]
  have hD2 : iteratedDeriv 2 f 0 = -(1 + 2 * W) / (1 + W) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq]
    have := (n51_gV1_hasDeriv a (hstrip 0 h0)).comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add
      (Complex.log W))
    rw [mul_one] at this
    rw [show (fun z ↦ n51_gV1 a (Complex.log W + z)) = n51_gV1 a ∘ HAdd.hAdd (Complex.log W)
      from rfl, this.deriv]
    simp only [add_zero, Complex.exp_log (n51_gW_ne hWi)]
    have := n51_gW_one_ne hWi
    field_simp; ring
  refine ⟨R / 2, by positivity, 2 * |B| / R ^ 4, by positivity,
    iteratedDeriv 3 f 0 / 6 * I, fun s hs ↦ ?_⟩
  have hz : ‖-I * (s : ℂ)‖ ≤ R / 2 := by
    rwa [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hT := norm_sub_taylor_le_of_sphere hR hdiff
    (fun z hz ↦ hB z (sphere_subset_closedBall hz)) 4 hz
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, hD1, hD2,
    zero_add, Nat.factorial, Nat.cast_one, div_one, pow_zero, mul_one, zero_mul,
    add_zero] at hT
  have e : f (-I * s) - (f 0 + -(1 + 2 * W) / (1 + W) / ((Nat.succ 1 * 1 : ℕ) : ℂ) *
      (-I * s) ^ 2 + iteratedDeriv 3 f 0 / ((Nat.succ 2 * (Nat.succ 1 * 1) : ℕ) : ℂ) *
      (-I * s) ^ 3) =
      n51_gV a (Complex.log W - I * s) - n51_gV a (Complex.log W) -
        ((1 + 2 * W) / (1 + W)) / 2 * s ^ 2 - iteratedDeriv 3 f 0 / 6 * I * s ^ 3 := by
    simp only [hf, add_zero]
    rw [show Complex.log W + -I * s = Complex.log W - I * s by ring]
    push_cast
    ring_nf
    rw [I_sq, I_pow_three]
    ring
  rw [e] at hT
  refine hT.trans ?_
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    div_pow, show |s| ^ 4 = s ^ 4 by rw [pow_abs]; exact abs_of_nonneg (by positivity)]
  have : 2 * B ≤ 2 * |B| := by linarith [le_abs_self B]
  have hR4 : 0 < R ^ 4 := by positivity
  rw [mul_div_assoc', div_mul_eq_mul_div]
  gcongr

end W

end MockTheta.N51
