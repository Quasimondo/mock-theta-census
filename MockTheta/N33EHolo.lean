module

public import MockTheta.N33EBound
import Mathlib.Tactic

/-!
# `I` and `J` on `e^{−iδ}ℝ` are holomorphic in `(x, u)` off the real axis

* `n33_A_local`: near `X₀` with `Im X₀ > 0` the function `n33_A X δ r` (`1/Φ_b` on the line) is
  bounded uniformly in `r` and `X` (Lemma E of v30 for `Im x > 0`);
* `n33_ker_local`: `1/(1 + e^{rζ(x)})` is bounded uniformly in `r ∈ ℝ` and `x` near `x₀` when
  `ζ` is continuous at `x₀` with `Re ζ(x₀) > 0`;
* `n33_upper`, `n33_lower`: near `x₀` with `Im x₀ > 0` (resp. `< 0`) the glued functions
  `n29_FI δ`, `n29_FJ δ` (`n21_I x δ u`, `n21_J x δ u` above, `n21_I x⁻¹ δ u`,
  `n28_Jline x 1 δ 0 u` below) are holomorphic in `(x, u)`, and their integrands are integrable.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N33

open MockTheta.Z9 QSeries.Analytic MockTheta.N21 MockTheta.N28 MockTheta.N29

variable {δ : ℝ}

lemma n33_continuousAt_lam {X₀ : ℂ} (hX₀ : X₀ ≠ 0) : ContinuousAt z9_lam X₀ := by
  unfold z9_lam
  exact (continuous_const.mul continuous_im).continuousAt.div
    Complex.continuous_normSq.continuousAt (normSq_pos.2 hX₀).ne'

/-- **Lemma E of v30 for `Im x > 0`** (line through `0`): `1/Φ_b` is bounded on `e^{−iδ}ℝ`,
locally uniformly in `X`. -/
theorem n33_A_local {X₀ : ℂ} (hX₀ : 0 < X₀.im) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b X₀)) :
    ∃ ε > 0, ∃ C : ℝ, ∀ X ∈ ball X₀ ε, 0 < X.im ∧ δ < π / 2 - arg (z9_b X) ∧
      ∀ r : ℝ, ‖n33_A X δ r‖ ≤ C := by
  have hpi := Real.pi_pos
  set m := X₀.im / 2
  set l := z9_lam X₀ / 2
  set k := ‖z9_K0 X₀‖ / 2
  have hm : 0 < m := by positivity
  have hl : 0 < l := by have := z9_lam_pos hX₀; positivity
  have hk : 0 < k := by have := norm_pos_iff.2 (n33_K0_ne hX₀); positivity
  have ev1 : ∀ᶠ X in 𝓝 X₀, m < X.im :=
    continuousAt_const.eventually_lt continuous_im.continuousAt (by simp only [m]; linarith)
  have ev2 : ∀ᶠ X in 𝓝 X₀, l < z9_lam X :=
    continuousAt_const.eventually_lt (n33_continuousAt_lam (z9_ne_zero hX₀))
      (by have := z9_lam_pos hX₀; simp only [l]; linarith)
  have ev3 : ∀ᶠ X in 𝓝 X₀, δ < π / 2 - arg (z9_b X) :=
    continuousAt_const.eventually_lt (continuousAt_const.sub
      (n33_continuousAt_arg_b (n33_upper_slit hX₀))) hδ'
  have ev4 : ∀ᶠ X in 𝓝 X₀, k < ‖z9_K0 X‖ :=
    continuousAt_const.eventually_lt (n33_differentiableAt_K0 hX₀).continuousAt.norm
      (by have := norm_pos_iff.2 (n33_K0_ne hX₀); simp only [k]; linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (ev1.and (ev2.and (ev3.and ev4)))
  set aN := Real.exp (-(π * m))
  set rN := Real.exp (-(2 * π * m))
  set aD := Real.exp (-(l / 2))
  set rD := Real.exp (-l)
  have haN : aN < 1 := n33_exp_neg_lt_one (by positivity)
  have hrN : rN < 1 := n33_exp_neg_lt_one (by positivity)
  have haD : aD < 1 := n33_exp_neg_lt_one (by positivity)
  have hrD : rD < 1 := n33_exp_neg_lt_one (by positivity)
  set LN := Real.exp (-(aN / ((1 - aN) * (1 - rN))))
  set UN := Real.exp (aN / (1 - rN))
  set LD := Real.exp (-(aD / ((1 - aD) * (1 - rD))))
  set UD := Real.exp (aD / (1 - rD))
  refine ⟨ε, hε, max (UD / LN) (UN / (k * LD)), fun X hX ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hball (mem_ball.1 hX)
  have hXi : 0 < X.im := hm.trans h1
  refine ⟨hXi, h3, fun r ↦ ?_⟩
  have hαN : Real.exp (-(π * X.im)) ≤ aN := Real.exp_le_exp.2 (by nlinarith)
  have hρN : ‖z9_Q X‖ ≤ rN := by rw [z9_norm_Q]; exact Real.exp_le_exp.2 (by nlinarith)
  have hαD : Real.exp (-(z9_lam X / 2)) ≤ aD := Real.exp_le_exp.2 (by linarith)
  have hρD : ‖z9_Qt X‖ ≤ rD := by rw [z9_norm_Qt]; exact Real.exp_le_exp.2 (by linarith)
  have hLN : 0 < LN := Real.exp_pos _
  have hLD : 0 < LD := Real.exp_pos _
  unfold n33_A
  split_ifs with hr
  · obtain ⟨n1, -⟩ := n33_N_bounds hXi hδ h3 hr hαN haN hρN hrN
    obtain ⟨-, d2⟩ := n33_D_bounds hXi hδ h3 hr hαD haD hρD hrD
    rw [norm_div]
    exact (div_le_div₀ (Real.exp_pos _).le d2 hLN n1).trans (le_max_left _ _)
  · have hs : -r ≤ 0 := by linarith
    obtain ⟨-, n2⟩ := n33_N_bounds hXi hδ h3 hs hαN haN hρN hrN
    obtain ⟨d1, -⟩ := n33_D_bounds hXi hδ h3 hs hαD haD hρD hrD
    rw [← n33_neg_line] at n2 d1
    have hE := n33_norm_exp_sq_ge hδ (by linarith [abs_nonneg (arg (z9_b X)),
      (z9_arg_b hXi).1]) r
    rw [norm_div, norm_mul, norm_mul]
    refine (div_le_div₀ (Real.exp_pos _).le n2 (by positivity) ?_).trans (le_max_right _ _)
    calc k * LD = k * 1 * LD := by ring
      _ ≤ ‖z9_K0 X‖ * ‖cexp (π * I * (r * cexp (-(δ * I))) ^ 2)‖ *
          ‖z9_D X (-(r * cexp (-(δ * I))))‖ := by gcongr

/-- **The kernel** `1/(1 + e^{rζ(x)})` is bounded uniformly in `r ∈ ℝ` and `x` near `x₀`, if `ζ`
is continuous at `x₀` and `Re ζ(x₀) > 0`. -/
theorem n33_ker_local {ζ : ℂ → ℂ} {x₀ : ℂ} (hζ : ContinuousAt ζ x₀) (hre : 0 < (ζ x₀).re) :
    ∃ ε > 0, ∃ K > 0, ∀ x ∈ ball x₀ ε, ∀ r : ℝ, K⁻¹ ≤ ‖1 + cexp (r * ζ x)‖ := by
  have hpi := Real.pi_pos
  set m := (ζ x₀).re / 2
  set M := |(ζ x₀).im| + 1
  have hm : 0 < m := by positivity
  have hM : 0 < M := by positivity
  have ev1 : ∀ᶠ x in 𝓝 x₀, m < (ζ x).re :=
    continuousAt_const.eventually_lt (continuous_re.continuousAt.comp hζ)
      (by simp only [m]; linarith)
  have ev2 : ∀ᶠ x in 𝓝 x₀, |(ζ x).im| < M :=
    (continuous_abs.continuousAt.comp (continuous_im.continuousAt.comp hζ)).eventually_lt
      continuousAt_const (by simp only [M, Function.comp]; linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
  set μ := m / M
  have hμ : 0 < μ := div_pos hm hM
  set L := min 1 (1 - Real.exp (-(μ * (π / 2))))
  have hL : 0 < L := by
    have := n33_exp_neg_lt_one (t := μ * (π / 2)) (by positivity)
    exact lt_min one_pos (by linarith)
  refine ⟨ε, hε, L⁻¹, inv_pos.2 hL, fun x hx r ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hball (mem_ball.1 hx)
  rw [inv_inv]
  refine n29_norm_one_add_exp_ge hμ ?_
  have e1 : ((r : ℂ) * ζ x).im = r * (ζ x).im := by simp
  have e2 : ((r : ℂ) * ζ x).re = r * (ζ x).re := by simp
  rw [e1, e2, abs_mul, abs_mul, abs_of_pos (hm.trans h1)]
  have : μ * |(ζ x).im| ≤ m := by
    simp only [μ]; rw [div_mul_eq_mul_div, div_le_iff₀ hM]; gcongr
  calc μ * (|r| * |(ζ x).im|) = |r| * (μ * |(ζ x).im|) := by ring
    _ ≤ |r| * (ζ x).re := mul_le_mul_of_nonneg_left (this.trans h1.le) (abs_nonneg r)

end MockTheta.N33
