module

public import MockTheta.N49Li2
public import MockTheta.N47F
public import QSeries.Analytic.TaylorBall
import Mathlib.Tactic

/-!
# v118 Theorem 122, v120 Theorem 123: the exponent `V` and its saddle points

Notation of v118 §2: `V(w) = −w²/4 − Li₂(−e^w)` (principal, the strip `|Im w| < π`;
`n74_f_V`), its continuation `V₊(w) = w²/4 + π²/6 + Li₂(−e^{−w})` to `Re w > 0` (`n74_f_Vp`;
equal to `V` on the strip by the reflection formula, `n74_f_V_eq_Vp`), the derivatives
`V′ = −w/2 + log(1 + e^w)` (`n74_f_V1`) and `V₊′ = w/2 + log(1 + e^{−w})` (`n74_f_Vp1`).

* the saddle points `w* = 2πi/3` and `v₋ = −2πi/3`: `V′ = 0`, `V(w*) = π²/12 + i·Cl₂`,
  `V(v₋) = π²/12 − i·Cl₂`, `V″(w*) = i√3/2`, `V″(v₋) = −i√3/2`;
* `n74_f_taylor`: the Taylor expansion to order 4 at any point of the strip, in any direction.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.N47 MockTheta.N49 QSeries.Analytic

/-- `V(w) = −w²/4 − Li₂(−e^w)` (principal value; the strip `|Im w| < π`). -/
def n74_f_V (w : ℂ) : ℂ := -(w ^ 2 / 4) - Li2c (-cexp w)

/-- `V₊(w) = w²/4 + π²/6 + Li₂(−e^{−w})`, the continuation of `V` to `Re w > 0`. -/
def n74_f_Vp (w : ℂ) : ℂ := w ^ 2 / 4 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-w))

/-- `V′(w) = −w/2 + log(1 + e^w)`. -/
def n74_f_V1 (w : ℂ) : ℂ := -(w / 2) + Complex.log (1 + cexp w)

/-- `V₊′(w) = w/2 + log(1 + e^{−w})`. -/
def n74_f_Vp1 (w : ℂ) : ℂ := w / 2 + Complex.log (1 + cexp (-w))

/-- The saddle point `w* = 2πi/3`. -/
def n74_f_ws : ℂ := 2 * π * I / 3

lemma n74_f_hasDerivAt_V {w : ℂ} (hw : |w.im| < π) :
    HasDerivAt n74_f_V (n74_f_V1 w) w := by
  have h1 := (hasDerivAt_Li2c (n47_neg_exp_mem_Ud hw)).comp w (hasDerivAt_exp w).neg
  have h2 : HasDerivAt (fun z : ℂ ↦ -(z ^ 2 / 4)) (-(w / 2)) w := by
    have := ((hasDerivAt_pow 2 w).div_const 4).neg
    convert this using 1; push_cast; ring
  have hne : -cexp w ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero w)
  refine (h2.sub h1).congr_deriv ?_
  rw [fL_eq hne, sub_neg_eq_add, n74_f_V1]
  field_simp
  ring

lemma n74_f_norm_neg_exp_neg_lt {w : ℂ} (hw : 0 < w.re) : ‖-cexp (-w)‖ < 1 := by
  rw [norm_neg, Complex.norm_exp, neg_re, Real.exp_lt_one_iff]; linarith

lemma n74_f_hasDerivAt_Vp {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt n74_f_Vp (n74_f_Vp1 w) w := by
  have hU : -cexp (-w) ∈ Uslit :=
    ball_subset_Ud (mem_ball_zero_iff.2 (n74_f_norm_neg_exp_neg_lt hw))
  have h1 := (hasDerivAt_Li2c hU).comp w ((hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)).neg
  have h2 : HasDerivAt (fun z : ℂ ↦ z ^ 2 / 4 + (π : ℂ) ^ 2 / 6) (w / 2) w := by
    have := ((hasDerivAt_pow 2 w).div_const 4).add_const ((π : ℂ) ^ 2 / 6)
    convert this using 1; push_cast; ring
  have hne : -cexp (-w) ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  refine (h2.add h1).congr_deriv ?_
  rw [fL_eq hne, sub_neg_eq_add, n74_f_Vp1]
  field_simp

/-- `V = V₊` on the strip (reflection formula of `Li₂`). -/
lemma n74_f_V_eq_Vp {w : ℂ} (hw : |w.im| < π) : n74_f_V w = n74_f_Vp w := by
  have h := n49_Li2c_reflect hw
  rw [n74_f_V, n74_f_Vp]
  linear_combination -h

/-! ### The saddle points -/

lemma n74_f_ws_im : n74_f_ws.im = 2 * π / 3 := by simp [n74_f_ws]

lemma n74_f_ws_re : n74_f_ws.re = 0 := by simp [n74_f_ws]

lemma n74_f_Li2c_exp_third :
    Li2c (cexp ((-(π / 3) : ℝ) * I)) = (π : ℂ) ^ 2 / 36 - Cl2 (π / 3) * I := by
  have hpi := Real.pi_pos
  have hn : ‖cexp ((-(π / 3) : ℝ) * I)‖ ≤ 1 := by rw [Complex.norm_exp_ofReal_mul_I]
  have h1 : cexp ((-(π / 3) : ℝ) * I) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re, Real.cos_neg, Real.cos_pi_div_three] at this
    norm_num at this
  rw [Li2c_eq_Li2 hn h1, Li2_exp, Cc2_neg, Cl2_neg, Cc2_eq (by positivity) (by linarith)]
  push_cast
  ring

lemma n74_f_Li2c_exp_third' :
    Li2c (cexp ((π / 3 : ℝ) * I)) = (π : ℂ) ^ 2 / 36 + Cl2 (π / 3) * I := by
  have hpi := Real.pi_pos
  have hn : ‖cexp ((π / 3 : ℝ) * I)‖ ≤ 1 := by rw [Complex.norm_exp_ofReal_mul_I]
  have h1 : cexp ((π / 3 : ℝ) * I) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re, Real.cos_pi_div_three] at this
    norm_num at this
  rw [Li2c_eq_Li2 hn h1, Li2_exp, Cc2_eq (by positivity) (by linarith)]
  push_cast
  ring

lemma n74_f_neg_exp_ws : -cexp n74_f_ws = cexp ((-(π / 3) : ℝ) * I) := by
  rw [n74_f_ws, show (2 : ℂ) * π * I / 3 = ((-(π / 3) : ℝ) * I) + π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

lemma n74_f_neg_exp_vm : -cexp (-n74_f_ws) = cexp ((π / 3 : ℝ) * I) := by
  rw [n74_f_ws, show -((2 : ℂ) * π * I / 3) = ((π / 3 : ℝ) * I) - π * I by push_cast; ring,
    Complex.exp_sub, Complex.exp_pi_mul_I]
  field_simp

/-- `V(w*) = π²/12 + i·Cl₂(π/3)`. -/
lemma n74_f_V_ws : n74_f_V n74_f_ws = (π : ℂ) ^ 2 / 12 + Cl2 (π / 3) * I := by
  rw [n74_f_V, n74_f_neg_exp_ws, n74_f_Li2c_exp_third, n74_f_ws]
  ring_nf
  rw [I_sq]
  ring

/-- `V(v₋) = π²/12 − i·Cl₂(π/3)`, `v₋ = −2πi/3`. -/
lemma n74_f_V_vm : n74_f_V (-n74_f_ws) = (π : ℂ) ^ 2 / 12 - Cl2 (π / 3) * I := by
  rw [n74_f_V, n74_f_neg_exp_vm, n74_f_Li2c_exp_third', n74_f_ws]
  ring_nf
  rw [I_sq]
  ring

lemma n74_f_one_add_exp_ws : 1 + cexp n74_f_ws = cexp (π / 3 * I) := by
  have h := n74_f_neg_exp_ws
  have e : cexp n74_f_ws = -cexp ((-(π / 3) : ℝ) * I) := by rw [← h]; ring
  rw [e]
  apply Complex.ext <;>
    simp [Complex.exp_re, Complex.exp_im, Real.cos_pi_div_three, Real.sin_pi_div_three]; norm_num

lemma n74_f_one_add_exp_vm : 1 + cexp (-n74_f_ws) = cexp (-(π / 3) * I) := by
  have h := n74_f_neg_exp_vm
  have e : cexp (-n74_f_ws) = -cexp ((π / 3 : ℝ) * I) := by rw [← h]; ring
  rw [e]
  apply Complex.ext <;>
    simp [Complex.exp_re, Complex.exp_im, Real.cos_pi_div_three, Real.sin_pi_div_three]; norm_num

lemma n74_f_V1_ws : n74_f_V1 n74_f_ws = 0 := by
  have hpi := Real.pi_pos
  rw [n74_f_V1, n74_f_one_add_exp_ws, Complex.log_exp (by simp; linarith) (by simp; linarith),
    n74_f_ws]
  ring

lemma n74_f_V1_vm : n74_f_V1 (-n74_f_ws) = 0 := by
  have hpi := Real.pi_pos
  rw [n74_f_V1, n74_f_one_add_exp_vm, Complex.log_exp (by simp; linarith) (by simp; linarith),
    n74_f_ws]
  ring

lemma n74_f_hasDerivAt_V1 {w : ℂ} (hw : |w.im| < π) :
    HasDerivAt n74_f_V1 (-(1 / 2) + cexp w / (1 + cexp w)) w := by
  have h := ((hasDerivAt_exp w).const_add 1).clog (one_add_exp_mem_slitPlane hw)
  have h2 := ((hasDerivAt_id w).div_const 2).neg.add h
  convert h2 using 1
  funext z; simp [n74_f_V1]

lemma n74_f_V2_ws : -(1 / 2 : ℂ) + cexp n74_f_ws / (1 + cexp n74_f_ws) = I * (√3 / 2 : ℝ) := by
  have e : cexp n74_f_ws = cexp (π / 3 * I) * cexp (π / 3 * I) := by
    rw [← Complex.exp_add, n74_f_ws]; ring_nf
  rw [n74_f_one_add_exp_ws, e, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  apply Complex.ext <;>
    simp [Complex.exp_re, Complex.exp_im, Real.cos_pi_div_three, Real.sin_pi_div_three]

lemma n74_f_V2_vm :
    -(1 / 2 : ℂ) + cexp (-n74_f_ws) / (1 + cexp (-n74_f_ws)) = -(I * (√3 / 2 : ℝ)) := by
  have e : cexp (-n74_f_ws) = cexp (-(π / 3) * I) * cexp (-(π / 3) * I) := by
    rw [← Complex.exp_add, n74_f_ws]; ring_nf
  rw [n74_f_one_add_exp_vm, e, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  apply Complex.ext <;>
    simp [Complex.exp_re, Complex.exp_im, Real.cos_pi_div_three, Real.sin_pi_div_three]

/-! ### Taylor expansion -/

/-- **Taylor** at a point `w₀` of the strip with `V′(w₀) = 0`, in a direction `d` of modulus
`1`: `|V(w₀ + sd) − V(w₀) − A₂s²/2 − A₃s³| ≤ C₄s⁴` for `|s| ≤ r`, `A₂ = V″(w₀)·d²`. -/
theorem n74_f_taylor {w₀ d : ℂ} (hw₀ : |w₀.im| < π) (hd : ‖d‖ = 1)
    (h1 : n74_f_V1 w₀ = 0) :
    ∃ r > 0, ∃ C₄ ≥ 0, ∃ A3 : ℂ, ∀ s : ℝ, |s| ≤ r →
      ‖n74_f_V (w₀ + s * d) - n74_f_V w₀ -
        ((-(1 / 2) + cexp w₀ / (1 + cexp w₀)) * d ^ 2) / 2 * s ^ 2 - A3 * s ^ 3‖ ≤
        C₄ * s ^ 4 := by
  set R : ℝ := (π - |w₀.im|) / 2 with hRdef
  have hR : 0 < R := by simp only [R]; linarith
  set f : ℂ → ℂ := fun z ↦ n74_f_V (w₀ + z) with hf
  have hstrip : ∀ z ∈ closedBall (0 : ℂ) R, |(w₀ + z).im| < π := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have h1 := abs_im_le_norm z
    rw [add_im]
    calc |w₀.im + z.im| ≤ |w₀.im| + |z.im| := abs_add_le _ _
      _ < π := by linarith
  have hfd : ∀ z ∈ closedBall (0 : ℂ) R, HasDerivAt f (n74_f_V1 (w₀ + z)) z := fun z hz ↦ by
    have := (n74_f_hasDerivAt_V (hstrip z hz)).comp z ((hasDerivAt_id z).const_add _)
    rw [mul_one] at this; exact this
  have hdiff : DifferentiableOn ℂ f (closedBall 0 R) := fun z hz ↦
    (hfd z hz).differentiableAt.differentiableWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hdiff.continuousOn
  have hball : ball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 hR
  have hd1 : deriv f =ᶠ[𝓝 0] fun z ↦ n74_f_V1 (w₀ + z) := by
    filter_upwards [hball] with z hz
    exact (hfd z (ball_subset_closedBall hz)).deriv
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR.le
  have hD1 : iteratedDeriv 1 f 0 = 0 := by
    rw [iteratedDeriv_one, (hfd 0 h0).deriv, add_zero, h1]
  have hD2 : iteratedDeriv 2 f 0 = -(1 / 2) + cexp w₀ / (1 + cexp w₀) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq]
    have := (n74_f_hasDerivAt_V1 (hstrip 0 h0)).comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add
      w₀)
    rw [mul_one] at this
    rw [show (fun z ↦ n74_f_V1 (w₀ + z)) = n74_f_V1 ∘ HAdd.hAdd w₀ from rfl, this.deriv]
    simp
  refine ⟨R / 2, by positivity, 2 * |B| / R ^ 4, by positivity,
    iteratedDeriv 3 f 0 / 6 * d ^ 3, fun s hs ↦ ?_⟩
  have hz : ‖(s : ℂ) * d‖ ≤ R / 2 := by
    rwa [norm_mul, hd, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hT := norm_sub_taylor_le_of_sphere hR hdiff
    (fun z hz ↦ hB z (sphere_subset_closedBall hz)) 4 hz
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, hD1, hD2,
    zero_add, Nat.factorial, Nat.cast_one, div_one, pow_zero, mul_one, zero_mul,
    add_zero] at hT
  have e : f (s * d) - (f 0 + (-(1 / 2) + cexp w₀ / (1 + cexp w₀)) /
      ((Nat.succ 1 * 1 : ℕ) : ℂ) * (s * d) ^ 2 + iteratedDeriv 3 f 0 /
      ((Nat.succ 2 * (Nat.succ 1 * 1) : ℕ) : ℂ) * (s * d) ^ 3) =
      n74_f_V (w₀ + s * d) - n74_f_V w₀ -
        ((-(1 / 2) + cexp w₀ / (1 + cexp w₀)) * d ^ 2) / 2 * s ^ 2 -
        iteratedDeriv 3 f 0 / 6 * d ^ 3 * s ^ 3 := by
    simp only [hf, add_zero]
    push_cast
    ring
  rw [e] at hT
  refine hT.trans ?_
  rw [norm_mul, hd, mul_one, Complex.norm_real, Real.norm_eq_abs,
    div_pow, show |s| ^ 4 = s ^ 4 by rw [pow_abs]; exact abs_of_nonneg (by positivity)]
  have : 2 * B ≤ 2 * |B| := by linarith [le_abs_self B]
  have hR4 : 0 < R ^ 4 := by positivity
  rw [mul_div_assoc', div_mul_eq_mul_div]
  gcongr

end MockTheta.N74
