module

public import QSeries.Analytic.FaddeevLeading
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# Moments `∫ e^{−iwσ}σ^m/sinh(πσ)` on the line `Im σ = ½` and the functions `Li_{−n}(−e^w)`

Notation: `σ = t + i/2` (`halfPt t`), `L₀(w) = −e^w/(1 + e^w)` (`n63_f_L0`, the function
`Li₀(−e^w)`), `T_n(w) = Σ_{k≥0} (k+1)ⁿ(−e^w)^{k+1}` (`n63_f_T`, the series of `Li_{−n}(−e^w)` for
`Re w < 0`).

* `n63_f_J m w = ∫ e^{−iwσ}σ^m/sinh(πσ) dt` converges for `|Im w| < π`
  (`n63_f_integrable_J`, with the bound `n63_f_norm_J_integrand_le`);
* `n63_f_hasDerivAt_J`: `J_m′(w) = −i·J_{m+1}(w)` for `|Im w| < π`;
* `n63_f_J_zero`: `J_0(w) = −2i·e^w/(1 + e^w) = 2i·L₀(w)` for `|Im w| < π`;
* `n63_f_iteratedDeriv_L0_eq_J`: `L₀⁽ⁿ⁾(w) = (−i)ⁿ·J_n(w)/(2i)` for `|Im w| < π`;
* `n63_f_iteratedDeriv_L0_eq_T`: `L₀⁽ⁿ⁾(w) = T_n(w)` for `Re w < 0`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric Finset
open scoped Real Nat

noncomputable section

namespace QSeries.Analytic

/-- `J_m(w) = ∫ e^{−iwσ}σ^m/sinh(πσ) dt` over `σ = t + i/2`. -/
def n63_f_J (m : ℕ) (w : ℂ) : ℂ :=
  ∫ t : ℝ, cexp (-(I * w * halfPt t)) * halfPt t ^ m / Complex.sinh (π * halfPt t)

/-- `L₀(w) = −e^w/(1 + e^w)`, i.e. `Li₀(−e^w)`. -/
def n63_f_L0 (w : ℂ) : ℂ := -cexp w / (1 + cexp w)

/-- `T_n(w) = Σ_{k≥0} (k+1)ⁿ(−e^w)^{k+1}`. -/
def n63_f_T (n : ℕ) (w : ℂ) : ℂ := ∑' k : ℕ, ((k : ℂ) + 1) ^ n * (-cexp w) ^ (k + 1)

lemma n63_f_norm_halfPt_le (t : ℝ) : ‖halfPt t‖ ≤ |t| + 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Complex.norm_I,
    Real.norm_eq_abs]
  norm_num

/-- `(|t|+1)^m·e^{−κ|t|} ≤ m!(2/κ)^m e^{κ/2}·e^{−κ|t|/2}`. -/
lemma n63_f_pow_exp_le {κ : ℝ} (hκ : 0 < κ) (m : ℕ) (t : ℝ) :
    (|t| + 1) ^ m * Real.exp (-(κ * |t|)) ≤
      m ! * (2 / κ) ^ m * Real.exp (κ / 2) * Real.exp (-(κ / 2 * |t|)) := by
  have ht := abs_nonneg t
  have h := Real.pow_div_factorial_le_exp (κ * (|t| + 1) / 2) (by positivity) m
  have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hf] at h
  have e1 : (|t| + 1) ^ m = (κ * (|t| + 1) / 2) ^ m * (2 / κ) ^ m := by
    rw [← mul_pow]; congr 1; field_simp
  have e2 : Real.exp (κ * (|t| + 1) / 2) * Real.exp (-(κ * |t|)) =
      Real.exp (κ / 2) * Real.exp (-(κ / 2 * |t|)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [e1]
  calc (κ * (|t| + 1) / 2) ^ m * (2 / κ) ^ m * Real.exp (-(κ * |t|))
      ≤ Real.exp (κ * (|t| + 1) / 2) * m ! * (2 / κ) ^ m * Real.exp (-(κ * |t|)) := by gcongr
    _ = m ! * (2 / κ) ^ m * (Real.exp (κ * (|t| + 1) / 2) * Real.exp (-(κ * |t|))) := by ring
    _ = _ := by rw [e2]; ring

/-- `|e^{−iwσ}σ^m/sinh(πσ)| ≤ 2e^{ρ/2}(|t|+1)^m e^{−(π−ν)|t|}` for `|Im w| ≤ ν`, `Re w ≤ ρ`. -/
lemma n63_f_norm_J_integrand_le {w : ℂ} {ν ρ : ℝ} (hν : |w.im| ≤ ν) (hρ : w.re ≤ ρ) (m : ℕ)
    (t : ℝ) :
    ‖cexp (-(I * w * halfPt t)) * halfPt t ^ m / Complex.sinh (π * halfPt t)‖ ≤
      2 * Real.exp (ρ / 2) * ((|t| + 1) ^ m * Real.exp (-((π - ν) * |t|))) := by
  have hc := Real.cosh_pos (π * t)
  rw [norm_div, norm_mul, norm_pow, norm_cexp_halfPt, norm_sinh_halfPt, div_le_iff₀ hc]
  have h1 : Real.exp (w.im * t + 1 / 2 * w.re) ≤
      Real.exp (ρ / 2) * Real.exp (-((π - ν) * |t|)) * Real.exp (π * |t|) := by
    rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have : w.im * t ≤ ν * |t| := by
      calc w.im * t ≤ |w.im| * |t| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ ν * |t| := mul_le_mul_of_nonneg_right hν (abs_nonneg _)
    nlinarith
  have h2 := exp_le_two_cosh t
  have h3 : ‖halfPt t‖ ^ m ≤ (|t| + 1) ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) (n63_f_norm_halfPt_le t) m
  have h4 : 0 ≤ Real.exp (ρ / 2) * Real.exp (-((π - ν) * |t|)) := by positivity
  calc Real.exp (w.im * t + 1 / 2 * w.re) * ‖halfPt t‖ ^ m
      ≤ Real.exp (ρ / 2) * Real.exp (-((π - ν) * |t|)) * (2 * Real.cosh (π * t)) *
          (|t| + 1) ^ m := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left h2 h4)
    _ = _ := by ring

lemma n63_f_continuous_J_integrand (w : ℂ) (m : ℕ) :
    Continuous fun t : ℝ ↦ cexp (-(I * w * halfPt t)) * halfPt t ^ m /
      Complex.sinh (π * halfPt t) :=
  Continuous.div (by fun_prop) (by fun_prop) fun t ↦ sinh_halfPt_ne_zero t

lemma n63_f_integrable_pow_exp {κ : ℝ} (hκ : 0 < κ) (m : ℕ) :
    Integrable fun t : ℝ ↦ (|t| + 1) ^ m * Real.exp (-(κ * |t|)) := by
  refine ((integrable_exp_neg_mul_abs (half_pos hκ)).const_mul
    (m ! * (2 / κ) ^ m * Real.exp (κ / 2))).mono' (by fun_prop)
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact n63_f_pow_exp_le hκ m t

lemma n63_f_integrable_J {w : ℂ} (hw : |w.im| < π) (m : ℕ) :
    Integrable fun t : ℝ ↦ cexp (-(I * w * halfPt t)) * halfPt t ^ m /
      Complex.sinh (π * halfPt t) :=
  ((n63_f_integrable_pow_exp (sub_pos.2 hw) m).const_mul (2 * Real.exp (w.re / 2))).mono'
    (n63_f_continuous_J_integrand w m).aestronglyMeasurable
    (Eventually.of_forall (n63_f_norm_J_integrand_le le_rfl le_rfl m))

/-- **`J_m′(w) = −i·J_{m+1}(w)`** for `|Im w| < π`. -/
theorem n63_f_hasDerivAt_J {w : ℂ} (hw : |w.im| < π) (m : ℕ) :
    HasDerivAt (n63_f_J m) (-I * n63_f_J (m + 1) w) w := by
  set ε := (π - |w.im|) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  set ν := |w.im| + ε
  have hν : ν < π := by simp only [ν, ε]; linarith
  have hball : ∀ z ∈ ball w ε, |z.im| ≤ ν ∧ z.re ≤ w.re + ε := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := abs_im_le_norm (z - w)
    have h2 := abs_re_le_norm (z - w)
    rw [sub_im] at h1
    rw [sub_re] at h2
    constructor
    · have := abs_sub_abs_le_abs_sub z.im w.im; simp only [ν]; linarith
    · have := le_abs_self (z.re - w.re); linarith
  have hκ : 0 < π - ν := by linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := w)
    (F := fun z (t : ℝ) ↦
      cexp (-(I * z * halfPt t)) * halfPt t ^ m / Complex.sinh (π * halfPt t))
    (F' := fun z (t : ℝ) ↦
      -I * (cexp (-(I * z * halfPt t)) * halfPt t ^ (m + 1) / Complex.sinh (π * halfPt t)))
    (bound := fun t ↦ 2 * Real.exp ((w.re + ε) / 2) *
      ((|t| + 1) ^ (m + 1) * Real.exp (-((π - ν) * |t|))))
    (ball_mem_nhds w hε)
    (Eventually.of_forall fun z ↦ (n63_f_continuous_J_integrand z m).aestronglyMeasurable)
    (n63_f_integrable_J hw m)
    ((continuous_const.mul (n63_f_continuous_J_integrand w (m + 1))).aestronglyMeasurable)
    (Eventually.of_forall fun t z hz ↦ by
      obtain ⟨hz1, hz2⟩ := hball z hz
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact n63_f_norm_J_integrand_le hz1 hz2 (m + 1) t)
    ((n63_f_integrable_pow_exp hκ (m + 1)).const_mul _)
    (Eventually.of_forall fun t z _ ↦ by
      have h1 : HasDerivAt (fun z ↦ -(I * z * halfPt t)) (-(I * halfPt t)) z := by
        convert hasDerivAt_mul_const (-(I * halfPt t)) using 1
        ext z; ring
      refine (((HasDerivAt.cexp h1).mul_const (halfPt t ^ m)).div_const _).congr_deriv ?_
      ring)
  have e : (∫ t : ℝ, -I * (cexp (-(I * w * halfPt t)) * halfPt t ^ (m + 1) /
      Complex.sinh (π * halfPt t))) = -I * n63_f_J (m + 1) w := by
    rw [integral_const_mul]; rfl
  rw [e] at key
  exact key.2

lemma n63_f_one_add_exp_ne {w : ℂ} (hw : |w.im| < π) : 1 + cexp w ≠ 0 :=
  slitPlane_ne_zero (one_add_exp_mem_slitPlane hw)

/-- **`J_0(w) = 2i·L₀(w) = −2i·e^w/(1 + e^w)`** for `|Im w| < π`. -/
theorem n63_f_J_zero {w : ℂ} (hw : |w.im| < π) : n63_f_J 0 w = 2 * I * n63_f_L0 w := by
  have h := sinhK_mul_one_add_exp (a := 1) (c := 1 / 2) (w := w) (by simp) (by norm_num)
    (by simp; norm_num) (by simpa using hw)
  simp only [div_one] at h
  have e : n63_f_J 0 w = sinhK 1 w (1 / 2) := by
    simp only [n63_f_J, sinhK, pow_zero, mul_one]
  rw [e, n63_f_L0]
  have hne := n63_f_one_add_exp_ne hw
  field_simp
  linear_combination h

/-- `L₀⁽ⁿ⁾(w) = (−i)ⁿ·J_n(w)/(2i)` on the strip `|Im w| < π`. -/
theorem n63_f_iteratedDeriv_L0_eq_J (n : ℕ) {w : ℂ} (hw : |w.im| < π) :
    iteratedDeriv n n63_f_L0 w = (-I) ^ n * n63_f_J n w / (2 * I) := by
  set U : Set ℂ := {z | |z.im| < π}
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  induction n generalizing w with
  | zero =>
    rw [iteratedDeriv_zero, pow_zero, one_mul, n63_f_J_zero hw]
    field_simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n n63_f_L0 =ᶠ[𝓝 w] fun z ↦ (-I) ^ n * n63_f_J n z / (2 * I) :=
      Filter.eventually_of_mem (hU.mem_nhds hw) fun z hz ↦ ih hz
    rw [hev.deriv_eq]
    have hd := ((n63_f_hasDerivAt_J hw n).const_mul ((-I) ^ n)).div_const (2 * I)
    rw [hd.deriv, pow_succ]
    ring

/-- `‖(k+1)ⁿ(−e^w)^{k+1}‖ ≤ (k+1)ⁿe^{−δ(k+1)}` for `Re w ≤ −δ`. -/
lemma n63_f_norm_T_term_le {n k : ℕ} {w : ℂ} {δ : ℝ} (hw : w.re ≤ -δ) :
    ‖((k : ℂ) + 1) ^ n * (-cexp w) ^ (k + 1)‖ ≤ ((k : ℝ) + 1) ^ n * Real.exp (-δ) ^ (k + 1) := by
  rw [norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_exp]
  have : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [this]
  gcongr

lemma n63_f_summable_T_bound (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ n * Real.exp (-δ) ^ (k + 1) := by
  have hr : ‖Real.exp (-δ)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_lt_one_iff.2 (by linarith)
  have h := (summable_pow_mul_geometric_of_norm_lt_one n hr).comp_injective
    (Nat.succ_injective)
  refine h.congr fun k ↦ ?_
  simp

lemma n63_f_hasDerivAt_T_term (n k : ℕ) (w : ℂ) :
    HasDerivAt (fun z ↦ ((k : ℂ) + 1) ^ n * (-cexp z) ^ (k + 1))
      (((k : ℂ) + 1) ^ (n + 1) * (-cexp w) ^ (k + 1)) w := by
  have h1 : HasDerivAt (fun z ↦ -cexp z) (-cexp w) w := (hasDerivAt_exp w).neg
  have h := (h1.pow (k + 1)).const_mul (((k : ℂ) + 1) ^ n)
  refine h.congr_deriv ?_
  rw [Nat.add_sub_cancel]
  push_cast
  rw [pow_succ (-cexp w) k]
  ring

/-- `T_n′ = T_{n+1}` on `Re w < 0`. -/
theorem n63_f_deriv_T (n : ℕ) {w : ℂ} (hw : w.re < 0) :
    deriv (n63_f_T n) w = n63_f_T (n + 1) w := by
  set δ := -w.re / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  set U : Set ℂ := {z | z.re < -δ}
  have hU : IsOpen U := isOpen_lt continuous_re continuous_const
  have hwU : w ∈ U := by simp only [U, Set.mem_ofPred_eq, δ]; linarith
  have h := hasSum_deriv_of_summable_norm
    (F := fun (k : ℕ) (z : ℂ) ↦ ((k : ℂ) + 1) ^ n * (-cexp z) ^ (k + 1))
    (n63_f_summable_T_bound n hδ)
    (fun k ↦ fun z _ ↦ (n63_f_hasDerivAt_T_term n k z).differentiableAt.differentiableWithinAt)
    hU (fun k z hz ↦ n63_f_norm_T_term_le (le_of_lt hz)) hwU
  have e : (fun k : ℕ ↦ deriv (fun z ↦ ((k : ℂ) + 1) ^ n * (-cexp z) ^ (k + 1)) w) =
      fun k : ℕ ↦ ((k : ℂ) + 1) ^ (n + 1) * (-cexp w) ^ (k + 1) :=
    funext fun k ↦ (n63_f_hasDerivAt_T_term n k w).deriv
  rw [e] at h
  exact h.tsum_eq.symm

lemma n63_f_L0_eq_T {w : ℂ} (hw : w.re < 0) : n63_f_L0 w = n63_f_T 0 w := by
  have hz : ‖-cexp w‖ < 1 := by
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hw
  have e : n63_f_T 0 w = ∑' k : ℕ, (-cexp w) * (-cexp w) ^ k := by
    refine tsum_congr fun k ↦ ?_
    ring
  rw [e, tsum_mul_left, tsum_geometric_of_norm_lt_one hz, n63_f_L0]
  have : (1 : ℂ) - -cexp w = 1 + cexp w := by ring
  rw [this, div_eq_mul_inv]

/-- **`L₀⁽ⁿ⁾(w) = T_n(w)`** on `Re w < 0`. -/
theorem n63_f_iteratedDeriv_L0_eq_T (n : ℕ) {w : ℂ} (hw : w.re < 0) :
    iteratedDeriv n n63_f_L0 w = n63_f_T n w := by
  set U : Set ℂ := {z | z.re < 0}
  have hU : IsOpen U := isOpen_lt continuous_re continuous_const
  induction n generalizing w with
  | zero => rw [iteratedDeriv_zero, n63_f_L0_eq_T hw]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n n63_f_L0 =ᶠ[𝓝 w] n63_f_T n :=
      Filter.eventually_of_mem (hU.mem_nhds hw) fun z hz ↦ ih hz
    rw [hev.deriv_eq, n63_f_deriv_T n hw]

end QSeries.Analytic
