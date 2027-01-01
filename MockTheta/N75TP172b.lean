module

public import MockTheta.N75TP172a
import Mathlib.Tactic

/-!
# v178 Lemma P172 (d), sharp power: one residue class of factors

For `x_k = x₀ + kh`, `0 < x₀ ≤ h ≤ 1`, compare `h·Σ_{k<K} log ‖1 − we^{−x_k}‖` with
`F_w(x_K) − F_w(0)`, `F_w(x) = Re Li₂(we^{−x})`:

* `n75_t_class_ns_le`, `n75_t_class_ns_ge`: if `‖1 − we^{−s}‖ ≥ δ` for `s ≥ 0`, the error is
  `O(h/δ + h log(1/δ))` in both directions;
* `n75_t_class_sing_le`: for `‖w‖ = 1` the upper error is `h(1 + log 2 + log(2/x₀))` plus
  `−(h/2)log(1 − e^{−x_K})`, which tends to `0`;
* `n75_t_class_mid_ge`: for `w = 1`, `x₀ = h/2`, the sum is `≥ F_1(Kh) − F_1(0)`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.V189

/-- `log ‖1 − we^{−x}‖`. -/
def n75_t_f (w : ℂ) (x : ℝ) : ℝ := Real.log ‖1 - w * (Real.exp (-x) : ℂ)‖

lemma n75_t_F_hasDeriv {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∀ x : ℝ, 0 < x → HasDerivAt (n75_t_F w) (n75_t_f w x) x :=
  fun _ hx ↦ n75_t_F_deriv hw hx

lemma n75_t_norm_le_two {w : ℂ} (hw : ‖w‖ ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    ‖1 - w * (Real.exp (-x) : ℂ)‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  have := n75_t_norm_we hw hx
  rw [norm_one]; linarith

lemma n75_t_f_le {w : ℂ} (hw : ‖w‖ ≤ 1) {x : ℝ} (hx : 0 ≤ x) : n75_t_f w x ≤ Real.log 2 := by
  unfold n75_t_f
  rcases eq_or_lt_of_le (norm_nonneg (1 - w * (Real.exp (-x) : ℂ))) with h | h
  · rw [← h, Real.log_zero]; positivity
  · exact Real.log_le_log h (n75_t_norm_le_two hw hx)

/-- `Σ_{k<K} e^{−(x₀+kh)} ≤ 1 + 1/h`. -/
lemma n75_t_geom_le {x₀ h : ℝ} (hx₀ : 0 ≤ x₀) (hh : 0 < h) (K : ℕ) :
    ∑ k ∈ range K, Real.exp (-(x₀ + k * h)) ≤ 1 + 1 / h := by
  have hq0 : 0 < Real.exp (-h) := Real.exp_pos _
  have hq1 : Real.exp (-h) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  calc ∑ k ∈ range K, Real.exp (-(x₀ + k * h)) ≤ ∑ k ∈ range K, Real.exp (-h) ^ k := by
        refine sum_le_sum fun k _ ↦ ?_
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (by nlinarith)
    _ ≤ (1 - Real.exp (-h))⁻¹ := by
        rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
        have : 0 < (1 - Real.exp (-h))⁻¹ := inv_pos.2 (by linarith)
        have : 0 < Real.exp (-h) ^ K := pow_pos hq0 K
        nlinarith
    _ ≤ 1 + 1 / h := by rw [← one_div]; exact one_div_one_sub_exp_neg_le hh

/-- The error terms `e_k = e^{−x_k}h/δ` sum to at most `2/δ` after multiplying by `h`. -/
lemma n75_t_err_sum {x₀ h δ : ℝ} (hx₀ : 0 ≤ x₀) (hh : 0 < h) (hh1 : h ≤ 1) (hδ : 0 < δ)
    (K : ℕ) : h * ∑ k ∈ range K, Real.exp (-(x₀ + k * h)) * h / δ ≤ h * (2 / δ) := by
  have h1 := n75_t_geom_le hx₀ hh K
  have e : ∑ k ∈ range K, Real.exp (-(x₀ + k * h)) * h / δ =
      (∑ k ∈ range K, Real.exp (-(x₀ + k * h))) * (h / δ) := by
    rw [sum_mul]; refine sum_congr rfl fun k _ ↦ by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  have h2 : (∑ k ∈ range K, Real.exp (-(x₀ + k * h))) * h ≤ 2 := by
    have := mul_le_mul_of_nonneg_right h1 hh.le
    rw [add_mul, one_div, inv_mul_cancel₀ hh.ne'] at this
    linarith
  rw [show (∑ k ∈ range K, Real.exp (-(x₀ + k * h))) * (h / δ) =
    ((∑ k ∈ range K, Real.exp (-(x₀ + k * h))) * h) / δ by ring]
  exact div_le_div_of_nonneg_right h2 hδ.le

/-- **Nonsingular class, upper bound.** -/
theorem n75_t_class_ns_le {w : ℂ} (hw : ‖w‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlow : ∀ s : ℝ, 0 ≤ s → δ ≤ ‖1 - w * (Real.exp (-s) : ℂ)‖) {x₀ h : ℝ} (hx₀ : 0 < x₀)
    (hxh : x₀ ≤ h) (hh1 : h ≤ 1) (K : ℕ) :
    h * ∑ k ∈ range K, n75_t_f w (x₀ + k * h) ≤
      n75_t_F w (x₀ + K * h) - n75_t_F w 0 + h * (2 / δ + Real.log (1 / δ)) := by
  have hh : 0 < h := lt_of_lt_of_le hx₀ hxh
  have hc := n75_t_F_cont hw
  have hL := lip_sum_le (F := n75_t_F w) (f := n75_t_f w) (x₀ := x₀) (h := h)
    (fun x hx ↦ n75_t_F_deriv hw (by linarith)) (hc.mono fun x hx ↦ le_trans hx₀.le hx) hh
    (fun k ↦ Real.exp (-(x₀ + k * h)) * h / δ) K (fun k _ x hx ↦ by
      have hk0 : 0 ≤ x₀ + k * h := by positivity
      have := abs_log_norm_one_sub_mul_exp_sub_le hw hδ hlow hk0 hx.1.le
      have h2 : Real.exp (-(x₀ + k * h)) * (x - (x₀ + k * h)) / δ ≤
          Real.exp (-(x₀ + k * h)) * h / δ := by
        refine div_le_div_of_nonneg_right ?_ hδ.le
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith [hx.2]
      unfold n75_t_f
      linarith [(abs_le.1 this).2])
  have hE := n75_t_err_sum hx₀.le hh hh1 hδ K
  have hS := primStep_ge (F := n75_t_F w) (f := n75_t_f w) (c := Real.log δ) hx₀.le
    (hc.mono Set.Icc_subset_Ici_self) (fun x hx ↦ n75_t_F_deriv hw hx.1)
    (fun x hx ↦ Real.log_le_log hδ (hlow x hx.1.le))
  have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  have hl : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have h4 : x₀ * Real.log (1 / δ) ≤ h * Real.log (1 / δ) := mul_le_mul_of_nonneg_right hxh hl
  rw [hlog] at h4
  rw [mul_add, hlog]
  linarith

/-- **Nonsingular class, lower bound.** -/
theorem n75_t_class_ns_ge {w : ℂ} (hw : ‖w‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ s : ℝ, 0 ≤ s → δ ≤ ‖1 - w * (Real.exp (-s) : ℂ)‖) {x₀ h : ℝ} (hx₀ : 0 < x₀)
    (hxh : x₀ ≤ h) (hh1 : h ≤ 1) (K : ℕ) :
    n75_t_F w (x₀ + K * h) - n75_t_F w 0 - h * (2 / δ + Real.log 2) ≤
      h * ∑ k ∈ range K, n75_t_f w (x₀ + k * h) := by
  have hh : 0 < h := lt_of_lt_of_le hx₀ hxh
  have hc := n75_t_F_cont hw
  have hL := lip_sum_ge (F := n75_t_F w) (f := n75_t_f w) (x₀ := x₀) (h := h)
    (fun x hx ↦ n75_t_F_deriv hw (by linarith)) (hc.mono fun x hx ↦ le_trans hx₀.le hx) hh
    (fun k ↦ Real.exp (-(x₀ + k * h)) * h / δ) K (fun k _ x hx ↦ by
      have hk0 : 0 ≤ x₀ + k * h := by positivity
      have := abs_log_norm_one_sub_mul_exp_sub_le hw hδ hlow hk0 hx.1.le
      have h2 : Real.exp (-(x₀ + k * h)) * (x - (x₀ + k * h)) / δ ≤
          Real.exp (-(x₀ + k * h)) * h / δ := by
        refine div_le_div_of_nonneg_right ?_ hδ.le
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith [hx.2]
      unfold n75_t_f
      linarith [(abs_le.1 this).1])
  have hE := n75_t_err_sum hx₀.le hh hh1 hδ K
  have hS := primStep_le (F := n75_t_F w) (f := n75_t_f w) (c := Real.log 2) hx₀.le
    (hc.mono Set.Icc_subset_Ici_self) (fun x hx ↦ n75_t_F_deriv hw hx.1)
    (fun x hx ↦ n75_t_f_le hw hx.1.le)
  have h4 : x₀ * Real.log 2 ≤ h * Real.log 2 :=
    mul_le_mul_of_nonneg_right hxh (Real.log_nonneg (by norm_num))
  rw [mul_add]
  linarith

lemma n75_t_norm_one_sub_exp {x : ℝ} (hx : 0 < x) :
    ‖1 - (1 : ℂ) * (Real.exp (-x) : ℂ)‖ = 1 - Real.exp (-x) := by
  rw [one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg]
  have := Real.exp_lt_one_iff.2 (by linarith : -x < 0); linarith

lemma n75_t_G_deriv : ∀ x : ℝ, 0 < x →
    HasDerivAt (n75_t_F 1) (Real.log (1 - Real.exp (-x))) x := fun x hx ↦
  (n75_t_F_deriv (by simp) hx).congr_deriv (by rw [n75_t_norm_one_sub_exp hx])

/-- **Singular class, upper bound** (`‖w‖ = 1`). -/
theorem n75_t_class_sing_le {w : ℂ} (hw : ‖w‖ = 1) {x₀ h : ℝ} (hx₀ : 0 < x₀)
    (hxh : x₀ ≤ h) (hh1 : h ≤ 1) (K : ℕ) :
    h * ∑ k ∈ range K, n75_t_f w (x₀ + k * h) ≤
      n75_t_F w (x₀ + K * h) - n75_t_F w 0 + h * (1 + Real.log 2 + Real.log (2 / x₀)) -
        h / 2 * Real.log (1 - Real.exp (-(x₀ + K * h))) := by
  have hh : 0 < h := lt_of_lt_of_le hx₀ hxh
  have hx1 : x₀ ≤ 1 := hxh.trans hh1
  have hw' : ‖w‖ ≤ 1 := hw.le
  have hG1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  obtain ⟨hr0, hr⟩ := log_norm_one_sub_mul_exp_sub hw
  have hU := unimodal_sum_le (F := n75_t_F w) (f := n75_t_f w) (G := n75_t_F 1)
    (g := fun x ↦ Real.log (1 - Real.exp (-x))) (x₀ := x₀) (h := h)
    (n75_t_F_hasDeriv hw') (n75_t_F_cont hw') n75_t_G_deriv (n75_t_F_cont hG1)
    concaveOn_log_one_sub_exp (fun x hx ↦ hr0 x hx) (fun x y hx hxy ↦ hr x y hx hxy) hx₀ hxh K
  have hP := prim_log_one_sub_exp_le n75_t_G_deriv (n75_t_F_cont hG1) hx₀ hx1
  have hf := n75_t_f_le hw' hx₀.le
  set L := Real.log (2 / x₀) with hLd
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hx₀]; linarith)
  have hgL := neg_log_one_sub_exp_le hx₀ hx1
  have hg0 : Real.log (1 - Real.exp (-x₀)) ≤ 0 :=
    Real.log_nonpos (by have := Real.exp_lt_one_iff.2 (by linarith : -x₀ < 0); linarith)
      (by have := Real.exp_pos (-x₀); linarith)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have key : (n75_t_F 1 0 - n75_t_F 1 x₀) + (h - x₀) * n75_t_f w x₀ +
      (x₀ - h / 2) * Real.log (1 - Real.exp (-x₀)) ≤ h * (1 + Real.log 2 + L) := by
    have h1 : (h - x₀) * n75_t_f w x₀ ≤ h * Real.log 2 := by
      calc (h - x₀) * n75_t_f w x₀ ≤ (h - x₀) * Real.log 2 :=
            mul_le_mul_of_nonneg_left hf (by linarith)
        _ ≤ h * Real.log 2 := by nlinarith
    rcases le_total (h / 2) x₀ with hc | hc
    · have h2 : (x₀ - h / 2) * Real.log (1 - Real.exp (-x₀)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hg0
      have h3 : x₀ * (1 + L) ≤ h * (1 + L) := mul_le_mul_of_nonneg_right hxh (by linarith)
      nlinarith
    · have h2 : (x₀ - h / 2) * Real.log (1 - Real.exp (-x₀)) ≤ (h / 2 - x₀) * L := by
        nlinarith
      nlinarith
  linarith

/-- **The class `w = 1` of the denominator, lower bound** (midpoint rule). -/
theorem n75_t_class_mid_ge {h : ℝ} (hh : 0 < h) (K : ℕ) :
    n75_t_F 1 (K * h) - n75_t_F 1 0 ≤ h * ∑ k ∈ range K, n75_t_f 1 (h / 2 + k * h) := by
  have hG1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have hM := concave_midpoint_sum concaveOn_log_one_sub_exp n75_t_G_deriv (n75_t_F_cont hG1) hh K
  refine hM.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  have hp : 0 < h / 2 + k * h := by positivity
  rw [n75_t_f, n75_t_norm_one_sub_exp hp, show ((k : ℝ) + 1 / 2) * h = h / 2 + k * h by ring]

end MockTheta.N75
