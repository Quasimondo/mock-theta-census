module

public import MockTheta.N33EBase
import Mathlib.Tactic

/-!
# The product formula on the line `e^{−iδ}ℝ`, `Im X > 0`: bounds and holomorphy in `X`

See `MockTheta.N33EBase`. `n33_A X δ r` is the holomorphic form of `1/Φ_b` on the line.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N33

open MockTheta.Z9 QSeries.Analytic MockTheta.N21 MockTheta.N29

variable {X : ℂ} {δ : ℝ}

lemma n33_N_bounds (hX : 0 < X.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b X)) {s : ℝ}
    (hs : s ≤ 0) {α ρ : ℝ} (hα : Real.exp (-(π * X.im)) ≤ α) (hα1 : α < 1)
    (hρ : ‖z9_Q X‖ ≤ ρ) (hρ1 : ρ < 1) :
    Real.exp (-(α / ((1 - α) * (1 - ρ)))) ≤ ‖z9_N X (s * cexp (-(δ * I)))‖ ∧
      ‖z9_N X (s * cexp (-(δ * I)))‖ ≤ Real.exp (α / (1 - ρ)) := by
  have ha := (n33_norm_aN_le hX hδ hδ' hs).trans hα
  exact ⟨norm_qPochhammerInf_ge_exp_of_le ha hα1 hρ hρ1, norm_qPochhammerInf_le_exp_of_le ha hρ hρ1⟩

lemma n33_D_bounds (hX : 0 < X.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b X)) {s : ℝ}
    (hs : s ≤ 0) {α ρ : ℝ} (hα : Real.exp (-(z9_lam X / 2)) ≤ α) (hα1 : α < 1)
    (hρ : ‖z9_Qt X‖ ≤ ρ) (hρ1 : ρ < 1) :
    Real.exp (-(α / ((1 - α) * (1 - ρ)))) ≤ ‖z9_D X (s * cexp (-(δ * I)))‖ ∧
      ‖z9_D X (s * cexp (-(δ * I)))‖ ≤ Real.exp (α / (1 - ρ)) := by
  have ha := (n33_norm_aD_le hX hδ hδ' hs).trans hα
  exact ⟨norm_qPochhammerInf_ge_exp_of_le ha hα1 hρ hρ1, norm_qPochhammerInf_le_exp_of_le ha hρ hρ1⟩

lemma n33_exp_neg_lt_one {t : ℝ} (ht : 0 < t) : Real.exp (-t) < 1 :=
  Real.exp_lt_one_iff.2 (by linarith)

lemma n33_N_ne (hX : 0 < X.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b X)) {s : ℝ}
    (hs : s ≤ 0) : z9_N X (s * cexp (-(δ * I))) ≠ 0 := by
  have h := (n33_N_bounds hX hδ hδ' hs le_rfl (n33_exp_neg_lt_one (by positivity)) le_rfl
    (z9_norm_Q_lt_one hX)).1
  exact norm_pos_iff.1 (lt_of_lt_of_le (Real.exp_pos _) h)

lemma n33_D_ne (hX : 0 < X.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b X)) {s : ℝ}
    (hs : s ≤ 0) : z9_D X (s * cexp (-(δ * I))) ≠ 0 := by
  have h := (n33_D_bounds hX hδ hδ' hs le_rfl
    (n33_exp_neg_lt_one (by have := z9_lam_pos hX; positivity)) le_rfl
    (z9_norm_Qt_lt_one hX)).1
  exact norm_pos_iff.1 (lt_of_lt_of_le (Real.exp_pos _) h)

/-! ### Holomorphy of the products in `X` -/

lemma n33_isOpen_upper : IsOpen {X : ℂ | 0 < X.im} := isOpen_lt continuous_const continuous_im

lemma n33_differentiableAt_N (hX : 0 < X.im) (y : ℂ) :
    DifferentiableAt ℂ (fun X' ↦ z9_N X' y) X := by
  have hU := n33_isOpen_upper
  have hb : DifferentiableOn ℂ z9_b {X : ℂ | 0 < X.im} := fun X hX ↦
    (n33_differentiableAt_b (n33_upper_slit hX)).differentiableWithinAt
  have h := differentiableOn_qPochhammerInf_comp hU (a := fun X ↦ z9_aN X y)
    (q := z9_Q) (by unfold z9_aN; fun_prop) (by unfold z9_Q; fun_prop)
    fun X hX ↦ z9_norm_Q_lt_one hX
  exact h.differentiableAt (hU.mem_nhds hX)

lemma n33_differentiableAt_D (hX : 0 < X.im) (y : ℂ) :
    DifferentiableAt ℂ (fun X' ↦ z9_D X' y) X := by
  have hU := n33_isOpen_upper
  have hb : DifferentiableOn ℂ (fun X ↦ (z9_b X)⁻¹) {X : ℂ | 0 < X.im} := fun X hX ↦
    ((n33_differentiableAt_b (n33_upper_slit hX)).inv (z9_b_ne_zero hX)).differentiableWithinAt
  have hi : DifferentiableOn ℂ (fun X : ℂ ↦ X⁻¹) {X : ℂ | 0 < X.im} := fun X hX ↦
    (differentiableAt_inv (z9_ne_zero hX)).differentiableWithinAt
  have h := differentiableOn_qPochhammerInf_comp hU (a := fun X ↦ z9_aD X y)
    (q := z9_Qt) (by unfold z9_aD; simp only [div_eq_mul_inv]; fun_prop)
    (by unfold z9_Qt; simp only [div_eq_mul_inv]; fun_prop) fun X hX ↦ z9_norm_Qt_lt_one hX
  exact h.differentiableAt (hU.mem_nhds hX)

lemma n33_differentiableAt_K0 (hX : 0 < X.im) : DifferentiableAt ℂ z9_K0 X := by
  have hU := n33_isOpen_upper
  have hs : -I * X ∈ slitPlane := Or.inl (by simp [mul_re]; exact hX)
  have hc : DifferentiableAt ℂ (fun X : ℂ ↦ (-I * X) ^ (1 / 2 : ℂ)) X :=
    (differentiableAt_id.const_mul (-I)).cpow_const (by simpa using hs)
  have hc0 : (-I * X) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push_neg
    intro h; exact absurd h (slitPlane_ne_zero hs)
  have hQt : DifferentiableAt ℂ (fun X ↦ qPochhammerInf (z9_Qt X) (z9_Qt X)) X := by
    have hi : DifferentiableOn ℂ (fun X : ℂ ↦ X⁻¹) {X : ℂ | 0 < X.im} := fun X hX ↦
      (differentiableAt_inv (z9_ne_zero hX)).differentiableWithinAt
    have h := differentiableOn_qPochhammerInf_comp hU (a := z9_Qt) (q := z9_Qt)
      (by unfold z9_Qt; simp only [div_eq_mul_inv]; fun_prop)
      (by unfold z9_Qt; simp only [div_eq_mul_inv]; fun_prop) fun X hX ↦ z9_norm_Qt_lt_one hX
    exact h.differentiableAt (hU.mem_nhds hX)
  have hQ : DifferentiableAt ℂ (fun X ↦ qPochhammerInf (z9_Q X) (z9_Q X)) X := by
    have h := differentiableOn_qPochhammerInf_comp hU (a := z9_Q) (q := z9_Q)
      (by unfold z9_Q; fun_prop) (by unfold z9_Q; fun_prop) fun X hX ↦ z9_norm_Q_lt_one hX
    exact h.differentiableAt (hU.mem_nhds hX)
  unfold z9_K0
  exact (((differentiableAt_const _).div hc hc0).mul hQt).div hQ (z9_Q_inf_ne_zero hX)

lemma n33_K0_ne (hX : 0 < X.im) : z9_K0 X ≠ 0 := by
  have hs : -I * X ∈ slitPlane := Or.inl (by simp [mul_re]; exact hX)
  have hc0 : (-I * X) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push_neg
    intro h; exact absurd h (slitPlane_ne_zero hs)
  have hQt : qPochhammerInf (z9_Qt X) (z9_Qt X) ≠ 0 :=
    qPochhammerInf_ne_zero _ (z9_norm_Qt_lt_one hX) fun i h ↦ by
      have h1 := congrArg norm h
      rw [norm_mul, norm_pow, norm_one, ← pow_succ'] at h1
      exact absurd h1 (pow_lt_one₀ (norm_nonneg _) (z9_norm_Qt_lt_one hX)
        (Nat.succ_ne_zero i)).ne
  unfold z9_K0
  exact div_ne_zero (mul_ne_zero (div_ne_zero one_ne_zero hc0) hQt) (z9_Q_inf_ne_zero hX)

/-! ### The holomorphic form of `1/Φ_b` on the line -/

/-- `1/Φ_b(y)` on the line `y = r·e^{−iδ}`, `Im X > 0`: `D(y)/N(y)` for `r ≤ 0` and, by the
inversion relation, `N(−y)/(K₀e^{πiy²}D(−y))` for `r > 0`. -/
def n33_A (X : ℂ) (δ r : ℝ) : ℂ :=
  if r ≤ 0 then z9_D X (r * cexp (-(δ * I))) / z9_N X (r * cexp (-(δ * I)))
  else z9_N X (-(r * cexp (-(δ * I)))) /
    (z9_K0 X * cexp (π * I * (r * cexp (-(δ * I))) ^ 2) * z9_D X (-(r * cexp (-(δ * I)))))

lemma n33_neg_line (r δ : ℝ) : -((r : ℂ) * cexp (-(δ * I))) = ((-r : ℝ) : ℂ) * cexp (-(δ * I)) :=
  by push_cast; ring

lemma n33_differentiableAt_A (hX : 0 < X.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b X))
    (r : ℝ) : DifferentiableAt ℂ (fun X' ↦ n33_A X' δ r) X := by
  unfold n33_A
  split_ifs with hr
  · exact (n33_differentiableAt_D hX _).div (n33_differentiableAt_N hX _)
      (n33_N_ne hX hδ hδ' hr)
  · have hD := n33_D_ne hX hδ hδ' (s := -r) (by linarith)
    rw [← n33_neg_line] at hD
    exact (n33_differentiableAt_N hX _).div (((n33_differentiableAt_K0 hX).mul
      (differentiableAt_const _)).mul (n33_differentiableAt_D hX _))
      (mul_ne_zero (mul_ne_zero (n33_K0_ne hX) (Complex.exp_ne_zero _)) hD)

lemma n33_measurable_A (hX : 0 < X.im) (δ : ℝ) : Measurable (n33_A X δ) := by
  have hN : Continuous (fun y ↦ z9_N X y) := (z9_differentiable_N hX).continuous
  have hD : Continuous (fun y ↦ z9_D X y) := (z9_differentiable_D hX).continuous
  unfold n33_A
  refine Measurable.ite measurableSet_Iic ?_ ?_
  · exact (hD.comp (by fun_prop)).measurable.div (hN.comp (by fun_prop)).measurable
  · exact (hN.comp (by fun_prop)).measurable.div
      ((((continuous_const.mul (by fun_prop)).mul (hD.comp (by fun_prop)))).measurable)

/-- On the line, `g_u(y) = e^{−πiy² + 2πuy}·A(r)` for almost every `r`. -/
lemma n33_g_ae (hX : 0 < X.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b X)) (u : ℂ) :
    ∀ᵐ r : ℝ, n21_g X u (r * cexp (-(δ * I))) =
      cexp (-(π * I * (0 + r * cexp (-(δ * I))) ^ 2) + 2 * π * u * (0 + r * cexp (-(δ * I)))) *
        n33_A X δ r := by
  filter_upwards [n29_ae_N_ne_zero hX (Complex.exp_ne_zero (-(δ * I)))] with r hN
  rw [zero_add, n21_g, z9_Phi, div_div_eq_mul_div, mul_div_assoc, n33_A]
  congr 1
  split_ifs with hr
  · rfl
  set y := (r : ℂ) * cexp (-(δ * I))
  have hN' := n33_N_ne hX hδ hδ' (s := -r) (by linarith)
  have hD' := n33_D_ne hX hδ hδ' (s := -r) (by linarith)
  rw [← n33_neg_line] at hN' hD'
  have hinv := z9_inversion hX y
  have hK := n33_K0_ne hX
  have hE := Complex.exp_ne_zero (π * I * y ^ 2)
  rw [div_eq_div_iff hN (mul_ne_zero (mul_ne_zero hK hE) hD')]
  linear_combination -hinv

/-- `|e^{πiy²}| ≥ 1` on the line `y = r·e^{−iδ}`, `0 < δ < π/2`. -/
lemma n33_norm_exp_sq_ge (hδ : 0 < δ) (hδ2 : δ < π / 2) (r : ℝ) :
    1 ≤ ‖cexp (π * I * (r * cexp (-(δ * I))) ^ 2)‖ := by
  rw [Complex.norm_exp]
  have h := n29_re_sq r δ
  have e : (π * I * (r * cexp (-(δ * I))) ^ 2).re = π * Real.sin (2 * δ) * r ^ 2 := by
    have : (π * I * (r * cexp (-(δ * I))) ^ 2) = -(-(π * I * (r * cexp (-(δ * I))) ^ 2)) := by
      ring
    rw [this, neg_re, h]; ring
  rw [e]
  have := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2 * δ by linarith) (by linarith)
  exact Real.one_le_exp (by have := Real.pi_pos; positivity)

end MockTheta.N33
