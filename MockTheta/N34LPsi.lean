module

public import MockTheta.N34LDefs
public import QSeries.Analytic.LineStrip
public import MockTheta.N33EBound
public import QSeries.Analytic.QPochhammerExpLower
import Mathlib.Tactic

/-!
# v35 §1: the integrand of `J_k` for `Im x > 0` as a meromorphic function

Fixed `x` with `Im x > 0`, `b = z9_b x`, coordinates `y = i(μb + ν/b)` (`z9_cM`, `z9_cN`).

* `n34_l_Psi x y`: `1/Φ_b(y)` as a function holomorphic off the poles: `D(y)/N(y)` if `N(y) ≠ 0`,
  else (inversion relation) `e^{−πiy²}N(−y)/(K₀D(−y))`. It is holomorphic at every `y` with
  `μ(y) > −½` or `ν(y) > −½` (`n34_l_Psi_diff_coord`), in particular above the height of `−c_b`
  for every admissible direction (`n34_l_coord_of_ht`).
* `n34_l_Psi_le_left`, `n34_l_Psi_le_right`: `|Ψ| ≤ C` on `{μ ≥ 0, ν ≤ 0}` and
  `|Ψ(y)| ≤ C|e^{−πiy²}|` on `{μ ≤ 0, ν ≥ 0}` (the far parts of Lemma E′).
* `n34_l_f x c₀ v y = e^{−πiy² + 2πvy}·Ψ(y)/(1 + e^{2πy/b}/w̃)`, `w̃ = e^{2πic₀/x}`: the integrand
  of `J_k`; `n34_l_far`: a Gaussian bound in sectors far out to the left or to the right.
* `n34_l_J x c₀ δ h₀ v`: the integral of `n34_l_f` along `e^{−iδ}(ih₀ + ℝ)`; it equals
  `n33_m_Jup x c₀ δ h₀ v` (`n34_l_Jup_eq`), the kernel integral with `Φ_b` by its product.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N34

open MockTheta.Z9 MockTheta.N21 MockTheta.N28 MockTheta.N33 QSeries.Analytic

variable {x : ℂ}

/-! ### `1/Φ_b` off its poles -/

/-- `1/Φ_b(y)` for `Im x > 0`, holomorphic off the poles: `D(y)/N(y)` if `N(y) ≠ 0`, and
`e^{−πiy²}N(−y)/(K₀D(−y))` otherwise (inversion relation). -/
def n34_l_Psi (x y : ℂ) : ℂ :=
  if z9_N x y ≠ 0 then z9_D x y / z9_N x y
  else cexp (-(π * I * y ^ 2)) * z9_N x (-y) / (z9_K0 x * z9_D x (-y))

lemma n34_l_Psi_of_N {y : ℂ} (h : z9_N x y ≠ 0) : n34_l_Psi x y = z9_D x y / z9_N x y := by
  unfold n34_l_Psi; simp [h]

lemma n34_l_Psi_of_D (hx : 0 < x.im) {y : ℂ} (h : z9_D x (-y) ≠ 0) :
    n34_l_Psi x y = cexp (-(π * I * y ^ 2)) * z9_N x (-y) / (z9_K0 x * z9_D x (-y)) := by
  unfold n34_l_Psi
  split_ifs with hN
  · have hinv := z9_inversion hx y
    have hK := n33_K0_ne hx
    rw [div_eq_div_iff hN (mul_ne_zero hK h)]
    have hE : cexp (π * I * y ^ 2) * cexp (-(π * I * y ^ 2)) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination (-cexp (-(π * I * y ^ 2))) * hinv -
      (z9_K0 x * z9_D x y * z9_D x (-y)) * hE
  · rfl

/-- `Ψ = 1/Φ_b` wherever `N ≠ 0`. -/
lemma n34_l_Psi_eq_inv {y : ℂ} (h : z9_N x y ≠ 0) : n34_l_Psi x y = (z9_Phi x y)⁻¹ := by
  rw [n34_l_Psi_of_N h, z9_Phi, inv_div]

lemma n34_l_Psi_diff (hx : 0 < x.im) {y : ℂ} (h : z9_N x y ≠ 0 ∨ z9_D x (-y) ≠ 0) :
    DifferentiableAt ℂ (n34_l_Psi x) y := by
  have hN := z9_differentiable_N hx
  have hD := z9_differentiable_D hx
  rcases h with h | h
  · have ev : ∀ᶠ z in 𝓝 y, z9_N x z ≠ 0 := hN.continuous.continuousAt.eventually_ne h
    refine ((hD y).div (hN y) h).congr_of_eventuallyEq ?_
    filter_upwards [ev] with z hz
    exact n34_l_Psi_of_N hz
  · have hc : ContinuousAt (fun z ↦ z9_D x (-z)) y :=
      (hD.continuous.comp continuous_neg).continuousAt
    have ev : ∀ᶠ z in 𝓝 y, z9_D x (-z) ≠ 0 := hc.eventually_ne h
    have hK := n33_K0_ne hx
    have hd1 : DifferentiableAt ℂ (fun z ↦ z9_N x (-z)) y :=
      (hN (-y)).comp y differentiableAt_id.neg
    have hd2 : DifferentiableAt ℂ (fun z ↦ z9_D x (-z)) y :=
      (hD (-y)).comp y differentiableAt_id.neg
    refine ((((by fun_prop : DifferentiableAt ℂ (fun z ↦ cexp (-(π * I * z ^ 2))) y).mul hd1).div
      ((differentiableAt_const _).mul hd2) (mul_ne_zero hK h))).congr_of_eventuallyEq ?_
    filter_upwards [ev] with z hz
    exact n34_l_Psi_of_D hx hz

/-! ### Coordinates and heights -/

lemma n34_l_cM_add (y z : ℂ) : z9_cM x (y + z) = z9_cM x y + z9_cM x z := by
  simp only [z9_cM, mul_add, add_re]; ring

lemma n34_l_cN_add (y z : ℂ) : z9_cN x (y + z) = z9_cN x y + z9_cN x z := by
  simp only [z9_cN, add_div, add_re]; ring

lemma n34_l_cM_smul (r : ℝ) (y : ℂ) : z9_cM x (r * y) = r * z9_cM x y := by
  simp only [z9_cM, mul_left_comm (z9_b x), re_ofReal_mul]; ring

lemma n34_l_cN_smul (r : ℝ) (y : ℂ) : z9_cN x (r * y) = r * z9_cN x y := by
  simp only [z9_cN, mul_div_assoc, re_ofReal_mul]; ring

lemma n34_l_cM_neg (y : ℂ) : z9_cM x (-y) = -z9_cM x y := by
  simp only [z9_cM, mul_neg, neg_re]; ring

lemma n34_l_cN_neg (y : ℂ) : z9_cN x (-y) = -z9_cN x y := by
  simp only [z9_cN, neg_div, neg_re]; ring

lemma n34_l_abs_cM_le (hx : 0 < x.im) (y : ℂ) :
    |z9_cM x y| ≤ ‖z9_b x‖ / x.im * ‖y‖ := by
  rw [z9_cM, abs_div, abs_neg, abs_of_pos hx, div_mul_eq_mul_div]
  gcongr
  exact (abs_re_le_norm _).trans (norm_mul_le _ _)

lemma n34_l_abs_cN_le (hx : 0 < x.im) (y : ℂ) :
    |z9_cN x y| ≤ normSq x / ‖z9_b x‖ / x.im * ‖y‖ := by
  rw [z9_cN, abs_div, abs_mul, abs_of_pos hx, abs_of_nonneg (normSq_nonneg x)]
  have h1 : |(y / z9_b x).re| ≤ ‖y‖ / ‖z9_b x‖ := by
    rw [← norm_div]; exact abs_re_le_norm _
  calc |(y / z9_b x).re| * normSq x / x.im ≤ ‖y‖ / ‖z9_b x‖ * normSq x / x.im :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (normSq_nonneg x)) hx.le
    _ = _ := by ring

lemma n34_l_N_zero (hx : 0 < x.im) {y : ℂ} (h : z9_N x y = 0) : z9_cM x y ≤ -(1 / 2) := by
  rw [← z9_pt_coord hx y] at h
  obtain ⟨k, n, hk, -⟩ := n21_a_N_eq_zero hx h
  rw [hk]; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith

lemma n34_l_D_neg_zero (hx : 0 < x.im) {y : ℂ} (h : z9_D x (-y) = 0) :
    z9_cN x y ≤ -(1 / 2) := by
  rw [← z9_pt_coord hx y, z9_neg_pt] at h
  obtain ⟨n, k, hn, -⟩ := z9_D_eq_zero hx h
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

/-- `Ψ` is holomorphic at every point with `μ > −½` or `ν > −½`. -/
lemma n34_l_Psi_diff_coord (hx : 0 < x.im) {y : ℂ}
    (h : -(1 / 2) < z9_cM x y ∨ -(1 / 2) < z9_cN x y) : DifferentiableAt ℂ (n34_l_Psi x) y := by
  refine n34_l_Psi_diff hx ?_
  rcases h with h | h
  · exact Or.inl fun h0 ↦ by linarith [n34_l_N_zero hx h0]
  · exact Or.inr fun h0 ↦ by linarith [n34_l_D_neg_zero hx h0]

lemma n34_l_ht_coord (hx : 0 < x.im) (δ : ℝ) (y : ℂ) :
    n28_ht δ y = z9_cM x y * n28_ht δ (z9_pt x 1 0) + z9_cN x y * n28_ht δ (z9_pt x 0 1) := by
  conv_lhs => rw [← z9_pt_coord hx y]
  exact n28_ht_pt x δ _ _

lemma n34_l_cb_pt (x : ℂ) : -n34_l_cb x = z9_pt x (-(1 / 2)) (-(1 / 2)) := by
  simp only [n34_l_cb, z9_pt]; push_cast; ring

lemma n34_l_AB_pos (hx : 0 < x.im) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg (z9_b x)|) :
    0 < n28_ht δ (z9_pt x 1 0) ∧ 0 < n28_ht δ (z9_pt x 0 1) :=
  n28_AB_pos hx hδ (by rwa [n33_arg_b_upper hx])

/-- A point above the height of `−c_b` has `μ > −½` or `ν > −½`. -/
lemma n34_l_coord_of_ht (hx : 0 < x.im) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x)|) {y : ℂ} (h : n28_ht δ (-n34_l_cb x) < n28_ht δ y) :
    -(1 / 2) < z9_cM x y ∨ -(1 / 2) < z9_cN x y := by
  obtain ⟨hA, hB⟩ := n34_l_AB_pos hx hδ hδ'
  rw [n34_l_ht_coord hx δ y, n34_l_ht_coord hx δ (-n34_l_cb x), n34_l_cb_pt,
    z9_cM_pt hx, z9_cN_pt hx] at h
  by_contra hc
  push Not at hc
  nlinarith [mul_le_mul_of_nonneg_right hc.1 hA.le, mul_le_mul_of_nonneg_right hc.2 hB.le]

/-! ### Bounds for `Ψ` far out -/

lemma n34_l_norm_aN (hx : 0 < x.im) (y : ℂ) :
    ‖z9_aN x y‖ = Real.exp (-(π * (2 * z9_cM x y + 1) * x.im)) := by
  conv_lhs => rw [← z9_pt_coord hx y]
  exact z9_norm_aN hx _ _

lemma n34_l_norm_aD (hx : 0 < x.im) (y : ℂ) :
    ‖z9_aD x y‖ = Real.exp (z9_lam x * (z9_cN x y - 1 / 2)) := by
  conv_lhs => rw [← z9_pt_coord hx y]
  exact z9_norm_aD hx _ _

lemma n34_l_aN_le (hx : 0 < x.im) {y : ℂ} (h : 0 ≤ z9_cM x y) :
    ‖z9_aN x y‖ ≤ Real.exp (-(π * x.im)) := by
  rw [n34_l_norm_aN hx]
  have := mul_nonneg (mul_nonneg Real.pi_pos.le h) hx.le
  exact Real.exp_le_exp.2 (by nlinarith)

lemma n34_l_aD_le (hx : 0 < x.im) {y : ℂ} (h : z9_cN x y ≤ 0) :
    ‖z9_aD x y‖ ≤ Real.exp (-(z9_lam x / 2)) := by
  rw [n34_l_norm_aD hx]
  exact Real.exp_le_exp.2 (by nlinarith [z9_lam_pos hx])

/-- Bounds for `N` and `D` on `{μ ≥ 0}` resp. `{ν ≤ 0}`. -/
lemma n34_l_ND_bounds (hx : 0 < x.im) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ y, 0 ≤ z9_cM x y → c ≤ ‖z9_N x y‖ ∧ ‖z9_N x y‖ ≤ C) ∧
    (∀ y, z9_cN x y ≤ 0 → c ≤ ‖z9_D x y‖ ∧ ‖z9_D x y‖ ≤ C) := by
  have h1 : Real.exp (-(π * x.im)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have h2 : Real.exp (-(z9_lam x / 2)) < 1 :=
    Real.exp_lt_one_iff.2 (by linarith [z9_lam_pos hx])
  have hQ := z9_norm_Q_lt_one hx
  have hQt := z9_norm_Qt_lt_one hx
  set α := Real.exp (-(π * x.im))
  set α' := Real.exp (-(z9_lam x / 2))
  set c := min (Real.exp (-(α / ((1 - α) * (1 - ‖z9_Q x‖)))))
    (Real.exp (-(α' / ((1 - α') * (1 - ‖z9_Qt x‖)))))
  set C := max (Real.exp (α / (1 - ‖z9_Q x‖))) (Real.exp (α' / (1 - ‖z9_Qt x‖)))
  refine ⟨c, C, lt_min (Real.exp_pos _) (Real.exp_pos _),
    lt_max_of_lt_left (Real.exp_pos _), fun y hy ↦ ⟨?_, ?_⟩, fun y hy ↦ ⟨?_, ?_⟩⟩
  · exact (min_le_left _ _).trans
      (norm_qPochhammerInf_ge_exp_of_le (n34_l_aN_le hx hy) h1 le_rfl hQ)
  · exact (norm_qPochhammerInf_le_exp_of_le (n34_l_aN_le hx hy) le_rfl hQ).trans
      (le_max_left _ _)
  · exact (min_le_right _ _).trans
      (norm_qPochhammerInf_ge_exp_of_le (n34_l_aD_le hx hy) h2 le_rfl hQt)
  · exact (norm_qPochhammerInf_le_exp_of_le (n34_l_aD_le hx hy) le_rfl hQt).trans
      (le_max_right _ _)

/-- `|Ψ| ≤ C` on `{μ ≥ 0, ν ≤ 0}`. -/
lemma n34_l_Psi_le_left (hx : 0 < x.im) : ∃ C : ℝ, 0 < C ∧
    ∀ y, 0 ≤ z9_cM x y → z9_cN x y ≤ 0 → ‖n34_l_Psi x y‖ ≤ C := by
  obtain ⟨c, C, hc, hC, hN, hD⟩ := n34_l_ND_bounds hx
  refine ⟨C / c, div_pos hC hc, fun y h1 h2 ↦ ?_⟩
  have hn := hN y h1
  have hN0 : z9_N x y ≠ 0 := norm_pos_iff.1 (hc.trans_le hn.1)
  rw [n34_l_Psi_of_N hN0, norm_div]
  exact div_le_div₀ hC.le (hD y h2).2 hc hn.1

/-- `|Ψ(y)| ≤ C|e^{−πiy²}|` on `{μ ≤ 0, ν ≥ 0}`. -/
lemma n34_l_Psi_le_right (hx : 0 < x.im) : ∃ C : ℝ, 0 < C ∧
    ∀ y, z9_cM x y ≤ 0 → 0 ≤ z9_cN x y →
      ‖n34_l_Psi x y‖ ≤ C * ‖cexp (-(π * I * y ^ 2))‖ := by
  obtain ⟨c, C, hc, hC, hN, hD⟩ := n34_l_ND_bounds hx
  have hK := n33_K0_ne hx
  refine ⟨C / (‖z9_K0 x‖ * c), div_pos hC (mul_pos (norm_pos_iff.2 hK) hc), fun y h1 h2 ↦ ?_⟩
  have hn := hN (-y) (by rw [n34_l_cM_neg]; linarith)
  have hd := hD (-y) (by rw [n34_l_cN_neg]; linarith)
  have hD0 : z9_D x (-y) ≠ 0 := norm_pos_iff.1 (hc.trans_le hd.1)
  rw [n34_l_Psi_of_D hx hD0, norm_div, norm_mul, norm_mul]
  have hk0 : 0 < ‖z9_K0 x‖ := norm_pos_iff.2 hK
  calc ‖cexp (-(π * I * y ^ 2))‖ * ‖z9_N x (-y)‖ / (‖z9_K0 x‖ * ‖z9_D x (-y)‖)
      ≤ ‖cexp (-(π * I * y ^ 2))‖ * C / (‖z9_K0 x‖ * c) := by
        gcongr
        · exact hn.2
        · exact hd.1
    _ = _ := by ring

/-! ### The kernel -/

lemma n34_l_norm_exp_b (hx : 0 < x.im) (y : ℂ) :
    ‖cexp (2 * π * y / z9_b x)‖ = Real.exp (z9_lam x * z9_cN x y) := by
  conv_lhs => rw [← z9_pt_coord hx y]
  rw [z9_two_pi_pt_b hx, norm_exp]
  congr 1
  rw [mul_add, add_re, show 2 * π * I * ((z9_cN x y : ℂ) / x) =
    2 * π * I * (z9_cN x y : ℂ) / x by ring, z9_re_div]
  simp [mul_re]

/-- `|1/(1 + u)| ≤ 2` for `|u| ≤ ½`. -/
lemma n34_l_inv_le_two {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) : ‖(1 + u)⁻¹‖ ≤ 2 := by
  have h : 1 / 2 ≤ ‖1 + u‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-u)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  rw [norm_inv]
  calc ‖1 + u‖⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h
    _ = 2 := by norm_num

/-- `|1/(1 + u)| ≤ 1` for `|u| ≥ 2`. -/
lemma n34_l_inv_le_one {u : ℂ} (hu : 2 ≤ ‖u‖) : ‖(1 + u)⁻¹‖ ≤ 1 := by
  have h : 1 ≤ ‖1 + u‖ := by
    have := norm_sub_norm_le u (-1)
    rw [norm_neg, norm_one, sub_neg_eq_add, add_comm] at this
    linarith
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ h

lemma n34_l_ker_le_two (hx : 0 < x.im) (c₀ : ℂ) {y : ℂ}
    (h : Real.exp (z9_lam x * z9_cN x y) ≤ ‖cexp (2 * π * I * c₀ / x)‖ / 2) :
    ‖n33_m_ker x c₀ y‖ ≤ 2 := by
  have hw : 0 < ‖cexp (2 * π * I * c₀ / x)‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  refine n34_l_inv_le_two ?_
  rw [norm_div, n34_l_norm_exp_b hx, div_le_iff₀ hw]
  linarith

lemma n34_l_ker_le_one (hx : 0 < x.im) (c₀ : ℂ) {y : ℂ}
    (h : 2 * ‖cexp (2 * π * I * c₀ / x)‖ ≤ Real.exp (z9_lam x * z9_cN x y)) :
    ‖n33_m_ker x c₀ y‖ ≤ 1 := by
  have hw : 0 < ‖cexp (2 * π * I * c₀ / x)‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  refine n34_l_inv_le_one ?_
  rw [norm_div, n34_l_norm_exp_b hx, le_div_iff₀ hw]
  linarith

/-- The zeros of `1 + e^{2πy/b}/w̃` are the kernel poles `s_n`. -/
lemma n34_l_ker_zero (hx : 0 < x.im) (c₀ : ℂ) {y : ℂ}
    (h0 : 1 + cexp (2 * π * y / z9_b x) / cexp (2 * π * I * c₀ / x) = 0) :
    ∃ n : ℤ, y = n34_l_s x c₀ n := by
  have hb := z9_b_ne_zero hx
  have hx0 := z9_ne_zero hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h3 : cexp (2 * π * y / z9_b x - 2 * π * I * c₀ / x - π * I) = 1 := by
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_pi_mul_I]
    have : cexp (2 * π * y / z9_b x) / cexp (2 * π * I * c₀ / x) = -1 := by
      linear_combination h0
    rw [this]; norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h3
  refine ⟨k, ?_⟩
  have e3 : 2 * π * y / z9_b x = k * (2 * π * I) + 2 * π * I * c₀ / x + π * I := by
    linear_combination hk
  have e4 : y = z9_b x / (2 * π) * (2 * π * y / z9_b x) := by field_simp
  rw [e4, e3, n34_l_s]
  field_simp
  ring

lemma n34_l_ker_diff (hx : 0 < x.im) (c₀ : ℂ) {y : ℂ} (h : ∀ n : ℤ, y ≠ n34_l_s x c₀ n) :
    DifferentiableAt ℂ (n33_m_ker x c₀) y := by
  have hb := z9_b_ne_zero hx
  have hne : 1 + cexp (2 * π * y / z9_b x) / cexp (2 * π * I * c₀ / x) ≠ 0 := fun h0 ↦ by
    obtain ⟨n, hn⟩ := n34_l_ker_zero hx c₀ h0
    exact h n hn
  unfold n33_m_ker
  exact ((differentiableAt_const _).add ((by fun_prop : DifferentiableAt ℂ
    (fun z ↦ cexp (2 * π * z / z9_b x)) y).div_const _)).inv hne

/-! ### The integrand -/

/-- The integrand of `J_k`: `e^{−πiy² + 2πvy}·Ψ(y)/(1 + e^{2πy/b}/w̃)`, `w̃ = e^{2πic₀/x}`. -/
def n34_l_f (x c₀ v y : ℂ) : ℂ :=
  cexp (-(π * I * y ^ 2) + 2 * π * v * y) * n34_l_Psi x y * n33_m_ker x c₀ y

lemma n34_l_f_diff (hx : 0 < x.im) (c₀ v : ℂ) {y : ℂ}
    (h1 : -(1 / 2) < z9_cM x y ∨ -(1 / 2) < z9_cN x y) (h2 : ∀ n : ℤ, y ≠ n34_l_s x c₀ n) :
    DifferentiableAt ℂ (n34_l_f x c₀ v) y := by
  unfold n34_l_f
  exact ((by fun_prop : DifferentiableAt ℂ (fun z ↦ cexp (-(π * I * z ^ 2) + 2 * π * v * z)) y).mul
    (n34_l_Psi_diff_coord hx h1)).mul (n34_l_ker_diff hx c₀ h2)

/-- The kernel integral `J(v) = ∫ e^{−πiy² + 2πvy}Ψ(y)/(1 + e^{2πy/b}/w̃) dy` along the line
`e^{−iδ}(ih₀ + ℝ)`. -/
def n34_l_J (x c₀ : ℂ) (δ h₀ : ℝ) (v : ℂ) : ℂ :=
  ∫ r : ℝ, n34_l_f x c₀ v (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) * cexp (-(δ * I))

/-- `J` with `Ψ` is the kernel integral `n33_m_Jup` with `Φ_b` by its product formula. -/
theorem n34_l_Jup_eq (hx : 0 < x.im) (c₀ : ℂ) (δ h₀ : ℝ) (v : ℂ) :
    n33_m_Jup x c₀ δ h₀ v = n34_l_J x c₀ δ h₀ v := by
  unfold n33_m_Jup n34_l_J
  refine integral_congr_ae ?_
  filter_upwards [n33_m_ae_N_ne_zero hx (n33_m_y0 δ h₀) (Complex.exp_ne_zero (-(δ * I)))]
    with r hr
  rw [n33_m_pt, n21_g, n34_l_f, n34_l_Psi_eq_inv hr, n33_m_ker]
  ring

/-! ### Gaussian bounds far out -/

/-- **Gaussian bound far out in a sector.** Let `v₁, v₂` be unit vectors with
`Im v₁², Im v₂², Im(v₁v₂) ≤ −σ < 0`, both pointing to the left (`μ(vᵢ) ≥ m`, `ν(vᵢ) ≤ −m`) or
both to the right (`μ(vᵢ) ≤ −m`, `ν(vᵢ) ≥ m`), `m > 0`. Then for `‖g‖ ≤ G` and `a, c ≥ 0`,
`a + c ≥ R₀`: `|f(g + av₁ + cv₂)| ≤ Ce^{−πσ(a + c)² + L(a + c)}`. -/
theorem n34_l_far_unif (hx : 0 < x.im) {v₁ v₂ : ℂ} {σ m G W₁ W₂ V : ℝ} (hσ : 0 < σ)
    (hm : 0 < m) (hG : 0 ≤ G) (hW₁ : 0 < W₁) (hW : W₁ ≤ W₂) (hv₁ : ‖v₁‖ = 1)
    (hv₂ : ‖v₂‖ = 1) (h11 : (v₁ ^ 2).im ≤ -σ)
    (h22 : (v₂ ^ 2).im ≤ -σ) (h12 : (v₁ * v₂).im ≤ -σ)
    (hdir : (m ≤ z9_cM x v₁ ∧ z9_cN x v₁ ≤ -m ∧ m ≤ z9_cM x v₂ ∧ z9_cN x v₂ ≤ -m) ∨
      (z9_cM x v₁ ≤ -m ∧ m ≤ z9_cN x v₁ ∧ z9_cM x v₂ ≤ -m ∧ m ≤ z9_cN x v₂)) :
    ∃ C L R₀ : ℝ, ∀ c₀ : ℂ, W₁ ≤ ‖cexp (2 * π * I * c₀ / x)‖ → ‖cexp (2 * π * I * c₀ / x)‖ ≤ W₂ →
      ∀ v : ℂ, ‖v‖ ≤ V → ∀ g : ℂ, ‖g‖ ≤ G → ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → R₀ ≤ a + c →
      ‖n34_l_f x c₀ v (g + a * v₁ + c * v₂)‖ ≤
        C * Real.exp (-(π * σ * (a + c) ^ 2) + L * (a + c)) := by
  have hpi := Real.pi_pos
  have hl := z9_lam_pos hx
  obtain ⟨C₁, hC₁, hL⟩ := n34_l_Psi_le_left hx
  obtain ⟨C₂, hC₂, hR⟩ := n34_l_Psi_le_right hx
  set KM := ‖z9_b x‖ / x.im * G
  set KN := normSq x / ‖z9_b x‖ / x.im * G
  set νm := Real.log (W₁ / 2) / z9_lam x
  set νp := Real.log (2 * W₂) / z9_lam x
  set R₀ := (KM + KN + |νm| + |νp|) / m
  refine ⟨2 * (C₁ + C₂) * Real.exp (2 * π * G ^ 2 + 2 * π * V * G), 4 * π * G + 2 * π * V,
    R₀, fun c₀ hc1 hc2 v hvV g hg a c ha hc hR₀ ↦ ?_⟩
  set W := ‖cexp (2 * π * I * c₀ / x)‖
  set y := g + a * v₁ + c * v₂ with hy
  have hmR : KM + KN + |νm| + |νp| ≤ m * (a + c) := by
    rw [div_le_iff₀ hm] at hR₀; linarith
  have hgM : |z9_cM x g| ≤ KM :=
    (n34_l_abs_cM_le hx g).trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have hgN : |z9_cN x g| ≤ KN :=
    (n34_l_abs_cN_le hx g).trans (mul_le_mul_of_nonneg_left hg
      (div_nonneg (div_nonneg (normSq_nonneg _) (norm_nonneg _)) hx.le))
  have hKM : 0 ≤ KM := (abs_nonneg _).trans hgM
  have hKN : 0 ≤ KN := (abs_nonneg _).trans hgN
  have eM : z9_cM x y = z9_cM x g + a * z9_cM x v₁ + c * z9_cM x v₂ := by
    rw [hy, n34_l_cM_add, n34_l_cM_add, n34_l_cM_smul, n34_l_cM_smul]
  have eN : z9_cN x y = z9_cN x g + a * z9_cN x v₁ + c * z9_cN x v₂ := by
    rw [hy, n34_l_cN_add, n34_l_cN_add, n34_l_cN_smul, n34_l_cN_smul]
  -- the Gaussian
  have hny : ‖y‖ ≤ G + (a + c) := by
    calc ‖y‖ ≤ ‖g‖ + ‖(a : ℂ) * v₁‖ + ‖(c : ℂ) * v₂‖ := norm_add₃_le
      _ = ‖g‖ + a + c := by
        rw [norm_mul, norm_mul, hv₁, hv₂, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]; ring
      _ ≤ G + (a + c) := by linarith
  have hsq : (y ^ 2).im ≤ G ^ 2 + 2 * G * (a + c) - σ * (a + c) ^ 2 := by
    have e : y ^ 2 = g ^ 2 + 2 * g * (a * v₁ + c * v₂) +
        ((a ^ 2 : ℝ) * v₁ ^ 2 + ((2 * a * c : ℝ) : ℂ) * (v₁ * v₂) + (c ^ 2 : ℝ) * v₂ ^ 2) := by
      rw [hy]; push_cast; ring
    have i1 : (g ^ 2).im ≤ G ^ 2 := by
      calc (g ^ 2).im ≤ ‖g ^ 2‖ := im_le_norm _
        _ = ‖g‖ ^ 2 := norm_pow _ _
        _ ≤ G ^ 2 := by gcongr
    have i2 : (2 * g * (a * v₁ + c * v₂)).im ≤ 2 * G * (a + c) := by
      calc (2 * g * (a * v₁ + c * v₂)).im ≤ ‖2 * g * (a * v₁ + c * v₂)‖ := im_le_norm _
        _ ≤ 2 * ‖g‖ * (‖(a : ℂ) * v₁‖ + ‖(c : ℂ) * v₂‖) := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat]
          gcongr; exact norm_add_le _ _
        _ = 2 * ‖g‖ * (a + c) := by
          rw [norm_mul, norm_mul, hv₁, hv₂, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]; ring
        _ ≤ 2 * G * (a + c) := by gcongr
    have i3 : (((a ^ 2 : ℝ) : ℂ) * v₁ ^ 2 + ((2 * a * c : ℝ) : ℂ) * (v₁ * v₂) +
        ((c ^ 2 : ℝ) : ℂ) * v₂ ^ 2).im ≤ -(σ * (a + c) ^ 2) := by
      simp only [add_im, im_ofReal_mul]
      have : 0 ≤ a * c := mul_nonneg ha hc
      nlinarith [mul_le_mul_of_nonneg_left h11 (sq_nonneg a),
        mul_le_mul_of_nonneg_left h22 (sq_nonneg c), mul_le_mul_of_nonneg_left h12 this]
    rw [e, add_im, add_im]
    linarith
  have hlin : (2 * π * v * y).re ≤ 2 * π * V * (G + (a + c)) := by
    calc (2 * π * v * y).re ≤ ‖2 * π * v * y‖ := re_le_norm _
      _ = 2 * π * ‖v‖ * ‖y‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hpi.le]
      _ ≤ 2 * π * ‖v‖ * (G + (a + c)) := by gcongr
      _ ≤ 2 * π * V * (G + (a + c)) := by
        have : 0 ≤ G + (a + c) := by linarith [norm_nonneg y]
        gcongr
  have hs : 0 ≤ a + c := add_nonneg ha hc
  have hfin : ∀ s : ℝ, 1 ≤ s → s ≤ 2 →
      π * s * (y ^ 2).im + (2 * π * v * y).re ≤ 2 * π * G ^ 2 + 2 * π * V * G +
        (-(π * σ * (a + c) ^ 2) + (4 * π * G + 2 * π * V) * (a + c)) := by
    intro s hs1 hs2
    have h1 : π * s * (y ^ 2).im ≤ π * s * (G ^ 2 + 2 * G * (a + c) - σ * (a + c) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h2 : π * s * (G ^ 2 + 2 * G * (a + c) - σ * (a + c) ^ 2) ≤
        2 * π * G ^ 2 + 4 * π * G * (a + c) - π * σ * (a + c) ^ 2 := by
      have B0 : 0 ≤ (s - 1) * (σ * (a + c) ^ 2) := by
        have := sq_nonneg (a + c)
        exact mul_nonneg (by linarith) (by positivity)
      have A0 : (s - 2) * (G ^ 2 + 2 * G * (a + c)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have A := mul_nonpos_of_nonneg_of_nonpos hpi.le A0
      have B := mul_nonneg hpi.le B0
      linarith
    linarith
  have hexp1 : ‖cexp (-(π * I * y ^ 2) + 2 * π * v * y)‖ =
      Real.exp (π * 1 * (y ^ 2).im + (2 * π * v * y).re) := by
    rw [norm_exp]; congr 1
    simp only [add_re, neg_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hexp2 : ‖cexp (-(π * I * y ^ 2))‖ * ‖cexp (-(π * I * y ^ 2) + 2 * π * v * y)‖ =
      Real.exp (π * 2 * (y ^ 2).im + (2 * π * v * y).re) := by
    rw [← norm_mul, ← Complex.exp_add, norm_exp]; congr 1
    simp only [add_re, neg_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hCpos : 0 ≤ C₁ + C₂ := by positivity
  have nm := abs_nonneg νm
  have np := abs_nonneg νp
  have gM1 := neg_abs_le (z9_cM x g)
  have gM2 := le_abs_self (z9_cM x g)
  have gN1 := neg_abs_le (z9_cN x g)
  have gN2 := le_abs_self (z9_cN x g)
  have νm1 := neg_abs_le νm
  have νp1 := le_abs_self νp
  rcases hdir with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩
  · -- far left
    have q1 := mul_le_mul_of_nonneg_left k1 ha
    have q2 := mul_le_mul_of_nonneg_left k2 ha
    have q3 := mul_le_mul_of_nonneg_left k3 hc
    have q4 := mul_le_mul_of_nonneg_left k4 hc
    have hM : 0 ≤ z9_cM x y := by
      rw [eM]; linarith
    have hN : z9_cN x y ≤ νm := by
      rw [eN]; linarith
    have hN0 : z9_cN x y ≤ 0 := by
      rw [eN]; linarith
    have hk : ‖n33_m_ker x c₀ y‖ ≤ 2 := by
      refine n34_l_ker_le_two hx c₀ ?_
      calc Real.exp (z9_lam x * z9_cN x y) ≤ Real.exp (z9_lam x * νm) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hN hl.le)
        _ = W₁ / 2 := by
          rw [show z9_lam x * νm = Real.log (W₁ / 2) by simp only [νm]; field_simp]
          exact Real.exp_log (by positivity)
        _ ≤ W / 2 := by linarith
    rw [n34_l_f, norm_mul, norm_mul, hexp1]
    calc Real.exp (π * 1 * (y ^ 2).im + (2 * π * v * y).re) * ‖n34_l_Psi x y‖ *
          ‖n33_m_ker x c₀ y‖
        ≤ Real.exp (2 * π * G ^ 2 + 2 * π * V * G +
            (-(π * σ * (a + c) ^ 2) + (4 * π * G + 2 * π * V) * (a + c))) *
          (C₁ + C₂) * 2 :=
          mul_le_mul (mul_le_mul (Real.exp_le_exp.2 (hfin 1 le_rfl (by norm_num)))
            ((hL y hM hN0).trans (by linarith)) (norm_nonneg _) (Real.exp_pos _).le) hk
            (norm_nonneg _) (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  · -- far right: `μ ≤ 0`, `ν ≥ νp ≥ 0`
    have q1 := mul_le_mul_of_nonneg_left k1 ha
    have q2 := mul_le_mul_of_nonneg_left k2 ha
    have q3 := mul_le_mul_of_nonneg_left k3 hc
    have q4 := mul_le_mul_of_nonneg_left k4 hc
    have hM : z9_cM x y ≤ 0 := by
      rw [eM]; linarith
    have hN : νp ≤ z9_cN x y := by
      rw [eN]; linarith
    have hN0 : 0 ≤ z9_cN x y := by
      rw [eN]; linarith
    have hk : ‖n33_m_ker x c₀ y‖ ≤ 1 := by
      refine n34_l_ker_le_one hx c₀ ?_
      calc 2 * W ≤ 2 * W₂ := by linarith
        _ = Real.exp (z9_lam x * νp) := by
            rw [show z9_lam x * νp = Real.log (2 * W₂) by simp only [νp]; field_simp]
            exact (Real.exp_log (by linarith)).symm
        _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hN hl.le)
    rw [n34_l_f, norm_mul, norm_mul]
    calc ‖cexp (-(π * I * y ^ 2) + 2 * π * v * y)‖ * ‖n34_l_Psi x y‖ * ‖n33_m_ker x c₀ y‖
        ≤ ‖cexp (-(π * I * y ^ 2) + 2 * π * v * y)‖ *
          (C₂ * ‖cexp (-(π * I * y ^ 2))‖) * 1 := by
          gcongr
          exact hR y hM hN0
      _ = C₂ * Real.exp (π * 2 * (y ^ 2).im + (2 * π * v * y).re) := by
          rw [← hexp2]; ring
      _ ≤ (C₁ + C₂) * Real.exp (2 * π * G ^ 2 + 2 * π * V * G +
            (-(π * σ * (a + c) ^ 2) + (4 * π * G + 2 * π * V) * (a + c))) :=
          mul_le_mul (by linarith) (Real.exp_le_exp.2 (hfin 2 (by norm_num) le_rfl))
            (Real.exp_pos _).le hCpos
      _ ≤ _ := by
          have e : ∀ t : ℝ, 2 * (C₁ + C₂) * Real.exp (2 * π * G ^ 2 + 2 * π * V * G) *
              Real.exp t = 2 * ((C₁ + C₂) * Real.exp (2 * π * G ^ 2 + 2 * π * V * G + t)) := by
            intro t; rw [Real.exp_add (2 * π * G ^ 2 + 2 * π * V * G) t]; ring
          rw [e]
          have := mul_nonneg hCpos (Real.exp_pos (2 * π * G ^ 2 + 2 * π * V * G +
            (-(π * σ * (a + c) ^ 2) + (4 * π * G + 2 * π * V) * (a + c)))).le
          linarith

theorem n34_l_far (hx : 0 < x.im) (c₀ v : ℂ) {v₁ v₂ : ℂ} {σ m G : ℝ} (hσ : 0 < σ)
    (hm : 0 < m) (hG : 0 ≤ G) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h11 : (v₁ ^ 2).im ≤ -σ)
    (h22 : (v₂ ^ 2).im ≤ -σ) (h12 : (v₁ * v₂).im ≤ -σ)
    (hdir : (m ≤ z9_cM x v₁ ∧ z9_cN x v₁ ≤ -m ∧ m ≤ z9_cM x v₂ ∧ z9_cN x v₂ ≤ -m) ∨
      (z9_cM x v₁ ≤ -m ∧ m ≤ z9_cN x v₁ ∧ z9_cM x v₂ ≤ -m ∧ m ≤ z9_cN x v₂)) :
    ∃ C L R₀ : ℝ, ∀ g : ℂ, ‖g‖ ≤ G → ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → R₀ ≤ a + c →
      ‖n34_l_f x c₀ v (g + a * v₁ + c * v₂)‖ ≤
        C * Real.exp (-(π * σ * (a + c) ^ 2) + L * (a + c)) := by
  have hW : 0 < ‖cexp (2 * π * I * c₀ / x)‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  obtain ⟨C, L, R₀, h⟩ := n34_l_far_unif (V := ‖v‖) hx hσ hm hG hW le_rfl hv₁ hv₂ h11 h22 h12 hdir
  exact ⟨C, L, R₀, h c₀ le_rfl le_rfl v le_rfl⟩

end MockTheta.N34
