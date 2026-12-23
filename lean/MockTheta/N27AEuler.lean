module

public import MockTheta.N27Defs
public import QSeries.Analytic.EulerExpansion
public import QSeries.Analytic.InvQPochhammerPF
public import QSeries.Analytic.QPochhammerLower
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Lemma P9 of v55 (and its form on the lines of v56): Euler's series under the integral

For `Im x < 0`, on the line `s = i(M/x + η)`, `M ∈ ℝ` (the line `L* + iη` of v55 §1, v56 §1):

* `n27_a_euler_integral`: for a bounded measurable `h`,
  `∫ e^{−πixs²+2πa₁s}·(−Q^{1/2}e^{2πxs}; Q)_∞·h dM = Σ_j c_j·∫ e^{−πixs²+2π(a₁+jx)s}·h dM`
  (Euler's series `(−Q^{1/2}u; Q)_∞ = Σ_j c_j uʲ`, with `|u| = |e^{2πxs}|` constant on the line,
  integrated term by term);
* `n27_a_norm_N_ge`, `n27_a_norm_ker_ge`: `(−P·e^{2πs}; P²)_∞` and `1 + e^{2πs}/w̃` are bounded
  away from `0` on the line when it passes between the zeros;
* `n27_J_eq_tsum_Kint`, `n27_I_eq_tsum_K2int`: `J(a₁/b; w̃) = b·Σ_j c_j·𝒦_{w̃}(a₁ + jx)` and
  `I(a/b) = b·Σ_j c_j·𝒦″(a + jx)` (with summability), the integrals along `b·(L* + iη)`;
* `n27_lemmaP9`: Lemma P9 of v55 (`w̃ = 1`, `η = 0`).
-/

@[expose] public section

open Complex MeasureTheory
open scoped QTheory Real

noncomputable section

namespace MockTheta.N27

open MockTheta.Z9 MockTheta.N21 QSeries.Analytic

variable {x : ℂ}

lemma n27_a_x_ne_zero (hx : x.im < 0) : x ≠ 0 := fun h ↦ by simp [h] at hx

lemma n27_a_neg_im (hx : x.im < 0) : 0 < (-x).im := by simpa using hx

lemma n27_a_inv_im (hx : x.im < 0) : 0 < (x⁻¹).im := by
  rw [inv_im]
  exact div_pos (by linarith) (normSq_pos.2 (n27_a_x_ne_zero hx))

/-! ### The objects on the line `s = i(M/x + η)` -/

/-- The point `s = i(M/x + η)` of the line `L* + iη`. -/
def n27_a_s (x : ℂ) (η M : ℝ) : ℂ := I * (M / x + η)

/-- The Gaussian factor `e^{−πixs²+2πcs}`. -/
def n27_a_E (x : ℂ) (η : ℝ) (c : ℂ) (M : ℝ) : ℂ :=
  cexp (-(π * I * x * n27_a_s x η M ^ 2) + 2 * π * c * n27_a_s x η M)

/-- The numerator `(−Q^{1/2}e^{2πxs}; Q)_∞` of `1/Φ_b`. -/
def n27_a_D (x : ℂ) (η M : ℝ) : ℂ :=
  (-cexp (-(π * I * x)) * cexp (2 * π * x * n27_a_s x η M); n27_Q x)_∞

/-- The denominator `(−P·e^{2πs}; P²)_∞` of `1/Φ_b`. -/
def n27_a_N (x : ℂ) (η M : ℝ) : ℂ :=
  (-n27_P x * cexp (2 * π * n27_a_s x η M); n27_P x ^ 2)_∞

/-- `1/((1 + e^{2πs}/w̃)·(−P·e^{2πs}; P²)_∞)`, `w̃ = ω`. -/
def n27_a_hJ (x ω : ℂ) (η M : ℝ) : ℂ :=
  1 / ((1 + cexp (2 * π * n27_a_s x η M) / ω) * n27_a_N x η M)

/-- `1/(−P·e^{2πs}; P²)_∞`. -/
def n27_a_hI (x : ℂ) (η M : ℝ) : ℂ := 1 / n27_a_N x η M

/-! ### Euler's coefficients -/

lemma n27_a_norm_Q (hx : x.im < 0) : ‖n27_Q x‖ < 1 := by
  rw [n27_Q, norm_exp, Real.exp_lt_one_iff]
  simp [mul_re, mul_im]
  nlinarith [Real.pi_pos]

lemma n27_a_Q_ne_zero (x : ℂ) : n27_Q x ≠ 0 := exp_ne_zero _

/-- `c_j·uʲ = eulerCoeff(Q, j)·(−Q^{1/2}u)ʲ`. -/
lemma n27_a_coef (x : ℂ) (j : ℕ) (u : ℂ) :
    n27_c x j * u ^ j = eulerCoeff (n27_Q x) j * (-cexp (-(π * I * x)) * u) ^ j := by
  have h : cexp (-(2 * π * I * ((j : ℂ) ^ 2 / 2) * x)) =
      cexp (-(2 * π * I * x)) ^ j.choose 2 * cexp (-(π * I * x)) ^ j := by
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    congr 1
    rw [Nat.cast_choose_two]
    ring
  have h1 : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  rw [n27_c, n27_Qp, n27_Q, eulerCoeff, h, show (-cexp (-(π * I * x)) * u) ^ j =
    (-1) ^ j * (cexp (-(π * I * x)) ^ j * u ^ j) by rw [neg_mul, neg_pow, mul_pow]]
  linear_combination -(cexp (-(2 * π * I * x)) ^ j.choose 2 * cexp (-(π * I * x)) ^ j * u ^ j /
    (cexp (-(2 * π * I * x)); cexp (-(2 * π * I * x)))_j) * h1

lemma n27_a_E_add (x : ℂ) (η : ℝ) (c : ℂ) (j : ℕ) (M : ℝ) :
    n27_a_E x η (c + j * x) M = n27_a_E x η c M * cexp (2 * π * x * n27_a_s x η M) ^ j := by
  rw [n27_a_E, n27_a_E, ← exp_nat_mul, ← exp_add]
  congr 1
  ring

lemma n27_a_norm_u (hx : x.im < 0) (η M : ℝ) :
    ‖cexp (2 * π * x * n27_a_s x η M)‖ = ‖cexp (2 * π * x * n27_a_s x η 0)‖ := by
  have hx0 := n27_a_x_ne_zero hx
  have e : ∀ M : ℝ, 2 * π * x * n27_a_s x η M = ((2 * π * M : ℝ) : ℂ) * I + 2 * π * I * η * x :=
    fun M ↦ by rw [n27_a_s]; push_cast; field_simp
  rw [norm_exp, norm_exp, e, e]
  simp

/-- The Gaussian factor is `e^{βM² + γM + δ}` with `Re β = π·Im x/|x|² < 0`. -/
lemma n27_a_E_eq (hx : x.im < 0) (η : ℝ) (c : ℂ) :
    n27_a_E x η c = fun M : ℝ ↦ cexp (π * I / x * M ^ 2 + (2 * π * I * η + 2 * π * I * c / x) * M +
      (π * I * x * η ^ 2 + 2 * π * I * c * η)) := by
  have hx0 := n27_a_x_ne_zero hx
  funext M
  rw [n27_a_E, n27_a_s]
  congr 1
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma n27_a_re_coef (hx : x.im < 0) : (π * I / x).re < 0 := by
  have hx0 := n27_a_x_ne_zero hx
  rw [div_re]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  have := normSq_pos.2 hx0
  have : π * x.im / normSq x < 0 := div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) this
  simpa using this

lemma n27_a_integrable_E (hx : x.im < 0) (η : ℝ) (c : ℂ) : Integrable (n27_a_E x η c) := by
  rw [n27_a_E_eq hx]
  exact integrable_cexp_quadratic' (n27_a_re_coef hx) _ _

/-! ### Euler's series integrated term by term -/

/-- **Euler's series under the integral**: for a bounded measurable `h` on the line,
`∫ e^{−πixs²+2πa₁s}·(−Q^{1/2}e^{2πxs}; Q)_∞·h dM = Σ_j c_j·∫ e^{−πixs²+2π(a₁+jx)s}·h dM`,
with summability. -/
theorem n27_a_euler_integral (hx : x.im < 0) (η : ℝ) (a₁ : ℂ) {h : ℝ → ℂ} {C : ℝ}
    (hm : AEStronglyMeasurable h) (hb : ∀ M, ‖h M‖ ≤ C) :
    Summable (fun j : ℕ ↦ n27_c x j * ∫ M : ℝ, n27_a_E x η (a₁ + j * x) M * h M) ∧
    ∫ M : ℝ, n27_a_E x η a₁ M * n27_a_D x η M * h M =
      ∑' j : ℕ, n27_c x j * ∫ M : ℝ, n27_a_E x η (a₁ + j * x) M * h M := by
  have hQ := n27_a_norm_Q hx
  have hQ0 := n27_a_Q_ne_zero x
  set u : ℝ → ℂ := fun M ↦ cexp (2 * π * x * n27_a_s x η M) with hu
  set F : ℕ → ℝ → ℂ := fun j M ↦ n27_c x j * (n27_a_E x η (a₁ + j * x) M * h M) with hF
  have hF_int : ∀ j, Integrable (F j) := fun j ↦
    ((n27_a_integrable_E hx η _).mul_bdd hm (ae_of_all _ hb)).const_mul _
  have hnorm : ∀ j M, ‖F j M‖ = ‖n27_c x j * u 0 ^ j‖ * ‖n27_a_E x η a₁ M * h M‖ := fun j M ↦ by
    simp only [hF, hu, n27_a_E_add, norm_mul, norm_pow, n27_a_norm_u hx η M]
    ring
  have hsum0 : Summable fun j : ℕ ↦ ‖n27_c x j * u 0 ^ j‖ := by
    simpa only [n27_a_coef] using summable_norm_eulerCoeff_mul_pow hQ0 hQ
      (-cexp (-(π * I * x)) * u 0)
  have hsumI : Summable fun j ↦ ∫ M, ‖F j M‖ := by
    simp_rw [hnorm, integral_const_mul]
    exact hsum0.mul_right _
  have hpt : ∀ M, HasSum (fun j ↦ F j M) (n27_a_E x η a₁ M * n27_a_D x η M * h M) := fun M ↦ by
    have := ((hasSum_qPochhammerInf_euler hQ0 hQ (-cexp (-(π * I * x)) * u M)).mul_left
      (n27_a_E x η a₁ M)).mul_right (h M)
    refine this.congr_fun fun j ↦ ?_
    simp only [hF, n27_a_E_add, ← n27_a_coef]
    ring
  have hFj : ∀ j, ∫ M, F j M = n27_c x j * ∫ M, n27_a_E x η (a₁ + j * x) M * h M := fun j ↦
    integral_const_mul _ _
  refine ⟨?_, ?_⟩
  · refine Summable.of_norm_bounded hsumI fun j ↦ ?_
    rw [← hFj]
    exact norm_integral_le_integral_norm _
  · rw [show (fun M ↦ n27_a_E x η a₁ M * n27_a_D x η M * h M) = fun M ↦ ∑' j, F j M from
      funext fun M ↦ (hpt M).tsum_eq.symm, ← integral_tsum_of_summable_integral_norm hF_int hsumI]
    exact tsum_congr hFj

/-! ### The denominators are bounded away from `0` on the line -/

/-- `|1 + e^{2πiα + 2πiν/x}| ≥ c > 0` for all real `ν`, when `−½ < α < ½`. -/
lemma n27_a_lower (hx : x.im < 0) {α : ℝ} (h0 : -(1 / 2) < α) (h1 : α < 1 / 2) :
    ∃ c > 0, ∀ ν : ℝ, c ≤ ‖1 + cexp (2 * π * I * α + 2 * π * I * ν / x)‖ := by
  have hx0 := n27_a_x_ne_zero hx
  obtain ⟨c, hc, hcν⟩ := z9_exists_lower (n27_a_neg_im hx) (α := α + 1 / 2) (by linarith)
    (by linarith)
  refine ⟨c, hc, fun ν ↦ (hcν (-ν)).trans_eq ?_⟩
  rw [show 2 * π * I * ((α + 1 / 2 : ℝ) : ℂ) + 2 * π * I * ((-ν : ℝ) : ℂ) / -x =
      π * I + (2 * π * I * α + 2 * π * I * ν / x) by push_cast; field_simp; ring,
    exp_add, exp_pi_mul_I]
  ring_nf

lemma n27_a_norm_P (hx : x.im < 0) : ‖n27_P x‖ < 1 := by
  have hx0 := n27_a_x_ne_zero hx
  rw [n27_P, norm_exp, Real.exp_lt_one_iff, div_re]
  have := normSq_pos.2 hx0
  have : π * x.im / normSq x < 0 := div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) this
  simpa using this

lemma n27_a_norm_P2 (hx : x.im < 0) : ‖n27_P x ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (n27_a_norm_P hx) two_ne_zero

lemma n27_a_P2_ne_zero (x : ℂ) : n27_P x ^ 2 ≠ 0 := pow_ne_zero _ (exp_ne_zero _)

/-- `(−P·e^{2πs}; P²)_∞` is bounded away from `0` on the line, for `−½ < η < ½`. -/
lemma n27_a_norm_N_ge (hx : x.im < 0) {η : ℝ} (hη : -(1 / 2) < η) (hη2 : η < 1 / 2) :
    ∃ c > 0, ∀ M : ℝ, c ≤ ‖n27_a_N x η M‖ := by
  have hx0 := n27_a_x_ne_zero hx
  have hP2 := n27_a_norm_P2 hx
  have hP20 := n27_a_P2_ne_zero x
  obtain ⟨c, hc, hcν⟩ := n27_a_lower hx hη hη2
  set δ := min c 1 with hδ
  have hδ0 : 0 < δ := lt_min hc one_pos
  have hr0 : 0 < ‖n27_P x ^ 2‖ := norm_pos_iff.2 hP20
  have hK : 0 < δ ^ 2 * Real.sqrt ‖n27_P x ^ 2‖ *
      qPochhammerInf ‖n27_P x ^ 2‖ ‖n27_P x ^ 2‖ ^ 2 :=
    mul_pos (mul_pos (pow_pos hδ0 2) (Real.sqrt_pos.2 hr0))
      (pow_pos (qPochhammerInf_norm_pos hP2) 2)
  refine ⟨_, hK, fun M ↦ ?_⟩
  have key := norm_qPochhammerInf_ge hP20 hP2 (v := -n27_P x * cexp (2 * π * n27_a_s x η M))
    hδ0 (min_le_right _ _) fun n ↦ by
      refine (min_le_left _ _).trans ((hcν (M + n + 1 / 2)).trans_eq ?_)
      rw [n27_P, ← pow_mul, ← exp_nat_mul, n27_a_s, neg_mul, neg_mul, ← exp_add, ← exp_add,
        sub_neg_eq_add]
      congr 3
      push_cast
      field_simp
      ring
  refine le_trans ?_ key
  refine le_mul_of_one_le_right hK.le (Real.one_le_exp (div_nonneg (sq_nonneg _) ?_))
  exact mul_nonneg two_pos.le (Real.log_nonneg ((one_le_inv₀ hr0).2 hP2.le))

/-- The kernel `1 + e^{2πs}/w̃`, `w̃ = e^{2πic₀/x}`, is bounded away from `0` on the line, when
`−½ < η − Im c₀/Im x < ½`. -/
lemma n27_a_norm_ker_ge (hx : x.im < 0) (c₀ : ℂ) {η : ℝ} (hc : -(1 / 2) < η - c₀.im / x.im)
    (hc2 : η - c₀.im / x.im < 1 / 2) :
    ∃ c > 0, ∀ M : ℝ, c ≤ ‖1 + cexp (2 * π * n27_a_s x η M) / cexp (2 * π * I * c₀ / x)‖ := by
  have hx0 := n27_a_x_ne_zero hx
  have hxi : x.im ≠ 0 := hx.ne
  obtain ⟨c, hc, hcν⟩ := n27_a_lower hx hc hc2
  refine ⟨c, hc, fun M ↦ (hcν (M - c₀.re + c₀.im / x.im * x.re)).trans_eq ?_⟩
  have hν : ((M - c₀.re + c₀.im / x.im * x.re : ℝ) : ℂ) = M - c₀ + (c₀.im / x.im : ℝ) * x := by
    apply Complex.ext <;> simp
    field_simp
    ring
  have hxi' : (x.im : ℂ) ≠ 0 := ofReal_ne_zero.2 hxi
  rw [← exp_sub, hν, n27_a_s]
  congr 3
  push_cast
  field_simp
  ring

lemma n27_a_continuous_N (hx : x.im < 0) (η : ℝ) : Continuous (n27_a_N x η) := by
  have h := (differentiable_qPochhammerInf (n27_a_norm_P2 hx)).continuous
  exact h.comp (by unfold n27_a_s; fun_prop)

lemma n27_a_continuous_ker (x ω : ℂ) (η : ℝ) :
    Continuous fun M : ℝ ↦ 1 + cexp (2 * π * n27_a_s x η M) / ω := by
  unfold n27_a_s; fun_prop

/-- `1/((1 + e^{2πs}/w̃)(−Pe^{2πs}; P²)_∞)` is measurable and bounded on the line. -/
lemma n27_a_hJ_bound (hx : x.im < 0) (c₀ : ℂ) {η : ℝ} (hη : -(1 / 2) < η) (hη2 : η < 1 / 2)
    (hc : -(1 / 2) < η - c₀.im / x.im) (hc2 : η - c₀.im / x.im < 1 / 2) :
    AEStronglyMeasurable (n27_a_hJ x (cexp (2 * π * I * c₀ / x)) η) ∧
      ∃ C, ∀ M, ‖n27_a_hJ x (cexp (2 * π * I * c₀ / x)) η M‖ ≤ C := by
  obtain ⟨c₁, hc₁, h₁⟩ := n27_a_norm_ker_ge hx c₀ hc hc2
  obtain ⟨c₂, hc₂, h₂⟩ := n27_a_norm_N_ge hx hη hη2
  have hne : ∀ M, (1 + cexp (2 * π * n27_a_s x η M) / cexp (2 * π * I * c₀ / x)) *
      n27_a_N x η M ≠ 0 := fun M ↦ mul_ne_zero (norm_pos_iff.1 (hc₁.trans_le (h₁ M)))
    (norm_pos_iff.1 (hc₂.trans_le (h₂ M)))
  refine ⟨(continuous_const.div ((n27_a_continuous_ker _ _ η).mul (n27_a_continuous_N hx η))
    hne).aestronglyMeasurable, 1 / (c₁ * c₂), fun M ↦ ?_⟩
  rw [n27_a_hJ, norm_div, norm_one, norm_mul]
  exact one_div_le_one_div_of_le (mul_pos hc₁ hc₂) (mul_le_mul (h₁ M) (h₂ M) hc₂.le (norm_nonneg _))

/-- `1/(−Pe^{2πs}; P²)_∞` is measurable and bounded on the line. -/
lemma n27_a_hI_bound (hx : x.im < 0) {η : ℝ} (hη : -(1 / 2) < η) (hη2 : η < 1 / 2) :
    AEStronglyMeasurable (n27_a_hI x η) ∧ ∃ C, ∀ M, ‖n27_a_hI x η M‖ ≤ C := by
  obtain ⟨c₂, hc₂, h₂⟩ := n27_a_norm_N_ge hx hη hη2
  refine ⟨(continuous_const.div (n27_a_continuous_N hx η) fun M ↦
    norm_pos_iff.1 (hc₂.trans_le (h₂ M))).aestronglyMeasurable, 1 / c₂, fun M ↦ ?_⟩
  rw [n27_a_hI, norm_div, norm_one]
  exact one_div_le_one_div_of_le hc₂ (h₂ M)

/-! ### The integrands of `J` and `I` on the line -/

/-- `e^{−πiy²+2πvy}/Φ_b(y) = e^{−πixs²+2πa₁s}·(−Q^{1/2}e^{2πxs}; Q)_∞/(−Pe^{2πs}; P²)_∞` at
`y = i(Mb' + η/b')`, `v = a₁/b`, `s = y·b'`, and `e^{2πb'y} = e^{2πs}`. -/
lemma n27_a_g_eq (hx : x.im < 0) (a₁ : ℂ) (η M : ℝ) :
    n21_g x⁻¹ (a₁ / n27_b x) (z9_pt x⁻¹ M η) =
      n27_a_E x η a₁ M * n27_a_D x η M / n27_a_N x η M ∧
    cexp (2 * π * z9_b x⁻¹ * z9_pt x⁻¹ M η) = cexp (2 * π * n27_a_s x η M) := by
  have hX := n27_a_inv_im hx
  have hx0 := n27_a_x_ne_zero hx
  have hs : 2 * π * z9_b x⁻¹ * z9_pt x⁻¹ M η = 2 * π * n27_a_s x η M := by
    rw [z9_two_pi_b_pt hX, n27_a_s]; ring
  refine ⟨?_, by rw [hs]⟩
  have hN : z9_N x⁻¹ (z9_pt x⁻¹ M η) = n27_a_N x η M := by
    have e1 : cexp (π * I * x⁻¹) = cexp (π * I / x) := by rw [div_eq_mul_inv]
    have e2 : cexp (2 * π * I * x⁻¹) = cexp (π * I / x) ^ 2 := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [z9_N, z9_aN, z9_Q, hs, e1, e2]
    rfl
  have hD : z9_D x⁻¹ (z9_pt x⁻¹ M η) = n27_a_D x η M := by
    have e1 : π * I / x⁻¹ = π * I * x := div_inv_eq_mul ..
    have e2 : 2 * π * I * (M + η / x⁻¹) = 2 * π * x * n27_a_s x η M := by
      rw [n27_a_s, div_inv_eq_mul]; field_simp
    have e3 : 2 * π * I / x⁻¹ = 2 * π * I * x := div_inv_eq_mul ..
    rw [z9_D, z9_aD, z9_Qt, z9_two_pi_pt_b hX, e1, e2, e3]
    rfl
  have hE : -(π * I * z9_pt x⁻¹ M η ^ 2) + 2 * π * (a₁ / n27_b x) * z9_pt x⁻¹ M η =
      -(π * I * x * n27_a_s x η M ^ 2) + 2 * π * a₁ * n27_a_s x η M := by
    have hb := z9_b_ne_zero hX
    have h2 := z9_b_sq hX
    have hx' : x = (z9_b x⁻¹ ^ 2)⁻¹ := by rw [h2, inv_inv]
    rw [n27_b, n27_a_s, z9_pt]
    generalize z9_b x⁻¹ = c at hb h2 hx' ⊢
    rw [hx']
    field_simp
  rw [n21_g, z9_Phi, hN, hD, hE, n27_a_E]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

lemma n27_a_scal (hx : x.im < 0) : (z9_b x⁻¹)⁻¹ * (-(I / x)) = -(I * z9_b x⁻¹) := by
  have hX := n27_a_inv_im hx
  have hb := z9_b_ne_zero hX
  have h2 := z9_b_sq hX
  rw [div_eq_mul_inv]
  generalize z9_b x⁻¹ = c at hb h2 ⊢
  rw [← h2]
  field_simp

lemma n27_a_Kint_eq (x ω : ℂ) (η : ℝ) (c : ℂ) :
    n27_Kint x ω η c = -(I / x) * ∫ M : ℝ, n27_a_E x η c M * n27_a_hJ x ω η M := by
  simp only [n27_Kint, n27_a_hJ, n27_a_E, n27_a_N, n27_a_s, mul_one_div]

lemma n27_a_K2int_eq (x : ℂ) (η : ℝ) (c : ℂ) :
    n27_K2int x η c = -(I / x) * ∫ M : ℝ, n27_a_E x η c M * n27_a_hI x η M := by
  simp only [n27_K2int, n27_a_hI, n27_a_E, n27_a_N, n27_a_s, mul_one_div]

/-! ### Lemma P9 -/

/-- **Euler's series under the integral, for `J`** (Lemma P9 of v55 on the lines of v56 §1, first
bullet of the proof of Theorem 38): for `Im x < 0`, `w̃ = e^{2πic₀/x}`, and a line `L* + iη`
that meets no zero of `(−Pw; P²)_∞` (they lie on `η ∈ ½ + ℤ`; here `−½ < η < ½`) and no zero of
`1 + w/w̃` (they lie on `η − Im c₀/Im x ∈ ½ + ℤ`; here `−½ < η − Im c₀/Im x < ½`),
`J(a₁/b; w̃) = b·Σ_j c_j·𝒦_{w̃}(a₁ + jx)`, the sum convergent, the integrals along `b·(L* + iη)`
and `L* + iη`. -/
theorem n27_J_eq_tsum_Kint {x : ℂ} (hx : x.im < 0) (a₁ c₀ : ℂ) {η : ℝ}
    (hη : -(1 / 2) < η) (hη2 : η < 1 / 2)
    (hc : -(1 / 2) < η - c₀.im / x.im) (hc2 : η - c₀.im / x.im < 1 / 2) :
    Summable (fun j : ℕ ↦ n27_c x j * n27_Kint x (cexp (2 * π * I * c₀ / x)) η (a₁ + j * x)) ∧
    n27_J x (cexp (2 * π * I * c₀ / x)) η (a₁ / n27_b x) =
      n27_b x * ∑' j : ℕ, n27_c x j * n27_Kint x (cexp (2 * π * I * c₀ / x)) η (a₁ + j * x) := by
  set ω := cexp (2 * π * I * c₀ / x) with hω
  obtain ⟨hm, C, hb⟩ := n27_a_hJ_bound hx c₀ hη hη2 hc hc2
  obtain ⟨hsum, heq⟩ := n27_a_euler_integral hx η a₁ hm hb
  have hJ : n27_J x ω η (a₁ / n27_b x) = -(I * z9_b x⁻¹) *
      ∫ M : ℝ, n27_a_E x η a₁ M * n27_a_D x η M * n27_a_hJ x ω η M := by
    rw [n27_J]
    congr 1
    congr 1
    funext M
    obtain ⟨h1, h2⟩ := n27_a_g_eq hx a₁ η M
    rw [h1, h2, n27_a_hJ]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have e : (fun j : ℕ ↦ n27_c x j * n27_Kint x ω η (a₁ + j * x)) = fun j : ℕ ↦
      -(I / x) * (n27_c x j * ∫ M : ℝ, n27_a_E x η (a₁ + j * x) M * n27_a_hJ x ω η M) := by
    funext j
    rw [n27_a_Kint_eq]
    ring
  rw [e]
  refine ⟨hsum.mul_left _, ?_⟩
  rw [hJ, heq, tsum_mul_left, n27_b, ← mul_assoc, n27_a_scal hx]

/-- **Euler's series under the integral, for `I`** (Lemma P9 of v55 on the lines `L* + iη`):
for `Im x < 0` and `−½ < η < ½`, `I(a/b) = b·Σ_j c_j·𝒦″(a + jx)`, the sum convergent, the
integrals along `b·(L* + iη)` and `L* + iη`. -/
theorem n27_I_eq_tsum_K2int {x : ℂ} (hx : x.im < 0) (a : ℂ) {η : ℝ}
    (hη : -(1 / 2) < η) (hη2 : η < 1 / 2) :
    Summable (fun j : ℕ ↦ n27_c x j * n27_K2int x η (a + j * x)) ∧
    n27_I x η (a / n27_b x) = n27_b x * ∑' j : ℕ, n27_c x j * n27_K2int x η (a + j * x) := by
  obtain ⟨hm, C, hb⟩ := n27_a_hI_bound hx hη hη2
  obtain ⟨hsum, heq⟩ := n27_a_euler_integral hx η a hm hb
  have hI : n27_I x η (a / n27_b x) = -(I * z9_b x⁻¹) *
      ∫ M : ℝ, n27_a_E x η a M * n27_a_D x η M * n27_a_hI x η M := by
    rw [n27_I, n21_Il]
    congr 1
    congr 1
    funext M
    rw [(n27_a_g_eq hx a η M).1, n27_a_hI, mul_one_div]
  have e : (fun j : ℕ ↦ n27_c x j * n27_K2int x η (a + j * x)) = fun j : ℕ ↦
      -(I / x) * (n27_c x j * ∫ M : ℝ, n27_a_E x η (a + j * x) M * n27_a_hI x η M) := by
    funext j
    rw [n27_a_K2int_eq]
    ring
  rw [e]
  refine ⟨hsum.mul_left _, ?_⟩
  rw [hI, heq, tsum_mul_left, n27_b, ← mul_assoc, n27_a_scal hx]

/-- **Lemma P9** of v55: for `Im x < 0` and every `a`,
`J(a/b) = b·Σ_{j≥0} c_j·𝒦(a + jx)` and `I(a/b) = b·Σ_{j≥0} c_j·𝒦″(a + jx)`,
`c_j = Q^{j²/2}/(Q;Q)_j`, both sums convergent.

Scope: the integrals `J`, `I` are those along `b·L*` and `𝒦`, `𝒦″` those along `L*` (v55 §1, §2),
in the parametrisation of `N27Defs` (`n27_J x 1 0`, `n27_I x 0`, `n27_Kint x 1 0`, `n27_K2int x 0`:
the lines at `η = 0`, kernel `1/(1 + w)`, i.e. `w̃ = 1`); the identification with the
continuations from the upper half-plane (Lemma P58 of v88) is not part of this statement. The
summability of the two series is proved as well. The general lines `L* + iη` and kernels
`1/(1 + w/w̃)` of v56 are `n27_J_eq_tsum_Kint`, `n27_I_eq_tsum_K2int`.
[formalises: v55 Lemma P9] -/
theorem n27_lemmaP9 {x : ℂ} (hx : x.im < 0) (a : ℂ) :
    (Summable (fun j : ℕ ↦ n27_c x j * n27_Kint x 1 0 (a + j * x)) ∧
      n27_J x 1 0 (a / n27_b x) = n27_b x * ∑' j : ℕ, n27_c x j * n27_Kint x 1 0 (a + j * x)) ∧
    (Summable (fun j : ℕ ↦ n27_c x j * n27_K2int x 0 (a + j * x)) ∧
      n27_I x 0 (a / n27_b x) = n27_b x * ∑' j : ℕ, n27_c x j * n27_K2int x 0 (a + j * x)) := by
  have h := n27_J_eq_tsum_Kint hx a 0 (η := 0) (by norm_num) (by norm_num) (by simp)
    (by simp)
  have e : cexp (2 * π * I * (0 : ℂ) / x) = 1 := by simp
  rw [e] at h
  exact ⟨h, n27_I_eq_tsum_K2int hx a (by norm_num) (by norm_num)⟩

end MockTheta.N27
