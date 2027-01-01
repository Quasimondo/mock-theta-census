module

public import MockTheta.N18T80
public import QSeries.Modular.Weber
public import QSeries.Analytic.QPochhammerParam
import Mathlib.Tactic

/-!
# Lemma P53 (v84): the constants of the pair at the cusp `1`

Notation of v67, v84: `Im w > 0`, `u = 1 − 1/w`, `R = e^{πiu}`, `p = e^{πiw}`,
`Π = (−R; R²)∞`, `J_B = (R²; R²)∞`, `s^h` (`MockTheta.N18.n18_sh`), Weber's functions
`𝔣`, `𝔣₁`, `𝔣₂` (`QSeries.Modular.weberF`, `weberF1`, `weberF2`). The O-terms of the lemma are
the explicit functions

* `n26_p53_N`: `N(p) = (−p²; p²)⁸∞`;
* `n26_p53_D`: `D(p) = ½[(−p; p²)⁸∞ + (p; p²)⁸∞]`;
* `n26_p53_A`: `A(p) = N(p)/D(p) = 1 − 20p² + O(p⁴)`;
* `n26_p53_C`: `C(p) = (p²; p²)∞·D(p)/(−p²; p²)²∞ = 1 + O(p²)`.

Results:

* `n26_p53_sh_weber`: `s^h = R^{1/6}·η·(𝔣₁⁸ − 𝔣₂⁸)/𝔣²` (Lemma P26 of v67 with `θ₃ = η𝔣²`);
* `n26_p53_quot`, `n26_p53_cusp`, `n26_p53_prod`: the three equalities
  `Π⁶J_B/s^h = 𝔣(u)⁸/(𝔣₁(u)⁸ − 𝔣₂(u)⁸) = 𝔣₂(w)⁸/(𝔣(w)⁸ + 𝔣₁(w)⁸) = 8p·A(p)`;
* `n26_p53_sh_cusp`: `s^h = R^{1/6}·e^{−πi/6}·(−iw)^{1/2}·p^{−5/12}·C(p)`;
* `n26_p53_analyticOnNhd_N`, `_D`, `_C`, `n26_p53_analyticAt_A`, `n26_p53_isBigO_A`: `N`, `D`,
  `C` are holomorphic on the unit disc and even, `A` is holomorphic where `D ≠ 0`, and
  `A(p) = 1 − 20p² + O(p⁴)` at `0`;
* `n26_p53_D_zero`: `D(i·e^{−π/2}) = 0` (and `N` has no zero in the disc): the series of `A`
  does not converge in the whole unit disc, as the text says, but only for `|p| < e^{−π/2}` at
  most (`p = i·e^{−π/2}` is `w = (1 + i)/2`, `u = i`, where `s^h = 0`);
* `n26_lemmaP53`: Lemma P53 of v84 with this correction.
-/

@[expose] public section

namespace MockTheta.N26

open Complex Real Filter Topology Asymptotics QSeries.AppellLerch QSeries.Identities
  QSeries.Analytic QSeries.Modular MockTheta.N14 MockTheta.N18

/-! ### The O-terms -/

/-- `N(p) = (−p²; p²)⁸∞`. -/
noncomputable def n26_p53_N (p : ℂ) : ℂ := qPochhammerInf (-p ^ 2) (p ^ 2) ^ 8

/-- `D(p) = ½[(−p; p²)⁸∞ + (p; p²)⁸∞]`. -/
noncomputable def n26_p53_D (p : ℂ) : ℂ :=
  (qPochhammerInf (-p) (p ^ 2) ^ 8 + qPochhammerInf p (p ^ 2) ^ 8) / 2

/-- `A(p) = (−p²; p²)⁸∞/D(p) = 1 − 20p² + O(p⁴)`, the O-term of the first formula of
Lemma P53. -/
noncomputable def n26_p53_A (p : ℂ) : ℂ := n26_p53_N p / n26_p53_D p

/-- `C(p) = (p²; p²)∞·D(p)/(−p²; p²)²∞ = 1 + O(p²)`, the O-term of the second formula of
Lemma P53. -/
noncomputable def n26_p53_C (p : ℂ) : ℂ :=
  qPochhammerInf (p ^ 2) (p ^ 2) * n26_p53_D p / qPochhammerInf (-p ^ 2) (p ^ 2) ^ 2

/-! ### Weber's functions and the products -/

/-- `e^{πiu} = e(u/2)`. -/
theorem n26_p53_exp_eq (u : ℂ) : cexp (π * I * u) = qOf (u / 2) := by
  rw [qOf]; congr 1; ring

/-- `𝔣⁸ = R^{−1/3}·(−R; R²)⁸∞`. -/
theorem n26_p53_F_pow (u : ℂ) :
    weberF u ^ 8 = qOf (-u / 6) * qPochhammerInf (-qOf (u / 2)) (qOf u) ^ 8 := by
  rw [weberF, mul_pow, qOf_pow]; congr 2; push_cast; ring

/-- `𝔣₁⁸ = R^{−1/3}·(R; R²)⁸∞`. -/
theorem n26_p53_F1_pow (u : ℂ) :
    weberF1 u ^ 8 = qOf (-u / 6) * qPochhammerInf (qOf (u / 2)) (qOf u) ^ 8 := by
  rw [weberF1, mul_pow, qOf_pow]; congr 2; push_cast; ring

/-- `𝔣₂⁸ = 16·R^{−1/3}·R·(−R²; R²)⁸∞`. -/
theorem n26_p53_F2_pow (u : ℂ) :
    weberF2 u ^ 8 = 16 * (qOf (-u / 6) * qOf (u / 2)) * qPochhammerInf (-qOf u) (qOf u) ^ 8 := by
  have e2 : ((√2 : ℝ) : ℂ) ^ 8 = 16 := by
    rw [show ((√2 : ℝ) : ℂ) ^ 8 = (((√2 : ℝ) : ℂ) ^ 2) ^ 4 by ring, sqrt_two_sq]; norm_num
  have e1 : qOf (u / 24) ^ 8 = qOf (-u / 6) * qOf (u / 2) := by
    rw [qOf_pow, ← qOf_add]; congr 1; push_cast; ring
  rw [weberF2, mul_pow, mul_pow, e1, e2]

/-- `𝔣² = R^{−1/12}·(−R; R²)²∞`. -/
theorem n26_p53_F_sq (u : ℂ) :
    weberF u ^ 2 = qOf (-u / 24) * qPochhammerInf (-qOf (u / 2)) (qOf u) ^ 2 := by
  rw [weberF, mul_pow, qOf_pow]; congr 2; push_cast; ring

/-- `𝔣₂² = 2·R^{1/6}·(−R²; R²)²∞`. -/
theorem n26_p53_F2_sq (u : ℂ) :
    weberF2 u ^ 2 = 2 * qOf (u / 12) * qPochhammerInf (-qOf u) (qOf u) ^ 2 := by
  have e1 : qOf (u / 24) ^ 2 = qOf (u / 12) := by
    rw [qOf_pow]; congr 1; push_cast; ring
  rw [weberF2, mul_pow, mul_pow, e1, sqrt_two_sq]

/-- `s^h = J_B·[(R; R²)⁸∞ − 16R·(−R²; R²)⁸∞]/Π²`. -/
theorem n26_p53_sh_prod {u : ℂ} (hu : 0 < u.im) :
    n18_sh (qOf (u / 2)) = qPochhammerInf (qOf u) (qOf u) *
      (qPochhammerInf (qOf (u / 2)) (qOf u) ^ 8 -
        16 * qOf (u / 2) * qPochhammerInf (-qOf u) (qOf u) ^ 8) /
      qPochhammerInf (-qOf (u / 2)) (qOf u) ^ 2 := by
  have hr0 := qOf_ne_zero (u / 2)
  have hr := norm_qOf_lt_one (im_half_pos hu)
  have hPi := n18_Pi_ne_zero hr
  rw [n18_sh, n18_phi_eq_prod hr0 hr, qOf_half_sq] at *
  field_simp

/-- `s^h = R^{1/6}·η·(𝔣₁⁸ − 𝔣₂⁸)/𝔣²` (Lemma P26 of v67, with `θ₃ = η𝔣²`). -/
theorem n26_p53_sh_weber {u : ℂ} (hu : 0 < u.im) :
    n18_sh (qOf (u / 2)) = qOf (u / 12) * ModularForm.eta u *
      (weberF1 u ^ 8 - weberF2 u ^ 8) / weberF u ^ 2 := by
  have hr := norm_qOf_lt_one (im_half_pos hu)
  have hPi := n18_Pi_ne_zero hr
  rw [qOf_half_sq] at hPi
  have e1 : cexp (2 * π * I * u / 24) = qOf (u / 24) := by
    rw [qOf]; congr 1; ring
  have e2 : qOf (u / 12) * qOf (u / 24) * qOf (-u / 6) = qOf (-u / 24) := by
    rw [← qOf_add, ← qOf_add]; congr 1; ring
  have h0 : qOf (-u / 24) ≠ 0 := qOf_ne_zero _
  rw [n26_p53_sh_prod hu, n26_p53_F1_pow, n26_p53_F2_pow, n26_p53_F_sq,
    eta_eq_qPochhammerInf hu, e1]
  rw [← e2] at h0 ⊢
  generalize qOf (u / 12) = x1 at h0 ⊢
  generalize qOf (u / 24) = x2 at h0 ⊢
  generalize qOf (-u / 6) = x3 at h0 ⊢
  have h1 : x1 ≠ 0 := fun h ↦ h0 (by rw [h]; ring)
  have h2 : x2 ≠ 0 := fun h ↦ h0 (by rw [h]; ring)
  have h3 : x3 ≠ 0 := fun h ↦ h0 (by rw [h]; ring)
  field_simp

/-- `Π⁶J_B/s^h = 𝔣⁸/(𝔣₁⁸ − 𝔣₂⁸)`. -/
theorem n26_p53_quot {u : ℂ} (hu : 0 < u.im) :
    qPochhammerInf (-qOf (u / 2)) (qOf u) ^ 6 * qPochhammerInf (qOf u) (qOf u) /
        n18_sh (qOf (u / 2)) =
      weberF u ^ 8 / (weberF1 u ^ 8 - weberF2 u ^ 8) := by
  have hr := norm_qOf_lt_one (im_half_pos hu)
  have hPi := n18_Pi_ne_zero hr
  have hJ := QSeries.Analytic.qPochhammerInf_self_ne_zero (norm_qOf_lt_one hu)
  rw [qOf_half_sq] at hPi
  have h3 : qOf (-u / 6) ≠ 0 := qOf_ne_zero _
  rw [n26_p53_sh_prod hu, n26_p53_F1_pow, n26_p53_F2_pow, n26_p53_F_pow,
    show qOf (-u / 6) * qPochhammerInf (qOf (u / 2)) (qOf u) ^ 8 -
      16 * (qOf (-u / 6) * qOf (u / 2)) * qPochhammerInf (-qOf u) (qOf u) ^ 8 =
      qOf (-u / 6) * (qPochhammerInf (qOf (u / 2)) (qOf u) ^ 8 -
        16 * qOf (u / 2) * qPochhammerInf (-qOf u) (qOf u) ^ 8) by ring,
    mul_div_mul_left _ _ h3]
  generalize qPochhammerInf (qOf (u / 2)) (qOf u) ^ 8 -
    16 * qOf (u / 2) * qPochhammerInf (-qOf u) (qOf u) ^ 8 = X
  by_cases hX : X = 0
  · rw [hX]; simp
  · field_simp

/-- `e^{−πi/24}` to the power `24` is `−1`. -/
theorem n26_p53_zeta_pow : cexp (-(π * I / 24)) ^ 24 = -1 := by
  rw [← Complex.exp_nat_mul, show ((24 : ℕ) : ℂ) * -(π * I / 24) = -(π * I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- `e^{πi/12}·(e^{−πi/24})² = 1`. -/
theorem n26_p53_zeta_mul : cexp (π * I / 12) * cexp (-(π * I / 24)) ^ 2 = 1 := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring

/-- `𝔣₁(u)⁸ − 𝔣₂(u)⁸ = e^{−πi/3}·[𝔣(w)⁸ + 𝔣₁(w)⁸]` for `u = 1 − 1/w`. -/
theorem n26_p53_sub_cusp {w : ℂ} (hw : 0 < w.im) :
    weberF1 (1 - 1 / w) ^ 8 - weberF2 (1 - 1 / w) ^ 8 =
      cexp (-(π * I / 24)) ^ 8 * (weberF w ^ 8 + weberF1 w ^ 8) := by
  have h1 := n26_p53_zeta_pow
  have h2 := n26_p53_zeta_mul
  have h0 : cexp (-(π * I / 24)) ≠ 0 := Complex.exp_ne_zero _
  rw [weberF1_cusp_one hw, weberF2_cusp_one hw, mul_pow, mul_pow]
  generalize cexp (-(π * I / 24)) = ζ at h0 h1 h2 ⊢
  have h3 : cexp (π * I / 12) = (ζ ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left h2
  rw [h3]
  field_simp
  linear_combination (-(weberF1 w ^ 8)) * h1

/-- `𝔣(u)⁸/(𝔣₁(u)⁸ − 𝔣₂(u)⁸) = 𝔣₂(w)⁸/(𝔣(w)⁸ + 𝔣₁(w)⁸)` for `u = 1 − 1/w`. -/
theorem n26_p53_cusp {w : ℂ} (hw : 0 < w.im) :
    weberF (1 - 1 / w) ^ 8 / (weberF1 (1 - 1 / w) ^ 8 - weberF2 (1 - 1 / w) ^ 8) =
      weberF2 w ^ 8 / (weberF w ^ 8 + weberF1 w ^ 8) := by
  rw [n26_p53_sub_cusp hw, weberF_cusp_one hw, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 8 (Complex.exp_ne_zero _))]

/-- `𝔣(w)⁸ + 𝔣₁(w)⁸ = 2p^{−1/3}·D(p)`. -/
theorem n26_p53_add_eq (w : ℂ) :
    weberF w ^ 8 + weberF1 w ^ 8 = qOf (-w / 6) * (2 * n26_p53_D (qOf (w / 2))) := by
  rw [n26_p53_F_pow, n26_p53_F1_pow, n26_p53_D, qOf_half_sq]; ring

/-- `𝔣₂(w)⁸/(𝔣(w)⁸ + 𝔣₁(w)⁸) = 8p·A(p)`. -/
theorem n26_p53_prod (w : ℂ) :
    weberF2 w ^ 8 / (weberF w ^ 8 + weberF1 w ^ 8) =
      8 * qOf (w / 2) * n26_p53_A (qOf (w / 2)) := by
  rw [n26_p53_add_eq, n26_p53_F2_pow, n26_p53_A, n26_p53_N, qOf_half_sq,
    show 16 * (qOf (-w / 6) * qOf (w / 2)) * qPochhammerInf (-qOf w) (qOf w) ^ 8 =
      qOf (-w / 6) * (16 * qOf (w / 2) * qPochhammerInf (-qOf w) (qOf w) ^ 8) by ring,
    mul_div_mul_left _ _ (qOf_ne_zero _)]
  ring

/-- `s^h = R^{1/6}·e^{−πi/6}·(−iw)^{1/2}·p^{−5/12}·C(p)` for `u = 1 − 1/w`. -/
theorem n26_p53_sh_cusp {w : ℂ} (hw : 0 < w.im) :
    n18_sh (qOf ((1 - 1 / w) / 2)) =
      qOf ((1 - 1 / w) / 12) * cexp (-(π * I / 6)) * (-I * w) ^ (1 / 2 : ℂ) *
        qOf (-(5 * w) / 24) * n26_p53_C (qOf (w / 2)) := by
  have hu : 0 < (1 - 1 / w).im := by
    have := im_neg_inv_pos hw
    rw [show 1 - 1 / w = -1 / w + 1 by ring]
    simpa using this
  have h2 := n26_p53_zeta_mul
  have h0 : cexp (-(π * I / 24)) ≠ 0 := Complex.exp_ne_zero _
  have h4 : cexp (-(π * I / 6)) = cexp (-(π * I / 24)) ^ 4 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e1 : cexp (2 * π * I * w / 24) = qOf (w / 24) := by
    rw [qOf]; congr 1; ring
  have e2 : qOf (w / 24) * qOf (-w / 6) = qOf (-(5 * w) / 24) * qOf (w / 12) := by
    rw [← qOf_add, ← qOf_add]; congr 1; ring
  have hb : qPochhammerInf (-qOf w) (qOf w) ≠ 0 :=
    qPochhammerInf_neg_self_ne_zero (norm_qOf_lt_one hw)
  have h12 : qOf (w / 12) ≠ 0 := qOf_ne_zero _
  rw [n26_p53_sh_weber hu, n26_p53_sub_cusp hw, eta_cusp_one hw, weberF_cusp_one hw,
    n26_p53_add_eq, n26_p53_C, mul_pow, n26_p53_F2_sq, eta_eq_qPochhammerInf hw, e1, h4,
    qOf_half_sq]
  generalize cexp (-(π * I / 24)) = ζ at h0 h2 ⊢
  have h3 : cexp (π * I / 12) = (ζ ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left h2
  rw [h3]
  generalize qOf ((1 - 1 / w) / 12) = x
  generalize (-I * w) ^ (1 / 2 : ℂ) = s
  generalize n26_p53_D (qOf (w / 2)) = D
  generalize qPochhammerInf (qOf w) (qOf w) = J
  generalize qPochhammerInf (-qOf w) (qOf w) = b at hb ⊢
  generalize qOf (w / 24) = y1 at e2 ⊢
  generalize qOf (-w / 6) = y2 at e2 ⊢
  generalize qOf (-(5 * w) / 24) = y3 at e2 ⊢
  generalize qOf (w / 12) = y4 at e2 h12 ⊢
  field_simp
  linear_combination (x * s * J * D) * e2

/-! ### The O-terms are holomorphic and even -/

/-- `|p²| < 1` in the unit disc. -/
theorem n26_p53_norm_sq_lt {p : ℂ} (hp : p ∈ Metric.ball (0 : ℂ) 1) : ‖p ^ 2‖ < 1 := by
  rw [mem_ball_zero_iff] at hp
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp two_ne_zero

/-- `p ↦ (a(p); p²)∞` is holomorphic on the unit disc for entire `a`. -/
theorem n26_p53_differentiableOn {a : ℂ → ℂ} (ha : Differentiable ℂ a) :
    DifferentiableOn ℂ (fun p ↦ qPochhammerInf (a p) (p ^ 2)) (Metric.ball 0 1) :=
  differentiableOn_qPochhammerInf_comp Metric.isOpen_ball ha.differentiableOn
    (differentiable_pow 2).differentiableOn fun _ hp ↦ n26_p53_norm_sq_lt hp

/-- `N` is differentiable on the unit disc. -/
theorem n26_p53_differentiableOn_N : DifferentiableOn ℂ n26_p53_N (Metric.ball 0 1) :=
  (n26_p53_differentiableOn (a := fun p ↦ -p ^ 2) (by fun_prop)).pow 8

/-- `D` is differentiable on the unit disc. -/
theorem n26_p53_differentiableOn_D : DifferentiableOn ℂ n26_p53_D (Metric.ball 0 1) :=
  (((n26_p53_differentiableOn (a := fun p ↦ -p) (by fun_prop)).pow 8).add
    ((n26_p53_differentiableOn (a := fun p ↦ p) (by fun_prop)).pow 8)).div_const 2

/-- `C` is differentiable on the unit disc. -/
theorem n26_p53_differentiableOn_C : DifferentiableOn ℂ n26_p53_C (Metric.ball 0 1) :=
  ((n26_p53_differentiableOn (a := fun p ↦ p ^ 2) (by fun_prop)).mul
    n26_p53_differentiableOn_D).div
    ((n26_p53_differentiableOn (a := fun p ↦ -p ^ 2) (by fun_prop)).pow 2) fun _ hp ↦
      pow_ne_zero 2 (qPochhammerInf_neg_self_ne_zero (n26_p53_norm_sq_lt hp))

/-- `N` is holomorphic on the unit disc. -/
theorem n26_p53_analyticOnNhd_N : AnalyticOnNhd ℂ n26_p53_N (Metric.ball 0 1) :=
  n26_p53_differentiableOn_N.analyticOnNhd Metric.isOpen_ball

/-- `D` is holomorphic on the unit disc. -/
theorem n26_p53_analyticOnNhd_D : AnalyticOnNhd ℂ n26_p53_D (Metric.ball 0 1) :=
  n26_p53_differentiableOn_D.analyticOnNhd Metric.isOpen_ball

/-- `C` is holomorphic on the unit disc. -/
theorem n26_p53_analyticOnNhd_C : AnalyticOnNhd ℂ n26_p53_C (Metric.ball 0 1) :=
  n26_p53_differentiableOn_C.analyticOnNhd Metric.isOpen_ball

/-- `A = N/D` is holomorphic at every point of the unit disc with `D ≠ 0`. -/
theorem n26_p53_analyticAt_A {p : ℂ} (hp : ‖p‖ < 1) (hD : n26_p53_D p ≠ 0) :
    AnalyticAt ℂ n26_p53_A p :=
  (n26_p53_analyticOnNhd_N p (mem_ball_zero_iff.mpr hp)).div
    (n26_p53_analyticOnNhd_D p (mem_ball_zero_iff.mpr hp)) hD

/-- `N(p) ≠ 0` in the unit disc. -/
theorem n26_p53_N_ne_zero {p : ℂ} (hp : ‖p‖ < 1) : n26_p53_N p ≠ 0 :=
  pow_ne_zero 8 (qPochhammerInf_neg_self_ne_zero (n26_p53_norm_sq_lt (mem_ball_zero_iff.mpr hp)))

/-- `N` is even. -/
theorem n26_p53_N_neg (p : ℂ) : n26_p53_N (-p) = n26_p53_N p := by
  rw [n26_p53_N, n26_p53_N, neg_sq]

/-- `D` is even. -/
theorem n26_p53_D_neg (p : ℂ) : n26_p53_D (-p) = n26_p53_D p := by
  rw [n26_p53_D, n26_p53_D, neg_neg, neg_sq, add_comm]

/-- `A` is even. -/
theorem n26_p53_A_neg (p : ℂ) : n26_p53_A (-p) = n26_p53_A p := by
  rw [n26_p53_A, n26_p53_A, n26_p53_N_neg, n26_p53_D_neg]

/-- `C` is even. -/
theorem n26_p53_C_neg (p : ℂ) : n26_p53_C (-p) = n26_p53_C p := by
  rw [n26_p53_C, n26_p53_C, n26_p53_D_neg, neg_sq]

/-- `N(0) = 1`. -/
theorem n26_p53_N_zero : n26_p53_N 0 = 1 := by
  simp [n26_p53_N, qPochhammerInf_zero_eq_one (q := (0 : ℂ)) (by simp)]

/-- `D(0) = 1`. -/
theorem n26_p53_D_zero_eq : n26_p53_D 0 = 1 := by
  simp [n26_p53_D, qPochhammerInf_zero_eq_one (q := (0 : ℂ)) (by simp)]

/-- `A(0) = 1`. -/
theorem n26_p53_A_zero : n26_p53_A 0 = 1 := by
  rw [n26_p53_A, n26_p53_N_zero, n26_p53_D_zero_eq, div_one]

/-- `C(0) = 1`. -/
theorem n26_p53_C_zero : n26_p53_C 0 = 1 := by
  simp [n26_p53_C, n26_p53_D_zero_eq, qPochhammerInf_zero_eq_one (q := (0 : ℂ)) (by simp)]

/-! ### `A(p) = 1 − 20p² + O(p⁴)` -/

/-- If `f − 1 = O(g)` and `g = O(1)`, then `fⁿ − 1 = O(g)`. -/
theorem n26_p53_isBigO_pow_sub_one {l : Filter ℂ} {f g : ℂ → ℂ}
    (h : (fun p ↦ f p - 1) =O[l] g) (hg : g =O[l] fun _ ↦ (1 : ℂ)) (n : ℕ) :
    (fun p ↦ f p ^ n - 1) =O[l] g := by
  induction n with
  | zero => simpa using isBigO_zero g l
  | succ n ih =>
    have h1 : (fun p ↦ f p ^ n) =O[l] fun _ ↦ (1 : ℂ) := by
      have := (ih.trans hg).add (isBigO_refl (fun _ ↦ (1 : ℂ)) l)
      simpa using this
    have h2 : (fun p ↦ f p ^ n * (f p - 1)) =O[l] g := by
      simpa only [one_mul] using h1.mul h
    refine (h2.add ih).congr_left fun p ↦ ?_
    ring

/-- `c·t = O(p⁴)` at `0` for `c` continuous at `0` and `t = O(p⁴)`. -/
theorem n26_p53_isBigO_mul {c t : ℂ → ℂ} (hc : ContinuousAt c 0)
    (ht : t =O[𝓝 0] fun p : ℂ ↦ p ^ 4) : (fun p ↦ c p * t p) =O[𝓝 0] fun p : ℂ ↦ p ^ 4 := by
  simpa only [one_mul] using (hc.tendsto.isBigO_one ℂ).mul ht

/-- The tails: `(c(p)·p⁴; p²)⁸∞ − 1 = O(p⁴)` at `0` for `c` continuous at `0`. -/
theorem n26_p53_isBigO_tail {c : ℂ → ℂ} (hc : ContinuousAt c 0) :
    (fun p ↦ qPochhammerInf (c p * p ^ 4) (p ^ 2) ^ 8 - 1) =O[𝓝 0] fun p : ℂ ↦ p ^ 4 := by
  have ha := n26_p53_isBigO_mul hc (isBigO_refl (fun p : ℂ ↦ p ^ 4) (𝓝 0))
  have h4 : ContinuousAt (fun p : ℂ ↦ p ^ 4) 0 := by fun_prop
  have h2 : ContinuousAt (fun p : ℂ ↦ p ^ 2) 0 := by fun_prop
  have ha1 : ∀ᶠ p in 𝓝 (0 : ℂ), ‖c p * p ^ 4‖ ≤ 1 := by
    have h : ContinuousAt (fun p : ℂ ↦ ‖c p * p ^ 4‖) 0 := (hc.mul h4).norm
    exact (h.eventually_lt continuousAt_const (by simp)).mono fun _ h ↦ h.le
  have hq : ∀ᶠ p in 𝓝 (0 : ℂ), ‖p ^ 2‖ ≤ 1 / 2 := by
    have h : ContinuousAt (fun p : ℂ ↦ ‖p ^ 2‖) 0 := h2.norm
    exact (h.eventually_lt continuousAt_const (by simp)).mono fun _ h ↦ h.le
  exact n26_p53_isBigO_pow_sub_one (isBigO_qPochhammerInf_sub_one ha ha1 hq)
    (h4.tendsto.isBigO_one ℂ) 8

/-- `N(p) − (1 − 20p²)·D(p)` with the first factors of the products split off. -/
theorem n26_p53_expand {p : ℂ} (hp : ‖p‖ < 1) :
    n26_p53_N p - (1 - 20 * p ^ 2) * n26_p53_D p =
      (454 + 2232 * p ^ 2 + 8917 * p ^ 4 + 22244 * p ^ 6 + 45478 * p ^ 8 + 74684 * p ^ 10 +
        96685 * p ^ 12 + 110796 * p ^ 14 + 98490 * p ^ 16 + 77328 * p ^ 18 + 48207 * p ^ 20 +
        24156 * p ^ 22 + 9946 * p ^ 24 + 2652 * p ^ 26 + 559 * p ^ 28 + 20 * p ^ 30) * p ^ 4 +
      (1 + p ^ 2) ^ 8 * (qPochhammerInf (-1 * p ^ 4) (p ^ 2) ^ 8 - 1) +
      -((1 - 20 * p ^ 2) / 2 * ((1 + p) * (1 + p ^ 3)) ^ 8) *
        (qPochhammerInf (-p * p ^ 4) (p ^ 2) ^ 8 - 1) +
      -((1 - 20 * p ^ 2) / 2 * ((1 - p) * (1 - p ^ 3)) ^ 8) *
        (qPochhammerInf (p * p ^ 4) (p ^ 2) ^ 8 - 1) := by
  have hq := n26_p53_norm_sq_lt (mem_ball_zero_iff.mpr hp)
  have e0 := qPochhammerInf_eq_one_sub_mul (-p ^ 2) hq
  have e1 := qPochhammerInf_eq_qPochhammer_mul (-p) hq 2
  have e2 := qPochhammerInf_eq_qPochhammer_mul p hq 2
  simp only [qPochhammer, Finset.prod_range_succ, Finset.prod_range_zero, pow_zero, mul_one,
    one_mul, pow_one] at e1 e2
  rw [show -p ^ 2 * p ^ 2 = -1 * p ^ 4 by ring] at e0
  rw [show -p * (p ^ 2) ^ 2 = -p * p ^ 4 by ring] at e1
  rw [show p * (p ^ 2) ^ 2 = p * p ^ 4 by ring] at e2
  rw [n26_p53_N, n26_p53_D, e0, e1, e2]
  ring

/-- `N(p) − (1 − 20p²)·D(p) = O(p⁴)` at `0`. -/
theorem n26_p53_isBigO_sub :
    (fun p ↦ n26_p53_N p - (1 - 20 * p ^ 2) * n26_p53_D p) =O[𝓝 0] fun p : ℂ ↦ p ^ 4 := by
  have t0 := n26_p53_isBigO_tail (c := fun _ ↦ -1) continuousAt_const
  have t1 := n26_p53_isBigO_tail (c := fun p ↦ -p) (by fun_prop)
  have t2 := n26_p53_isBigO_tail (c := fun p ↦ p) (by fun_prop)
  have h0 := n26_p53_isBigO_mul (c := fun p ↦ 454 + 2232 * p ^ 2 + 8917 * p ^ 4 +
      22244 * p ^ 6 + 45478 * p ^ 8 + 74684 * p ^ 10 + 96685 * p ^ 12 + 110796 * p ^ 14 +
      98490 * p ^ 16 + 77328 * p ^ 18 + 48207 * p ^ 20 + 24156 * p ^ 22 + 9946 * p ^ 24 +
      2652 * p ^ 26 + 559 * p ^ 28 + 20 * p ^ 30) (by fun_prop)
    (isBigO_refl (fun p : ℂ ↦ p ^ 4) (𝓝 0))
  have h1 := n26_p53_isBigO_mul (c := fun p ↦ (1 + p ^ 2) ^ 8) (by fun_prop) t0
  have h2 := n26_p53_isBigO_mul
    (c := fun p ↦ -((1 - 20 * p ^ 2) / 2 * ((1 + p) * (1 + p ^ 3)) ^ 8)) (by fun_prop) t1
  have h3 := n26_p53_isBigO_mul
    (c := fun p ↦ -((1 - 20 * p ^ 2) / 2 * ((1 - p) * (1 - p ^ 3)) ^ 8)) (by fun_prop) t2
  refine (((h0.add h1).add h2).add h3).congr' ?_ EventuallyEq.rfl
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with p hp
  exact (n26_p53_expand (mem_ball_zero_iff.mp hp)).symm

/-- `A(p) = 1 − 20p² + O(p⁴)` at `p = 0`. -/
theorem n26_p53_isBigO_A :
    (fun p ↦ n26_p53_A p - (1 - 20 * p ^ 2)) =O[𝓝 0] fun p : ℂ ↦ p ^ 4 := by
  have hD : ContinuousAt n26_p53_D 0 :=
    (n26_p53_differentiableOn_D.continuousOn).continuousAt (Metric.ball_mem_nhds 0 one_pos)
  have hD0 : n26_p53_D 0 ≠ 0 := by rw [n26_p53_D_zero_eq]; exact one_ne_zero
  have h := n26_p53_isBigO_mul (hD.inv₀ hD0) n26_p53_isBigO_sub
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [hD.eventually_ne hD0] with p hp
  rw [n26_p53_A, Pi.inv_apply]
  field_simp

/-! ### The zero of `D` -/

/-- `Im(1 − 1/w) > 0` for `Im w > 0`. -/
theorem n26_p53_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < (1 - 1 / w).im := by
  have := im_neg_inv_pos hw
  rw [show 1 - 1 / w = -1 / w + 1 by ring]
  simpa using this

/-- `D(i·e^{−π/2}) = 0`, and `|i·e^{−π/2}| < 1`: the function `A = N/D` of the first formula of
Lemma P53 has a pole in the unit disc (`N` has no zero there, `n26_p53_N_ne_zero`). The point
is `p = e^{πiw}` at `w = (1 + i)/2`, that is `u = i`, the zero of `s^h`. -/
theorem n26_p53_D_zero :
    n26_p53_D (I * (Real.exp (-(π / 2)) : ℝ)) = 0 ∧ ‖I * ((Real.exp (-(π / 2)) : ℝ) : ℂ)‖ < 1 := by
  have hw : 0 < ((1 + I) / 2).im := by
    rw [show (1 + I) / 2 = (1 + I) * ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.mul_im]
    simp
  have hI : 0 < I.im := by simp
  have hu : 1 - 1 / ((1 + I) / 2) = I := by
    have h2 : (1 + I) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h
      simp at this
    field_simp
    linear_combination -I_sq
  have h1 := weberF1_neg_inv hI
  rw [show -1 / I = I by rw [neg_div, one_div, inv_I, neg_neg]] at h1
  have h2 := n26_p53_sub_cusp hw
  rw [hu, h1, sub_self, n26_p53_add_eq] at h2
  have hp : qOf ((1 + I) / 2 / 2) = I * (Real.exp (-(π / 2)) : ℝ) := by
    rw [qOf, show 2 * (π : ℂ) * I * ((1 + I) / 2 / 2) = π / 2 * I + (-(π / 2) : ℝ) by
      push_cast; linear_combination (π / 2 : ℂ) * I_sq, Complex.exp_add,
      Complex.exp_pi_div_two_mul_I, Complex.ofReal_exp]
  rw [hp] at h2
  have h3 : cexp (-(π * I / 24)) ^ 8 ≠ 0 := pow_ne_zero 8 (Complex.exp_ne_zero _)
  have h4 : qOf (-((1 + I) / 2) / 6) ≠ 0 := qOf_ne_zero _
  refine ⟨?_, ?_⟩
  · have := h2.symm
    simpa [h3, h4] using this
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith [Real.pi_pos]

/-! ### Lemma P53 -/

/-- **Lemma P53** (v84): let `u = 1 − 1/w`, `p = e^{πiw}`. Then
`Π⁶J_B/s^h = 𝔣(u)⁸/(𝔣₁(u)⁸ − 𝔣₂(u)⁸) = 𝔣₂(w)⁸/(𝔣(w)⁸ + 𝔣₁(w)⁸) = 8p·(1 − 20p² + O(p⁴))` and
`s^h = R^{1/6}·e^{−πi/6}·(−iw)^{1/2}·p^{−5/12}·(1 + O(p²))`, where the O-terms are power series
in `p²` (convergent near `p = 0`; the second for `|p| < 1`).

Scope: `w ∈ ℂ`, `Im w > 0`, `u = 1 − 1/w`, `R = e^{πiu}`, `p = e^{πiw}`; `Π = (−R; R²)∞`,
`J_B = (R²; R²)∞`, `s^h` is `n18_sh` (the product formula of v67), `𝔣`, `𝔣₁`, `𝔣₂` are
`QSeries.Modular.weberF`, `weberF1`, `weberF2` (the products of v67), `R^{1/6} = e^{πiu/6}`,
`p^{−5/12} = e^{−5πiw/12}`, `(−iw)^{1/2}` the principal branch. The classical facts (W) of v67
are proved (`QSeries.Modular.weberF_pow_eight`, `weberF_cusp_one`, `eta_cusp_one`, …). The
O-terms are explicit: `1 − 20p² + O(p⁴)` is `A(p) = N(p)/D(p)` (`n26_p53_A`) and `1 + O(p²)`
is `C(p) = (p²; p²)∞·D(p)/(−p²; p²)²∞` (`n26_p53_C`) with `N = (−p²; p²)⁸∞`,
`D = ½[(−p; p²)⁸∞ + (p; p²)⁸∞]`; "power series in `p²`" is: `N`, `D`, `C` are holomorphic on
the unit disc and even, `A` is even and holomorphic wherever `D ≠ 0` (in particular near `0`),
all have the value `1` at `0`, and `A(p) − (1 − 20p²) = O(p⁴)` at `0`. Correction of the text:
it says that both series converge for `|p| < 1`. This holds for the second (`C`) but not for
the first: `D(i·e^{−π/2}) = 0` and `N` has no zero in the disc (`n26_p53_D_zero`,
`n26_p53_N_ne_zero`), so `A` has a pole at `p = i·e^{−π/2}` (`w = (1 + i)/2`, `u = i`, a zero
of `s^h`) and its series has radius of convergence at most `e^{−π/2}`. At the zeros of `s^h`
the three quotients are `x/0 = 0` in Lean; the text tacitly excludes them.
[formalises: v84 Lemma P53] -/
theorem n26_lemmaP53 :
    (∀ w u : ℂ, 0 < w.im → u = 1 - 1 / w →
      qPochhammerInf (-cexp (π * I * u)) (cexp (π * I * u) ^ 2) ^ 6 *
          qPochhammerInf (cexp (π * I * u) ^ 2) (cexp (π * I * u) ^ 2) /
            n18_sh (cexp (π * I * u)) =
          weberF u ^ 8 / (weberF1 u ^ 8 - weberF2 u ^ 8) ∧
        weberF u ^ 8 / (weberF1 u ^ 8 - weberF2 u ^ 8) =
          weberF2 w ^ 8 / (weberF w ^ 8 + weberF1 w ^ 8) ∧
        weberF2 w ^ 8 / (weberF w ^ 8 + weberF1 w ^ 8) =
          8 * cexp (π * I * w) * n26_p53_A (cexp (π * I * w)) ∧
        n18_sh (cexp (π * I * u)) =
          cexp (π * I * u / 6) * cexp (-(π * I / 6)) * (-I * w) ^ (1 / 2 : ℂ) *
            cexp (-(5 * π * I * w / 12)) * n26_p53_C (cexp (π * I * w))) ∧
    (AnalyticOnNhd ℂ n26_p53_N (Metric.ball 0 1) ∧
      AnalyticOnNhd ℂ n26_p53_D (Metric.ball 0 1) ∧
      AnalyticOnNhd ℂ n26_p53_C (Metric.ball 0 1) ∧
      ∀ p : ℂ, ‖p‖ < 1 → n26_p53_D p ≠ 0 → AnalyticAt ℂ n26_p53_A p) ∧
    (∀ p : ℂ, n26_p53_N (-p) = n26_p53_N p ∧ n26_p53_D (-p) = n26_p53_D p ∧
      n26_p53_A (-p) = n26_p53_A p ∧ n26_p53_C (-p) = n26_p53_C p) ∧
    (n26_p53_N 0 = 1 ∧ n26_p53_D 0 = 1 ∧ n26_p53_A 0 = 1 ∧ n26_p53_C 0 = 1) ∧
    (fun p ↦ n26_p53_A p - (1 - 20 * p ^ 2)) =O[𝓝 0] fun p : ℂ ↦ p ^ 4 := by
  refine ⟨fun w u hw hu ↦ ?_, ⟨n26_p53_analyticOnNhd_N, n26_p53_analyticOnNhd_D,
    n26_p53_analyticOnNhd_C, fun p hp hD ↦ n26_p53_analyticAt_A hp hD⟩,
    fun p ↦ ⟨n26_p53_N_neg p, n26_p53_D_neg p, n26_p53_A_neg p, n26_p53_C_neg p⟩,
    ⟨n26_p53_N_zero, n26_p53_D_zero_eq, n26_p53_A_zero, n26_p53_C_zero⟩, n26_p53_isBigO_A⟩
  subst hu
  have hu := n26_p53_im_pos hw
  have e6 : cexp (π * I * (1 - 1 / w) / 6) = qOf ((1 - 1 / w) / 12) := by
    rw [qOf]; congr 1; ring
  have e12 : cexp (-(5 * π * I * w / 12)) = qOf (-(5 * w) / 24) := by
    rw [qOf]; congr 1; ring
  refine ⟨?_, n26_p53_cusp hw, ?_, ?_⟩
  · rw [n26_p53_exp_eq, qOf_half_sq]
    exact n26_p53_quot hu
  · rw [n26_p53_exp_eq]
    exact n26_p53_prod w
  · rw [n26_p53_exp_eq, n26_p53_exp_eq, e6, e12]
    exact n26_p53_sh_cusp hw

end MockTheta.N26
