module

public import MockTheta.N73AThm28
public import MockTheta.N60ALemmaP3
public import MockTheta.N65BCorC
public import QSeries.Modular.EichlerCusp
public import MockTheta.Law
import Mathlib.Tactic

/-!
# Theorem 33 of v51: the kernel integrals of `(φ₀, φ₁)` are a period integral

Notation of v51: `ĝ = N60.n60a_g` (the theta pair `(g₁, −g₇)`), `κ = e^{−πi/4}/(2√120)`
(`N60.n60a_kappa`), `𝒮 = N26.n26_p4_S`, `P(τ) = κ·∫₀^{i∞} ĝ(z)(z + τ)^{−1/2} dz` continued to the
cut plane (`QSeries.Modular.eichlerP n60a_g n60a_kappa`: the imaginary axis for `Im τ ≥ 0`,
the ray through `−τ` below the axis), `Q(a, u) = κ·∫_a^{a+i∞} ĝ(z)(z + u)^{−1/2} dz`
(`QSeries.Modular.eichlerQ`), `c(τ) = e^{πi/4}τ^{−1/2}` (`QSeries.Modular.eichlerC`).

* `n73a_gAB_eq`: `g^{AB}(z) = D₁⁻¹·ĝ(z + 1)` (Corollary C);
* `n73a_eN_gAB`: the Mordell period integral of Corollary C as `D₁⁻¹·Q(1, u − 1)`;
* `n73a_N2_eq`: the two halves of the proof, `N(τ) = Q(−1, τ) − c(τ)·𝒮·Q(1, −1/τ)`;
* `n73a_N2_eq_P`: `N = P` above the axis (the contour argument is the period relation of
  `Q` from the cusp `−1`, `QSeries.Modular.eichler_above_cusp`);
* `n73a_thm33`: **Theorem 33**.
-/

@[expose] public section

open Complex Set MeasureTheory Matrix QSeries.Modular ComplexConjugate
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.N26 MockTheta.N60 MockTheta.N65 MockTheta.N16

/-! ## `g^{AB}` and `ĝ` -/

/-- `diag(e^{−πi/60}, e^{−49πi/60})`, the multiplier of `ĝ` under `z ↦ z − 2`. -/
def n73a_Dg : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![cexp (-(π * I / 60)), cexp (-(49 * π * I / 60))]

/-- `g^{AB}(z) = D₁⁻¹·ĝ(z + 1)`. -/
theorem n73a_gAB_eq (z : ℂ) : n26_p4_gAB z = n60a_D1inv *ᵥ n60a_g (z + 1) := by
  ext i
  simp only [n60a_D1inv, Matrix.mulVec_diagonal, n26_p4_gAB, n60a_g, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have h := congrFun (n60a_corC_twist n) i
  simp only [n60a_D1inv, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  rw [show π * I * (n : ℂ) ^ 2 * (z + 1) / 120 =
    π * I * (n : ℂ) ^ 2 * z / 120 + π * I * ((n : ℤ) : ℂ) ^ 2 / 120 by push_cast; ring,
    Complex.exp_add]
  push_cast
  ring

/-- `ĝ(z − 1) = diag(e^{−πi/60}, e^{−49πi/60})·ĝ(z + 1)`. -/
theorem n73a_g_sub_one (z : ℂ) : n60a_g (z - 1) = n73a_Dg *ᵥ n60a_g (z + 1) := by
  have := n60a_T2_law (z + 1)
  rw [show z + 1 - 2 = z - 1 by ring] at this
  exact this

theorem n73a_Dg_norm (i : Fin 2) : ‖n73a_Dg i i‖ = 1 := by
  fin_cases i
  · simp [n73a_Dg, Complex.norm_exp]
  · simp [n73a_Dg, Complex.norm_exp]

/-- `ĝ` is bounded in the sectors at the cusps `−1` and `1`. -/
theorem n73a_g_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ v : ℂ, 0 < v.im → |v.re| ≤ v.im → v.im ≤ 1 →
    ‖n60a_g (v - 1)‖ ≤ B ∧ ‖n60a_g (v + 1)‖ ≤ B := by
  have hE : Even (120 : ℕ) := by decide
  obtain ⟨B1, h1⟩ := oddCharTheta_bdd_sector (M := 120) (by norm_num)
    (periodic_twist hE n60a_c1_periodic (-1)) (odd_twist n60a_c1_neg _)
  obtain ⟨B7, h7⟩ := oddCharTheta_bdd_sector (M := 120) (by norm_num)
    (periodic_twist hE n60a_c7_periodic (-1)) (odd_twist n60a_c7_neg _)
  refine ⟨|B1| + |B7|, by positivity, fun v hv hre hv1 ↦ ?_⟩
  have a1 := h1 v hv hre hv1
  have a7 := h7 v hv hre hv1
  obtain ⟨g0, g1⟩ := n60a_g_sub_one v
  have hc : ∀ i, ‖n60a_g (v - 1) i‖ ≤ |B1| + |B7| := fun i ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, g0]
      linarith [le_abs_self B1, abs_nonneg B7]
    · simp only [Fin.mk_one, g1, norm_neg]
      linarith [le_abs_self B7, abs_nonneg B1]
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 hc,
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_⟩
  have e := congrFun (n73a_g_sub_one v) i
  rw [n73a_Dg, Matrix.mulVec_diagonal] at e
  have := hc i
  rw [e, norm_mul] at this
  have hd : ‖(![cexp (-(π * I / 60)), cexp (-(49 * π * I / 60))] : Fin 2 → ℂ) i‖ = 1 := by
    fin_cases i <;> simp [Complex.norm_exp]
  rw [hd, one_mul] at this
  exact this

theorem n73a_bdd_neg_one : ∃ B : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 →
    ‖n60a_g (((-1 : ℝ) : ℂ) + I * s)‖ ≤ B := by
  obtain ⟨B, -, hB⟩ := n73a_g_bdd
  refine ⟨B, fun s hs hs1 ↦ ?_⟩
  have := (hB (I * s) (by simpa using hs) (by simp [hs.le]) (by simpa using hs1)).1
  rw [show I * (s : ℂ) - 1 = ((-1 : ℝ) : ℂ) + I * s by push_cast; ring] at this
  exact this

theorem n73a_bdd_sector_one : ∃ B : ℝ, ∀ w : ℂ, 0 < w.im → w.im ≤ 1 → |w.re - 1| ≤ w.im →
    ‖n60a_g w‖ ≤ B := by
  obtain ⟨B, -, hB⟩ := n73a_g_bdd
  refine ⟨B, fun w hw hw1 hsec ↦ ?_⟩
  have := (hB (w - 1) (by simpa using hw) (by simpa using hsec) (by simpa using hw1)).2
  rwa [sub_add_cancel] at this

theorem n73a_bdd_one : ∃ B : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 →
    ‖n60a_g (((1 : ℝ) : ℂ) + I * s)‖ ≤ B := by
  obtain ⟨B, hB⟩ := n73a_bdd_sector_one
  exact ⟨B, fun s hs hs1 ↦ hB _ (by simpa using hs) (by simpa using hs1) (by simp [hs.le])⟩

/-! ## The Mordell period integral as a vertical integral from `1` -/

/-- `∫₀^{i∞} g^{AB}(z)(z + u)^{−1/2} dz = D₁⁻¹·∫_1^{1+i∞} ĝ(z)(z + u − 1)^{−1/2} dz`. -/
theorem n73a_eN_gAB (K : ℂ) {u : ℂ} (hu : 0 < u.im) :
    eichlerN n26_p4_gAB K u I = n60a_D1inv *ᵥ eichlerQ n60a_g K (((1 : ℝ) : ℂ)) (u - 1) := by
  obtain ⟨B, hB⟩ := n73a_bdd_one
  have hu1 : 0 < (u - 1).im := by simpa using hu
  have hint := integrableOn_vert_cusp n60a_hyp (x₀ := 1) hu1 hB
  unfold eichlerN eichlerQ
  rw [Matrix.mulVec_smul, ← integral_mulVec hint]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Matrix.mulVec_smul, n73a_gAB_eq, show ((1 : ℝ) : ℂ) + I * t + (u - 1) = I * t + u by
    push_cast; ring, show I * (t : ℂ) + 1 = ((1 : ℝ) : ℂ) + I * t by push_cast; ring]

/-- `Q(−1, τ) = diag(e^{−πi/60}, e^{−49πi/60})·Q(1, τ − 2)`. -/
theorem n73a_Q_neg_one (K : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    eichlerQ n60a_g K (((-1 : ℝ) : ℂ)) τ =
      n73a_Dg *ᵥ eichlerQ n60a_g K (((1 : ℝ) : ℂ)) (τ - 2) := by
  obtain ⟨B, hB⟩ := n73a_bdd_one
  have hu1 : 0 < (τ - 2).im := by simpa using hτ
  have hint := integrableOn_vert_cusp n60a_hyp (x₀ := 1) hu1 hB
  unfold eichlerQ
  rw [Matrix.mulVec_smul, ← integral_mulVec hint]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Matrix.mulVec_smul]
  have e := n73a_g_sub_one (I * t)
  rw [show I * (t : ℂ) - 1 = ((-1 : ℝ) : ℂ) + I * t by push_cast; ring,
    show I * (t : ℂ) + 1 = ((1 : ℝ) : ℂ) + I * t by push_cast; ring] at e
  rw [e]
  congr 3
  push_cast; ring

/-! ## Matrices -/

theorem n73a_D1_D1inv : n73a_D1 * n60a_D1inv = 1 := by
  rw [n73a_D1, n60a_D1inv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp [← Complex.exp_add]

theorem n73a_V_S_D1inv : n26_p4_S * n73a_D1 * n26_p4_S * n26_p4_S * n60a_D1inv = n26_p4_S := by
  rw [Matrix.mul_assoc (n26_p4_S * n73a_D1) n26_p4_S n26_p4_S, n73a_S_mul_S, Matrix.mul_one,
    Matrix.mul_assoc, n73a_D1_D1inv, Matrix.mul_one]

theorem n73a_V_D_S_D1inv :
    n26_p4_S * n73a_D1 * n26_p4_S * n73a_D * n26_p4_S * n60a_D1inv =
      cexp (-(π * I / 4)) • n73a_Dg := by
  have h := n73a_S_D1_S_D_S_D1
  have e : n26_p4_S * n73a_D1 * n26_p4_S * n73a_D * n26_p4_S =
      cexp (-(π * I / 4)) • n60a_D1inv := by
    calc _ = n26_p4_S * n73a_D1 * n26_p4_S * n73a_D * n26_p4_S * (n73a_D1 * n60a_D1inv) := by
          rw [n73a_D1_D1inv, Matrix.mul_one]
      _ = (n26_p4_S * n73a_D1 * n26_p4_S * n73a_D * n26_p4_S * n73a_D1) * n60a_D1inv := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.smul_mul, Matrix.one_mul]
  rw [e, Matrix.smul_mul, n60a_D1inv, Matrix.diagonal_mul_diagonal, n73a_Dg]
  congr 2
  ext i
  fin_cases i <;> simp [← Complex.exp_add] <;> ring_nf

/-! ## Roots -/

theorem n73a_negI_cpow {τ : ℂ} (hτ : 0 < τ.im) (s : ℂ) :
    (-I * τ) ^ s = (-I) ^ s * τ ^ s := by
  refine mul_cpow ⟨?_, ?_⟩ s <;> rw [arg_neg_I]
  · linarith [arg_nonneg_iff.2 hτ.le, Real.pi_pos]
  · linarith [arg_le_pi τ, Real.pi_pos]

theorem n73a_negI_cpow_half : (-I) ^ (-(1 / 2 : ℂ)) = cexp (π * I / 4) := by
  rw [cpow_def_of_ne_zero (by simp), log_neg_I]
  congr 1
  ring

/-- `(−iτ)^{−1/2} = c(τ)` above the axis. -/
theorem n73a_negI_eichlerC {τ : ℂ} (hτ : 0 < τ.im) :
    (-I * τ) ^ (-(1 / 2 : ℂ)) = eichlerC τ := by
  rw [n73a_negI_cpow hτ, n73a_negI_cpow_half, eichlerC]

/-- `i·(−iτ)^{1/2}/τ = (−iτ)^{−1/2}`. -/
theorem n73a_root_quot {τ : ℂ} (hτ : 0 < τ.im) :
    I * (-I * τ) ^ (1 / 2 : ℂ) = τ * (-I * τ) ^ (-(1 / 2 : ℂ)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  have hx : -I * τ ≠ 0 := mul_ne_zero (by simp) hτ0
  rw [show (1 / 2 : ℂ) = 1 + -(1 / 2 : ℂ) by ring, cpow_add _ _ hx, cpow_one]
  ring_nf
  rw [I_sq]
  ring

/-! ## Constants -/

theorem n73a_eichlerQ_smul (k k' a u : ℂ) :
    eichlerQ n60a_g (k * k') a u = k • eichlerQ n60a_g k' a u := by
  unfold eichlerQ; rw [smul_smul]

theorem n73a_sqrt_prod : √15 * √120 = 30 * √2 := by
  rw [← Real.sqrt_mul (by norm_num), show (15 : ℝ) * 120 = 30 ^ 2 * 2 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- `(√15·t/π)·π e^{−πi/4}/(6√2·10t) = κ`. -/
theorem n73a_const {t : ℂ} (ht : t ≠ 0) :
    ((√15 : ℝ) : ℂ) * t / π * (π * cexp (-(π * I / 4)) / (6 * ((√2 : ℝ) : ℂ) * (10 * t))) =
      n60a_kappa := by
  have hr : ((√15 : ℝ) : ℂ) * ((√120 : ℝ) : ℂ) = 30 * ((√2 : ℝ) : ℂ) := by
    exact_mod_cast n73a_sqrt_prod
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √2 := by positivity
    exact_mod_cast this.ne'
  have h120 : ((√120 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √120 := by positivity
    exact_mod_cast this.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold n60a_kappa
  field_simp
  linear_combination 2 * hr

theorem n73a_t_ne {τ : ℂ} (hτ : 0 < τ.im) : n73a_t τ ≠ 0 := by
  have hτ1 : τ - 1 ≠ 0 := fun h ↦ by
    have : (τ - 1).im = 0 := by rw [h, zero_im]
    simp at this; linarith
  unfold n73a_t
  exact div_ne_zero (by simp [Real.pi_ne_zero, I_ne_zero]) hτ1

theorem n73a_t_re {τ : ℂ} (hτ : 0 < τ.im) : 0 < (10 * n73a_t τ).re ∧
    0 < (10 * τ * n73a_t τ).re := by
  have hτ1 : τ - 1 ≠ 0 := fun h ↦ by
    have : (τ - 1).im = 0 := by rw [h, zero_im]
    simp at this; linarith
  have hN : 0 < normSq (τ - 1) := normSq_pos.2 hτ1
  constructor
  · rw [n73a_t, mul_div_assoc', div_re]
    simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero, I_re, mul_im,
      zero_mul, add_zero, I_im, mul_one, sub_self, sub_re, one_re, zero_div, sub_im, one_im,
      zero_add]
    apply div_pos _ hN
    nlinarith [Real.pi_pos]
  · rw [n73a_t, mul_div_assoc', div_re]
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, ofReal_re, ofReal_im, mul_zero,
      I_re, mul_im, add_zero, I_im, mul_one, sub_self, zero_sub, sub_re, one_re, neg_mul, sub_im,
      one_im]
    rw [← add_div]
    apply div_pos _ hN
    nlinarith [Real.pi_pos]

/-! ## The theorem -/

/-- **The two halves** of the proof of Theorem 33: for `Im τ > 0`,
`N(τ) = Q(−1, τ) − c(τ)·𝒮·Q(1, −1/τ)`. -/
theorem n73a_N2_eq {τ : ℂ} (hτ : 0 < τ.im) :
    n73a_N2 τ = eichlerQ n60a_g n60a_kappa (((-1 : ℝ) : ℂ)) τ -
      eichlerC τ • (n26_p4_S *ᵥ eichlerQ n60a_g n60a_kappa (((1 : ℝ) : ℂ)) (-1 / τ)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  have ht := n73a_t_ne hτ
  obtain ⟨hr1, hr2⟩ := n73a_t_re hτ
  have hτ1 : τ - 1 ≠ 0 := fun h ↦ by
    have : (τ - 1).im = 0 := by rw [h, zero_im]
    simp at this; linarith
  have hu1 : 20 * π * I / (10 * n73a_t τ) = τ - 1 := by
    rw [n73a_t]; field_simp; ring
  have hu2 : 20 * π * I / (10 * τ * n73a_t τ) = -1 / τ + 1 := by
    rw [n73a_t]; field_simp; ring
  have hi1 : 0 < (τ - 1).im := by simpa using hτ
  have hi2 : 0 < (-1 / τ + 1).im := by simpa using im_neg_one_div_pos hτ
  have L1 := n65b_L_formula hr1
  have L2 := n65b_L_formula hr2
  rw [hu1, n73a_eN_gAB _ hi1, show τ - 1 - 1 = τ - 2 by ring] at L1
  rw [hu2, n73a_eN_gAB _ hi2, show -1 / τ + 1 - 1 = -1 / τ by ring] at L2
  have e1 : (n26_p4_S * n73a_D1 * n26_p4_S) *ᵥ (n73a_D *ᵥ n73a_L (10 * n73a_t τ)) =
      cexp (-(π * I / 4)) • eichlerQ n60a_g
        (π * cexp (-(π * I / 4)) / (6 * ((√2 : ℝ) : ℂ) * (10 * n73a_t τ))) (((-1 : ℝ) : ℂ)) τ := by
    rw [n73a_L, L1, n73a_Q_neg_one _ hτ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, ← n73a_V_D_S_D1inv]
  have e2 : (n26_p4_S * n73a_D1 * n26_p4_S) *ᵥ n73a_L (10 * τ * n73a_t τ) =
      n26_p4_S *ᵥ eichlerQ n60a_g
        (π * cexp (-(π * I / 4)) / (6 * ((√2 : ℝ) : ℂ) * (10 * τ * n73a_t τ))) (((1 : ℝ) : ℂ))
        (-1 / τ) := by
    rw [n73a_L, L2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, n73a_V_S_D1inv]
  rw [n73a_N2, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, e1, e2]
  have k1 := n73a_const ht
  set K := π * cexp (-(π * I / 4)) / (6 * ((√2 : ℝ) : ℂ) * (10 * n73a_t τ)) with hK
  have hK2 : π * cexp (-(π * I / 4)) / (6 * ((√2 : ℝ) : ℂ) * (10 * τ * n73a_t τ)) =
      τ⁻¹ * K := by
    rw [hK]; field_simp
  have hk : n60a_kappa ≠ 0 := by
    unfold n60a_kappa
    have : (0 : ℝ) < √120 := by positivity
    exact div_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero two_ne_zero (by exact_mod_cast this.ne'))
  have hKk : K = (((√15 : ℝ) : ℂ) * n73a_t τ / π)⁻¹ * n60a_kappa := by
    rw [← k1]
    have : ((√15 : ℝ) : ℂ) * n73a_t τ / π ≠ 0 := by
      have h15 : (0 : ℝ) < √15 := by positivity
      exact div_ne_zero (mul_ne_zero (by exact_mod_cast h15.ne') ht)
        (by exact_mod_cast Real.pi_ne_zero)
    field_simp
  rw [hK2, hKk, show τ⁻¹ * ((((√15 : ℝ) : ℂ) * n73a_t τ / π)⁻¹ * n60a_kappa) =
      τ⁻¹ * (((√15 : ℝ) : ℂ) * n73a_t τ / π)⁻¹ * n60a_kappa by ring,
    n73a_eichlerQ_smul, n73a_eichlerQ_smul, Matrix.mulVec_smul, ← n73a_negI_eichlerC hτ]
  have hc : (((√15 : ℝ) : ℂ) * n73a_t τ / π) ≠ 0 := by
    have h15 : (0 : ℝ) < √15 := by positivity
    exact div_ne_zero (mul_ne_zero (by exact_mod_cast h15.ne') ht)
      (by exact_mod_cast Real.pi_ne_zero)
  have hroot := n73a_root_quot hτ
  have he : cexp (π * I / 4) * cexp (-(π * I / 4)) = 1 := by
    rw [← Complex.exp_add]; simp
  simp only [smul_sub, smul_smul]
  congr 1
  · rw [show ((√15 : ℝ) : ℂ) * n73a_t τ / π * (cexp (π * I / 4) * (cexp (-(π * I / 4)) *
      (((√15 : ℝ) : ℂ) * n73a_t τ / π)⁻¹)) = cexp (π * I / 4) * cexp (-(π * I / 4)) by
      field_simp, he, one_smul]
  · congr 1
    rw [hroot]
    field_simp

/-- `N = P` above the axis. -/
theorem n73a_N2_eq_P {τ : ℂ} (hτ : 0 < τ.im) :
    n73a_N2 τ = eichlerN n60a_g n60a_kappa τ I := by
  obtain ⟨B₁, hB₁⟩ := n73a_bdd_neg_one
  obtain ⟨B₂, hB₂⟩ := n73a_bdd_sector_one
  have h := eichler_above_cusp n60a_hyp n60a_kappa (x₀ := -1) (by norm_num) hτ hB₁
    (B₂ := B₂) (fun w hw hw1 hsec ↦ hB₂ w hw hw1 (by simpa using hsec))
  rw [show ((-1 / -1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) by norm_num] at h
  rw [n73a_N2_eq hτ, h]
  abel

/-- **Theorem 33** of v51: `N(τ) = P(τ)` on the cut plane `ℂ ∖ (−∞, 0]`, where
`P(τ) = κ·∫₀^{i∞} ĝ(z)(z + τ)^{−1/2} dz`, `κ = e^{−πi/4}/(2√120)`, `ĝ = (g₁, −g₇)`.

Scope: `N(τ) = Φ̃(τ) − (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ)` above the axis (by Theorem 28 this is the text's
`N`, both in the Mordell form `n73a_N2` of Theorem 28 (ii), proved here equal to `P`, and in the
kernel-integral form of Theorem 28 (i)); the given input "holomorphy of `N` on the cut plane"
is the hypothesis that `N` is a holomorphic function on `slitPlane` with these values above the
axis. `P = eichlerP n60a_g n60a_kappa` (the imaginary axis for `Im τ ≥ 0`, the ray through `−τ`
below, which by `QSeries.Modular.eichlerN_ray_eq` is any ray passing to the right of `−τ`).
The contour argument of the text is the period relation of the vertical integral from the cusp
`−1` (`QSeries.Modular.eichler_above_cusp`).

[formalises: v51 Theorem 33] -/
theorem n73a_thm33 :
    (∀ τ : ℂ, 0 < τ.im →
      n73a_N2 τ = eichlerP n60a_g n60a_kappa τ ∧
      n73a_Phi τ - (-I * τ) ^ (-(1 / 2 : ℂ)) • (n26_p4_S *ᵥ n73a_Phi (-1 / τ)) =
        eichlerP n60a_g n60a_kappa τ) ∧
    ∀ N : ℂ → Fin 2 → ℂ, DifferentiableOn ℂ N slitPlane →
      (∀ τ : ℂ, 0 < τ.im →
        N τ = n73a_Phi τ - (-I * τ) ^ (-(1 / 2 : ℂ)) • (n26_p4_S *ᵥ n73a_Phi (-1 / τ))) →
      EqOn N (eichlerP n60a_g n60a_kappa) slitPlane := by
  have up : ∀ τ : ℂ, 0 < τ.im →
      n73a_N2 τ = eichlerP n60a_g n60a_kappa τ ∧
      n73a_Phi τ - (-I * τ) ^ (-(1 / 2 : ℂ)) • (n26_p4_S *ᵥ n73a_Phi (-1 / τ)) =
        eichlerP n60a_g n60a_kappa τ := fun τ hτ ↦ by
    have h1 : n73a_N2 τ = eichlerP n60a_g n60a_kappa τ := by
      rw [eichlerP_of_im_nonneg _ hτ.le, n73a_N2_eq_P hτ]
    refine ⟨h1, ?_⟩
    rw [← h1, n73a_thm28_ii hτ]
    abel
  refine ⟨up, fun N hN hNu ↦ eqOn_eichlerP n60a_hyp n60a_kappa hN fun u hu ↦ ?_⟩
  rw [hNu u hu, (up u hu).2, eichlerP_of_im_nonneg _ hu.le]

/-- **Corollary A** of v51 (Observation F1 of v38): for `Im τ < 0` the continued law
`G(τ) = c(τ)·𝒮·G(−1/τ) + N(τ)` has the solution `½·Θ̂(τ) = ½·(Θ₁, −Θ₇)(τ)
= κ·∫_{−τ}^{i∞} ĝ(z)(z + τ)^{−1/2} dz`, and no other.

Scope: `N` is any holomorphic function on the cut plane equal to
`Φ̃(τ) − (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ)` above the axis (the hypothesis of Theorem 33, `n73a_thm33`);
`c(τ) = e^{πi/4}τ^{−1/2}` (`eichlerC`), `Θ̂ = N60.n60a_Theta`, the path from `−τ` vertical.
The reading in terms of `A(−1/r)`, `B(−1/r)` (v38) is not restated.

[formalises: v51 Corollary A] -/
theorem n73a_corA (N : ℂ → Fin 2 → ℂ) (hN : DifferentiableOn ℂ N slitPlane)
    (hNu : ∀ τ : ℂ, 0 < τ.im →
      N τ = n73a_Phi τ - (-I * τ) ^ (-(1 / 2 : ℂ)) • (n26_p4_S *ᵥ n73a_Phi (-1 / τ))) :
    (∀ τ : ℂ, τ.im < 0 →
      (1 / 2 : ℂ) • n60a_Theta τ =
        eichlerC τ • (n26_p4_S *ᵥ ((1 / 2 : ℂ) • n60a_Theta (-1 / τ))) + N τ ∧
      (1 / 2 : ℂ) • n60a_Theta τ = eichlerQ n60a_g n60a_kappa (-τ) τ) ∧
    ∀ G : ℂ → Fin 2 → ℂ, (∀ τ : ℂ, τ.im < 0 → G τ = eichlerC τ • (n26_p4_S *ᵥ G (-1 / τ)) + N τ) →
      ∀ τ : ℂ, τ.im < 0 → G τ = (1 / 2 : ℂ) • n60a_Theta τ := by
  have hNP := n73a_thm33.2 N hN hNu
  have hNl : ∀ τ : ℂ, τ.im < 0 → N τ = eichlerN n60a_g n60a_kappa τ (-τ) := fun τ hτ ↦ by
    rw [hNP (mem_slitPlane_of_im_ne hτ.ne), eichlerP_of_im_neg _ hτ]
  have hS : n26_p4_S * n26_p4_S = 1 := n73a_S_mul_S
  refine ⟨fun τ hτ ↦ ⟨?_, n60a_P3_i hτ⟩, fun G hG τ hτ ↦ ?_⟩
  · have h := n60a_P3_ii hτ
    rw [sub_eq_iff_eq_add'] at h
    rw [hNl τ hτ, h, Matrix.mulVec_smul]
    module
  · rw [eichler_below_unique n60a_hyp hS n60a_kappa (H := G) (fun u hu ↦ by
      rw [hG u hu, hNl u hu]) hτ, n60a_P3_i hτ]

/-- `c(τ)·c(−1/τ) = 1` above the axis. -/
theorem n73a_c_mul_up {τ : ℂ} (hτ : 0 < τ.im) : eichlerC τ * eichlerC (-1 / τ) = 1 :=
  (MockTheta.propositionX_i τ).1 hτ

/-- **Observation F1** of v38: below the axis the unique solution of the continued law,
`G = ½·(N + c·𝒮·N′)` (Proposition X (iii)), is `½·(Θ₁, −Θ₇)`; equivalently
`N(τ) + c(τ)·𝒮·N(−1/τ) = (Θ₁, −Θ₇)(τ)` (and `= 0` above the axis), and
`N(τ) = ½·[Θ̂(τ) − c(τ)·𝒮·Θ̂(−1/τ)]` for `Im τ < 0`.

Scope: `N` as in Corollary A (`n73a_corA`): a holomorphic function on the cut plane equal to
`Φ̃(τ) − (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ)` above the axis; `Θ̂ = N60.n60a_Theta`, `c = eichlerC`. The
third equivalent form (in terms of `A(−1/r)`, `B(−1/r)`) is not restated.

[formalises: v38 Observation F1 (G and the first two equivalent forms)] -/
theorem n73a_obsF1 (N : ℂ → Fin 2 → ℂ) (hN : DifferentiableOn ℂ N slitPlane)
    (hNu : ∀ τ : ℂ, 0 < τ.im →
      N τ = n73a_Phi τ - (-I * τ) ^ (-(1 / 2 : ℂ)) • (n26_p4_S *ᵥ n73a_Phi (-1 / τ))) :
    (∀ τ : ℂ, τ.im < 0 →
      (1 / 2 : ℂ) • (N τ + eichlerC τ • (n26_p4_S *ᵥ N (-1 / τ))) =
        (1 / 2 : ℂ) • n60a_Theta τ ∧
      N τ + eichlerC τ • (n26_p4_S *ᵥ N (-1 / τ)) = n60a_Theta τ ∧
      N τ = (1 / 2 : ℂ) • (n60a_Theta τ - eichlerC τ • (n26_p4_S *ᵥ n60a_Theta (-1 / τ)))) ∧
    ∀ τ : ℂ, 0 < τ.im → N τ + eichlerC τ • (n26_p4_S *ᵥ N (-1 / τ)) = 0 := by
  have hNP := n73a_thm33.2 N hN hNu
  have hNl : ∀ τ : ℂ, τ.im < 0 → N τ = eichlerN n60a_g n60a_kappa τ (-τ) := fun τ hτ ↦ by
    rw [hNP (mem_slitPlane_of_im_ne hτ.ne), eichlerP_of_im_neg _ hτ]
  have hS : ∀ v, n26_p4_S *ᵥ (n26_p4_S *ᵥ v) = v := n65b_S_mulVec_S
  have hinv : ∀ τ : ℂ, τ ≠ 0 → -1 / (-1 / τ) = τ := fun τ hτ ↦ by field_simp
  have form2 : ∀ τ : ℂ, τ.im < 0 →
      N τ = (1 / 2 : ℂ) • (n60a_Theta τ - eichlerC τ • (n26_p4_S *ᵥ n60a_Theta (-1 / τ))) :=
    fun τ hτ ↦ by
      rw [n60a_P3_ii hτ, hNl τ hτ, smul_smul]; norm_num
  have form1 : ∀ τ : ℂ, τ.im < 0 → N τ + eichlerC τ • (n26_p4_S *ᵥ N (-1 / τ)) =
      n60a_Theta τ := fun τ hτ ↦ by
    have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
    have hτ' := im_neg_one_div_neg hτ
    have hc := eichlerC_mul_neg_inv hτ
    rw [form2 τ hτ, form2 _ hτ', hinv τ hτ0, Matrix.mulVec_smul, Matrix.mulVec_sub,
      Matrix.mulVec_smul, hS]
    have : eichlerC τ • eichlerC (-1 / τ) • n60a_Theta τ = -n60a_Theta τ := by
      rw [smul_smul, hc, neg_one_smul]
    rw [smul_comm (eichlerC τ) (1 / 2 : ℂ), smul_sub (eichlerC τ), this]
    module
  refine ⟨fun τ hτ ↦ ⟨by rw [form1 τ hτ], form1 τ hτ, form2 τ hτ⟩, fun τ hτ ↦ ?_⟩
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  have hτ' := im_neg_one_div_pos hτ
  rw [hNu τ hτ, hNu _ hτ', hinv τ hτ0, n73a_negI_eichlerC hτ, n73a_negI_eichlerC hτ',
    Matrix.mulVec_sub, Matrix.mulVec_smul, hS, smul_sub, smul_smul, n73a_c_mul_up hτ, one_smul]
  abel

/-- `Φ̃(τ + 2) = diag(e^{−πi/60}, e^{−49πi/60})·Φ̃(τ)`. -/
theorem n73a_Phi_add_two (τ : ℂ) : n73a_Phi (τ + 2) = n73a_Dg *ᵥ n73a_Phi τ := by
  have hq : ∀ x : ℂ, qOf (x + 1) = qOf x := fun x ↦ by
    unfold qOf
    rw [show 2 * π * I * (x + 1) = 2 * π * I * x + 2 * π * I by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  have e1 : qOf ((τ + 2) / 2) = qOf (τ / 2) := by
    rw [show (τ + 2) / 2 = τ / 2 + 1 by ring, hq]
  ext i
  fin_cases i
  · simp only [n73a_Phi, n73a_Dg, Matrix.mulVec_diagonal, Fin.zero_eta, Matrix.cons_val_zero, e1]
    unfold qOf
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  · simp only [n73a_Phi, n73a_Dg, Matrix.mulVec_diagonal, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, e1]
    unfold qOf
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring

/-- `R(τ + 2) = diag(e^{−πi/60}, e^{−49πi/60})·R(τ)` for `R(τ) = κ·∫_{−τ̄}^{i∞}`. -/
theorem n73a_R_add_two {τ : ℂ} (hτ : 0 < τ.im) :
    eichlerQ n60a_g n60a_kappa (-conj (τ + 2)) (τ + 2) =
      n73a_Dg *ᵥ eichlerQ n60a_g n60a_kappa (-conj τ) τ := by
  have hint := integrableOn_vert n60a_hyp (a := -conj τ) (u := τ) (by simpa using hτ)
    (by simp; linarith)
  unfold eichlerQ
  rw [Matrix.mulVec_smul, ← integral_mulVec hint]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Matrix.mulVec_smul]
  have e := n73a_g_sub_one (-conj τ + I * t - 1)
  rw [sub_add_cancel, show -conj τ + I * (t : ℂ) - 1 - 1 = -conj (τ + 2) + I * t by
    simp only [map_add, map_ofNat]; ring] at e
  rw [e, show -conj (τ + 2) + I * (t : ℂ) + (τ + 2) = -conj τ + I * t + τ by
    simp only [map_add, map_ofNat]; ring]

/-- `ĝ(−τ̄) = conj ĝ(τ)` (the characters are real). -/
theorem n73a_g_conj (τ : ℂ) (i : Fin 2) : n60a_g (-conj τ) i = conj (n60a_g τ i) := by
  unfold n60a_g
  rw [conj_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [map_mul, map_mul, ← Complex.exp_conj]
  have hc : conj (n60a_chiHat n i) = n60a_chiHat n i := by
    fin_cases i <;> simp [n60a_chiHat, n60a_c1, n60a_c7]
  rw [hc]
  congr 2
  · simp
  · simp [map_div₀, map_ofNat]

/-- **Corollary B** of v51 (the completion): for `Im τ > 0` let
`R(τ) = κ·∫_{−τ̄}^{i∞} ĝ(z)(z + τ)^{−1/2} dz` and `Ĥ = Φ̃ − R`. Then
`Ĥ(τ) = (−iτ)^{−1/2}·𝒮·Ĥ(−1/τ)`, `Ĥ(τ + 2) = diag(e^{−πi/60}, e^{−49πi/60})·Ĥ(τ)`, and
`Ĥ(τ) = H(−τ̄, τ)` with `H(a, τ) = Φ̃(τ) − κ·∫_a^{a+i∞} ĝ(z)(z + τ)^{−1/2} dz`, where
`∂H/∂a` at `a = −τ̄` is `κ·(2i·Im τ)^{−1/2}·conj ĝ(τ)`.

Scope: `R(τ) = eichlerQ n60a_g n60a_kappa (−τ̄) τ` (vertical path), principal roots. The
`τ̄`-derivative is stated through the lower limit: `Ĥ` depends on `τ̄` only via `a = −τ̄`, and
`∂_a H(−τ̄, τ)` is given, so `∂Ĥ/∂τ̄ = −κ·(2i·Im τ)^{−1/2}·conj ĝ(τ)` by the chain rule; a
Wirtinger derivative of `Ĥ` itself is not formalised. Theorem 33 enters as `n73a_N2_eq_P`.

[formalises: v51 Corollary B (laws and lower-limit derivative)] -/
theorem n73a_corB :
    (∀ τ : ℂ, 0 < τ.im →
      n73a_Phi τ - eichlerQ n60a_g n60a_kappa (-conj τ) τ =
        (-I * τ) ^ (-(1 / 2 : ℂ)) • (n26_p4_S *ᵥ (n73a_Phi (-1 / τ) -
          eichlerQ n60a_g n60a_kappa (-conj (-1 / τ)) (-1 / τ)))) ∧
    (∀ τ : ℂ, 0 < τ.im →
      n73a_Phi (τ + 2) - eichlerQ n60a_g n60a_kappa (-conj (τ + 2)) (τ + 2) =
        n73a_Dg *ᵥ (n73a_Phi τ - eichlerQ n60a_g n60a_kappa (-conj τ) τ)) ∧
    ∀ τ : ℂ, 0 < τ.im →
      HasDerivAt (fun a ↦ n73a_Phi τ - eichlerQ n60a_g n60a_kappa a τ)
        (n60a_kappa • ((2 * I * τ.im) ^ (-(1 / 2 : ℂ)) • fun i ↦ conj (n60a_g τ i))) (-conj τ) := by
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hR := eichler_above n60a_hyp n60a_kappa hτ
    have hP := n73a_thm28_ii hτ
    rw [n73a_N2_eq_P hτ] at hP
    rw [n73a_negI_eichlerC hτ] at hP ⊢
    rw [Matrix.mulVec_sub, smul_sub, hP, hR]
    abel
  · rw [n73a_Phi_add_two, n73a_R_add_two hτ, Matrix.mulVec_sub]
  · have h := (hasDerivAt_eichlerQ_conj n60a_hyp n60a_kappa hτ).const_sub (n73a_Phi τ)
    convert h using 1
    rw [neg_neg]
    congr 2
    funext i
    exact (n73a_g_conj τ i).symm

end MockTheta.N73

end
