module

public import MockTheta.N76PGam
public import MockTheta.N76MP305
import Mathlib.Tactic

/-!
# v232 Lemma P304 (b), Lemma P304 whole, and Lemma P305 whole

The proof of Lemma P242 (b) of v210 with the path of Lemma P303: the line `Im u = y₃`,
`y₃ = y(14/5)`, of Lemma P184 is replaced on `|Re u| ≤ x₃ = 14/5` by
`Γ₁⁻ + Γ₀ + Γ₁⁺`, `Γ₀ = u([−𝗌₀, 𝗌₀]) = u_±([0, γ₀])`, `Γ₁^± = u_±([γ₀, r₃])`,
`r₃ = A₀ − Φ_c(x₃)` (a primitive of the integrand on a disc in `Im u > 0` that contains the
segment and the path). On `Γ₁^±`, `Φ` is real and `≤ A₀ − γ₀ = 0`, so the integrand is bounded;
on the tails `Γ_R`, `Γ_L` (the rest of the line) Lemma P241 (a) of v210 and Lemma P303 (e) give
`e^{0.032/t}` and a Gaussian; the piece `Γ₀` is `n76_qd_piece_eq`, and `𝔟 = n76_fB` there by
part (a) (`n76_qd_bB_eq`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval ComplexConjugate

noncomputable section

namespace MockTheta.N76

open MockTheta.V210

/-! ### The exit point -/

/-- `y₃ = y(14/5)`. -/
def n76_qd_y3 : ℝ := N52.n52_ift_y (14 / 5)

/-- `r₃ = A₀ − Φ_c(14/5)`. -/
def n76_qd_r3 : ℝ := N52.n52_ift_r (14 / 5)

lemma n76_qd_145 : (0 : ℝ) < 14 / 5 ∧ (14 / 5 : ℝ) < π :=
  ⟨by norm_num, by linarith [Real.pi_gt_three]⟩

lemma n76_qd_y3_spec : 0 < n76_qd_y3 ∧ (Phi (((14 / 5 : ℝ) : ℂ) + n76_qd_y3 * I)).im = 0 :=
  N52.n52_ift_y_spec n76_qd_145.1 n76_qd_145.2

lemma n76_qd_y3_pos : 0 < n76_qd_y3 := n76_qd_y3_spec.1

/-- Lemma P303 (e) at `y₃`. -/
lemma n76_qd_P303e :
    n76_qd_y3 < 0.0424 ∧
    (∀ x : ℝ, 14 / 5 ≤ x → (Phi (x + n76_qd_y3 * I)).re < 0 ∧
      Hf (x + n76_qd_y3 * I) ≤ N48.n48_e_h n76_qd_y3 x ∧
      N48.n48_e_h n76_qd_y3 x ≤ N48.n48_e_h n76_qd_y3 (14 / 5)) ∧
    N48.n48_e_h n76_qd_y3 (14 / 5) < 0.032 ∧
    (∀ Λ x : ℝ, 4 * Λ + 4 ≤ x → ∀ t σ : ℝ, 0 < t → |σ| ≤ Λ →
      t * (Phi (x + n76_qd_y3 * I) / (t * (1 + σ * I))).re ≤ -x ^ 2 / (4 * (1 + Λ ^ 2))) :=
  N48.n48_eP303_e _ n76_qd_y3_pos (by exact_mod_cast n76_qd_y3_spec.2)

lemma n76_qd_r3_mem : n76_qd_r3 ∈ Ioo 0 (71 * π ^ 2 / 120) :=
  N52.n52_ift_r_mem n76_qd_145.1 n76_qd_145.2

lemma n76_qd_A0_lt_r3 : A0 < n76_qd_r3 := by
  have h := (n76_qd_P303e.2.1 (14 / 5) le_rfl).1
  simp only [n76_qd_r3, N52.n52_ift_r, N52.n52_ift_Phic]
  rw [← n76_qd_y3] at *
  linarith

lemma n76_qd_up_r3 : N52.n52_ift_up n76_qd_r3 = ((14 / 5 : ℝ) : ℂ) + n76_qd_y3 * I := by
  rw [N52.n52_ift_up, n76_qd_r3, N52.n52_ift_xr_r ⟨n76_qd_145.1, n76_qd_145.2⟩]; rfl

lemma n76_qd_um_r3 : N52.n52_ift_um n76_qd_r3 = ((-(14 / 5) : ℝ) : ℂ) + n76_qd_y3 * I := by
  rw [N52.n52_ift_um, n76_qd_up_r3]
  apply Complex.ext <;> simp only [neg_re, neg_im, conj_re, conj_im, add_re, add_im, ofReal_re,
    ofReal_im, mul_re, mul_im, I_re, I_im] <;> ring

lemma n76_qd_Icc_sub : Icc A0 n76_qd_r3 ⊆ Ioo 0 (71 * π ^ 2 / 120) := fun _ hr ↦
  ⟨n76_qd_A0_pos.trans_le hr.1, hr.2.trans_lt n76_qd_r3_mem.2⟩

lemma n76_qd_up_an {r : ℝ} (hr : r ∈ Icc A0 n76_qd_r3) : AnalyticAt ℝ N52.n52_ift_up r :=
  N52.n52_ift_up_analyticAt (n76_qd_Icc_sub hr)

lemma n76_qd_um_an {r : ℝ} (hr : r ∈ Icc A0 n76_qd_r3) : AnalyticAt ℝ N52.n52_ift_um r :=
  N52.n52_ift_um_analyticAt (n76_qd_Icc_sub hr)

/-! ### A disc in the upper half-plane around a compact set -/

lemma n76_qd_exists_disc {K : Set ℂ} (hK : IsCompact K) (hKU : ∀ z ∈ K, 0 < z.im) :
    ∃ c : ℂ, ∃ ρ : ℝ, K ⊆ ball c ρ ∧ ball c ρ ⊆ UH := by
  rcases K.eq_empty_or_nonempty with hE | hne
  · refine ⟨I, 1 / 2, by simp [hE], fun z hz ↦ ?_⟩
    change 0 < z.im
    have h := (abs_im_le_norm (z - I)).trans_lt (by rwa [← dist_eq_norm])
    simp only [sub_im, I_im] at h
    linarith [(abs_lt.1 h).1]
  obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hne continuous_im.continuousOn
  set m := z0.im
  have hm : 0 < m := hKU z0 hz0
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hmR : m ≤ R := (le_abs_self _).trans ((abs_im_le_norm z0).trans (hR z0 hz0))
  set c : ℝ := R ^ 2 / m + 1
  have hc : m ≤ R ^ 2 / m := by rw [le_div_iff₀ hm]; nlinarith
  refine ⟨(c : ℂ) * I, c - m / 2, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hy : m ≤ z.im := hmin hz
    have hzR := hR z hz
    have hρ : 0 ≤ c - m / 2 := by simp only [c]; linarith
    rw [mem_ball, dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hρ ?_
    have e1 : ‖z - (c : ℂ) * I‖ ^ 2 = z.re ^ 2 + (z.im - c) ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]; simp; ring
    have e2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]; ring
    have hz2 : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzR 2
    have hcm : c * m = R ^ 2 + m := by simp only [c]; field_simp
    have hc0 : 0 < c := by simp only [c]; positivity
    rw [e1]
    nlinarith
  · change 0 < z.im
    rw [mem_ball, dist_eq_norm] at hz
    have h := (abs_im_le_norm (z - (c : ℂ) * I)).trans_lt hz
    simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero] at h
    linarith [(abs_lt.1 h).1]

/-! ### Bounds for the integrand -/

lemma n76_qd_norm_Aamp {m : ℝ} (hm : 0 < m) {w : ℂ} (hw : m ≤ w.im) :
    ‖Aamp w‖ ≤ (√(1 - Real.exp (-m)))⁻¹ := by
  refine (norm_Aamp_le (by linarith)).trans ?_
  have h1 : Real.exp (-w.im) ≤ Real.exp (-m) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-m) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  exact inv_anti₀ (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt (by linarith))

lemma n76_qd_norm_bracket {m : ℝ} (hm : 0 < m) {w : ℂ} (hw : m ≤ w.im) {Λ t σ : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hσ : |σ| ≤ Λ) :
    ‖1 + LapE ((t : ℂ) * (1 + σ * I)) w‖ ≤ Real.exp ((1 + Λ ^ 2) * n76_qd_cm m) := by
  have hτ : 0 < ((t : ℂ) * (1 + σ * I)).re := by simpa using ht
  obtain ⟨-, -, h3⟩ := lemmaP239_b (show 0 < w.im by linarith) hτ
  refine h3.trans (Real.exp_le_exp.2 ?_)
  rw [re_inv_tau ht, div_div_eq_mul_div, div_one]
  have hc := n76_qd_cz_le hm hw
  have hc0 : 0 ≤ cz (cexp (I * w)) := cz_nonneg (norm_exp_Iu_lt (by linarith))
  have hσ2 : σ ^ 2 ≤ Λ ^ 2 := by
    rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg _) hσ 2
  have h1 : t * (1 + σ ^ 2) ≤ 1 + Λ ^ 2 := by nlinarith
  have hcm := n76_qd_cm_nonneg hm
  calc cz (cexp (I * w)) * (t * (1 + σ ^ 2)) ≤ n76_qd_cm m * (1 + Λ ^ 2) := by
        gcongr
    _ = _ := by ring

/-- The integrand where `Φ` is real and `≤ 0`. -/
lemma n76_qd_norm_Fint_real {m : ℝ} (hm : 0 < m) {w : ℂ} (hw : m ≤ w.im) {a : ℝ}
    (hΦ : Phi w = a) (ha : a ≤ 0) {Λ t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hσ : |σ| ≤ Λ) :
    ‖Fint ((t : ℂ) * (1 + σ * I)) w‖ ≤
      (√(1 - Real.exp (-m)))⁻¹ * Real.exp ((1 + Λ ^ 2) * n76_qd_cm m) := by
  have hτ : 0 < ((t : ℂ) * (1 + σ * I)).re := by simpa using ht
  rw [Fint_eq hτ (by linarith), norm_mul, norm_mul, Complex.norm_exp, hΦ]
  have hre : ((a : ℂ) / ((t : ℂ) * (1 + σ * I))).re ≤ 0 := by
    rw [show (a : ℂ) / ((t : ℂ) * (1 + σ * I)) = (a : ℂ) * (1 / ((t : ℂ) * (1 + σ * I))) by
      ring, re_ofReal_mul]
    exact mul_nonpos_of_nonpos_of_nonneg ha (inv_re_pos hτ).le
  have h1 := n76_qd_norm_Aamp hm hw
  have h2 := n76_qd_norm_bracket hm hw ht ht1 hσ
  have h3 : Real.exp ((a : ℂ) / ((t : ℂ) * (1 + σ * I))).re ≤ 1 := Real.exp_le_one_iff.2 hre
  calc ‖Aamp w‖ * Real.exp ((a : ℂ) / ((t : ℂ) * (1 + σ * I))).re *
        ‖1 + LapE ((t : ℂ) * (1 + σ * I)) w‖
      ≤ (√(1 - Real.exp (-m)))⁻¹ * 1 * Real.exp ((1 + Λ ^ 2) * n76_qd_cm m) := by
        gcongr
    _ = _ := by ring

/-- `Re(Φ/τ)` on the tail `x ≥ 14/5` of the line `Im u = y₃`. -/
lemma n76_qd_re_phi_tail {Λ t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hσ : |σ| ≤ Λ) {x : ℝ}
    (hx : 14 / 5 ≤ x) :
    (Phi (x + n76_qd_y3 * I) / ((t : ℂ) * (1 + σ * I))).re ≤
      0.032 / t + (4 * Λ + 4) ^ 2 / (4 * (1 + Λ ^ 2)) - x ^ 2 / (4 * (1 + Λ ^ 2)) := by
  obtain ⟨-, hE2, hE3, hE4⟩ := n76_qd_P303e
  have hΛ : 0 ≤ Λ := (abs_nonneg σ).trans hσ
  have hD : 0 < 4 * (1 + Λ ^ 2) := by positivity
  have h1 := lemmaP241_a (x + n76_qd_y3 * I) (σ := σ) ht
  obtain ⟨-, hH, hh⟩ := hE2 x hx
  have hRe : (Phi (x + n76_qd_y3 * I) / ((t : ℂ) * (1 + σ * I))).re ≤ 0.032 / t := by
    rw [le_div_iff₀ ht]; linarith [h1.1, h1.2]
  rcases le_or_gt (4 * Λ + 4) x with hX | hX
  · have h2 := hE4 Λ x hX t σ ht hσ
    have h3 : (Phi (x + n76_qd_y3 * I) / ((t : ℂ) * (1 + σ * I))).re ≤
        -x ^ 2 / (4 * (1 + Λ ^ 2)) := by
      have hx2 : 0 ≤ x ^ 2 / (4 * (1 + Λ ^ 2)) := by positivity
      by_contra hcon
      rw [not_le] at hcon
      have : -x ^ 2 / (4 * (1 + Λ ^ 2)) < t *
          (Phi (x + n76_qd_y3 * I) / ((t : ℂ) * (1 + σ * I))).re := by
        have e : -x ^ 2 / (4 * (1 + Λ ^ 2)) = -(x ^ 2 / (4 * (1 + Λ ^ 2))) := by ring
        rw [e] at hcon ⊢
        nlinarith
      linarith
    have h4 : 0 ≤ 0.032 / t := by positivity
    have h5 : 0 ≤ (4 * Λ + 4) ^ 2 / (4 * (1 + Λ ^ 2)) := by positivity
    have e : -x ^ 2 / (4 * (1 + Λ ^ 2)) = -(x ^ 2 / (4 * (1 + Λ ^ 2))) := by ring
    linarith
  · have hx0 : 0 < x := by linarith
    have hxx : x ^ 2 ≤ (4 * Λ + 4) ^ 2 := pow_le_pow_left₀ hx0.le hX.le 2
    have : x ^ 2 / (4 * (1 + Λ ^ 2)) ≤ (4 * Λ + 4) ^ 2 / (4 * (1 + Λ ^ 2)) :=
      div_le_div_of_nonneg_right hxx hD.le
    linarith

/-- The constant of the tail bound. -/
def n76_qd_KT (Λ : ℝ) : ℝ := (√(1 - Real.exp (-n76_qd_y3)))⁻¹ *
  Real.exp ((1 + Λ ^ 2) * n76_qd_cm n76_qd_y3) *
  Real.exp ((4 * Λ + 4) ^ 2 / (4 * (1 + Λ ^ 2)))

lemma n76_qd_norm_Fint_tail {Λ t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hσ : |σ| ≤ Λ) {v : ℝ}
    (hv : 14 / 5 ≤ v ∨ v ≤ -(14 / 5)) :
    ‖Fint ((t : ℂ) * (1 + σ * I)) (v + n76_qd_y3 * I)‖ ≤
      n76_qd_KT Λ * Real.exp (0.032 / t) * Real.exp (-v ^ 2 / (4 * (1 + Λ ^ 2))) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hτ : 0 < τ.re := by simpa [τ] using ht
  set w : ℂ := v + n76_qd_y3 * I
  have hwy : w.im = n76_qd_y3 := by simp [w]
  have hw : 0 < w.im := by rw [hwy]; exact n76_qd_y3_pos
  have hre : (Phi w / τ).re ≤
      0.032 / t + (4 * Λ + 4) ^ 2 / (4 * (1 + Λ ^ 2)) - v ^ 2 / (4 * (1 + Λ ^ 2)) := by
    rcases hv with hv | hv
    · exact n76_qd_re_phi_tail ht ht1 hσ hv
    · have hwx : w = -conj (((-v : ℝ) : ℂ) + n76_qd_y3 * I) := by
        apply Complex.ext <;> simp [w]
      set σ' : ℝ := -σ with hσ'
      have hct : (t : ℂ) * (1 + (σ' : ℂ) * I) = conj τ := by
        simp [τ, σ', map_mul, map_add]
      have hconj : (Phi w / τ).re =
          (Phi (((-v : ℝ) : ℂ) + n76_qd_y3 * I) / ((t : ℂ) * (1 + (σ' : ℂ) * I))).re := by
        rw [hwx, Phi_neg_conj, hct]
        rw [show conj (Phi (((-v : ℝ) : ℂ) + n76_qd_y3 * I)) / τ =
          conj (Phi (((-v : ℝ) : ℂ) + n76_qd_y3 * I) / conj τ) by
          rw [map_div₀, Complex.conj_conj], conj_re]
      rw [hconj]
      have h := n76_qd_re_phi_tail (x := -v) (σ := σ') ht ht1
        (show |σ'| ≤ Λ by rw [hσ', abs_neg]; exact hσ) (by linarith)
      rwa [neg_sq] at h
  rw [Fint_eq hτ hw, norm_mul, norm_mul, Complex.norm_exp]
  have h1 := n76_qd_norm_Aamp n76_qd_y3_pos (le_of_eq hwy.symm)
  have h2 := n76_qd_norm_bracket n76_qd_y3_pos (le_of_eq hwy.symm) ht ht1 hσ
  calc ‖Aamp w‖ * Real.exp (Phi w / τ).re * ‖1 + LapE τ w‖
      ≤ (√(1 - Real.exp (-n76_qd_y3)))⁻¹ *
          Real.exp (0.032 / t + (4 * Λ + 4) ^ 2 / (4 * (1 + Λ ^ 2)) -
            v ^ 2 / (4 * (1 + Λ ^ 2))) *
          Real.exp ((1 + Λ ^ 2) * n76_qd_cm n76_qd_y3) := by
        gcongr
    _ = _ := by
        rw [n76_qd_KT, show (0.032 : ℝ) / t + (4 * Λ + 4) ^ 2 / (4 * (1 + Λ ^ 2)) -
          v ^ 2 / (4 * (1 + Λ ^ 2)) = (4 * Λ + 4) ^ 2 / (4 * (1 + Λ ^ 2)) + 0.032 / t +
          -v ^ 2 / (4 * (1 + Λ ^ 2)) by ring, Real.exp_add, Real.exp_add]
        ring

/-! ### Integrals along the paths -/

lemma n76_qd_ftc_path {P f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hf : ContinuousOn f D)
    (hP : ∀ z ∈ D, HasDerivAt P (f z) z) {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ r ∈ Icc a b, AnalyticAt ℝ γ r) (hγD : ∀ r ∈ Icc a b, γ r ∈ D) :
    ∫ r in a..b, f (γ r) * deriv γ r = P (γ b) - P (γ a) := by
  have hd : ∀ r ∈ [[a, b]], HasDerivAt (fun r ↦ P (γ r)) (f (γ r) * deriv γ r) r := by
    intro r hr
    rw [uIcc_of_le hab] at hr
    exact (hP _ (hγD r hr)).comp r (hγ r hr).differentiableAt.hasDerivAt
  have hc : ContinuousOn (fun r ↦ f (γ r) * deriv γ r) [[a, b]] := by
    intro r hr
    rw [uIcc_of_le hab] at hr
    have h1 : ContinuousAt (fun r ↦ f (γ r)) r :=
      ContinuousAt.comp (g := f) (f := γ) (hf.continuousAt (hD.mem_nhds (hγD r hr)))
        (hγ r hr).continuousAt
    exact (h1.mul (hγ r hr).deriv.continuousAt).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable

/-- A path where `Φ` is real and `≤ 0` contributes `O(1)`. -/
lemma n76_qd_path_bound {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ r ∈ Icc a b, AnalyticAt ℝ γ r) (him : ∀ r ∈ Icc a b, 0 < (γ r).im)
    (hΦ : ∀ r ∈ Icc a b, ∃ x : ℝ, x ≤ 0 ∧ Phi (γ r) = x) (Λ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t σ : ℝ, 0 < t → t ≤ 1 → |σ| ≤ Λ →
      ‖∫ r in a..b, Fint ((t : ℂ) * (1 + σ * I)) (γ r) * deriv γ r‖ ≤ C := by
  have hc : ContinuousOn (fun r ↦ (γ r).im) (Icc a b) := fun r hr ↦
    (continuous_im.continuousAt.comp (hγ r hr).continuousAt).continuousWithinAt
  obtain ⟨r0, hr0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hc
  set m := (γ r0).im
  have hm : 0 < m := him r0 hr0
  have hd : ContinuousOn (fun r ↦ deriv γ r) (Icc a b) := fun r hr ↦
    (hγ r hr).deriv.continuousAt.continuousWithinAt
  obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  set Mf := (√(1 - Real.exp (-m)))⁻¹ * Real.exp ((1 + Λ ^ 2) * n76_qd_cm m)
  have hMf : 0 ≤ Mf := by positivity
  refine ⟨Mf * max Md 0 * (b - a), by
    have := le_max_right Md 0; have : 0 ≤ b - a := by linarith
    positivity, fun t σ ht ht1 hσ ↦ ?_⟩
  have hb : ∀ r ∈ Ι a b, ‖Fint ((t : ℂ) * (1 + σ * I)) (γ r) * deriv γ r‖ ≤ Mf * max Md 0 := by
    intro r hr
    rw [uIoc_of_le hab] at hr
    have hr' := Ioc_subset_Icc_self hr
    obtain ⟨x, hx, hΦx⟩ := hΦ r hr'
    rw [norm_mul]
    exact mul_le_mul (n76_qd_norm_Fint_real hm (hmin hr') hΦx hx ht ht1 hσ)
      ((hMd r hr').trans (le_max_left _ _)) (norm_nonneg _) hMf
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
  rw [abs_of_nonneg (by linarith)]

/-! ### The contour -/

lemma n76_qd_up_im {r : ℝ} (hr : r ∈ Icc A0 n76_qd_r3) : 0 < (N52.n52_ift_up r).im :=
  n76_qd_up_im_pos (n76_qd_Icc_sub hr)

lemma n76_qd_um_im_pos {r : ℝ} (hr : r ∈ Icc A0 n76_qd_r3) : 0 < (N52.n52_ift_um r).im := by
  rw [n76_qd_um_im]; exact n76_qd_up_im hr

lemma n76_qd_contour {U : ℂ → ℂ} {δ : ℝ} (hU : n76_qd_HypU U δ) {τ : ℂ} (hτ : 0 < τ.re) :
    ∫ v in (-(14 / 5 : ℝ))..(14 / 5), Fint τ (v + n76_qd_y3 * I) =
      (∫ r in A0..n76_qd_r3, Fint τ (N52.n52_ift_up r) * deriv N52.n52_ift_up r) +
      (∫ s in (-n76_qd_S)..n76_qd_S, Fint τ (U s) * deriv U s) -
      ∫ r in A0..n76_qd_r3, Fint τ (N52.n52_ift_um r) * deriv N52.n52_ift_um r := by
  set y3 := n76_qd_y3
  have hA := n76_qd_A0_lt_r3.le
  have hS0 := n76_qd_S_pos
  set K : Set ℂ := ((fun v : ℝ ↦ (v : ℂ) + y3 * I) '' Icc (-(14 / 5)) (14 / 5) ∪
    N52.n52_ift_up '' Icc A0 n76_qd_r3) ∪ (N52.n52_ift_um '' Icc A0 n76_qd_r3 ∪
    (fun s : ℝ ↦ U s) '' Icc (-n76_qd_S) n76_qd_S)
  have hUc : ContinuousOn (fun s : ℝ ↦ U s) (Icc (-n76_qd_S) n76_qd_S) := fun s hs ↦
    ((hU.diffAt (n76_qd_mem_N hU.pos (abs_le.2 hs))).continuousAt.comp
      continuous_ofReal.continuousAt).continuousWithinAt
  have hK : IsCompact K := by
    refine ((isCompact_Icc.image (by fun_prop)).union ?_).union ((?_ : IsCompact _).union
      (isCompact_Icc.image_of_continuousOn hUc))
    · exact isCompact_Icc.image_of_continuousOn fun r hr ↦
        (n76_qd_up_an hr).continuousAt.continuousWithinAt
    · exact isCompact_Icc.image_of_continuousOn fun r hr ↦
        (n76_qd_um_an hr).continuousAt.continuousWithinAt
  have hKU : ∀ z ∈ K, 0 < z.im := by
    rintro z ((⟨v, -, rfl⟩ | ⟨r, hr, rfl⟩) | (⟨r, hr, rfl⟩ | ⟨s, hs, rfl⟩))
    · simpa using n76_qd_y3_pos
    · exact n76_qd_up_im hr
    · exact n76_qd_um_im_pos hr
    · exact n76_qd_im_pos hU (abs_le.2 hs)
  obtain ⟨c, ρ, hKb, hbU⟩ := n76_qd_exists_disc hK hKU
  obtain ⟨P, hP⟩ := ((differentiableOn_Fint hτ).mono hbU).isExactOn_ball
  have hfc : ContinuousOn (Fint τ) (ball c ρ) := (continuousOn_Fint hτ).mono hbU
  have hseg : ∀ v ∈ [[-(14 / 5 : ℝ), 14 / 5]], (v : ℂ) + y3 * I ∈ ball c ρ := fun v hv ↦ by
    rw [uIcc_of_le (by norm_num)] at hv
    exact hKb (Or.inl (Or.inl ⟨v, hv, rfl⟩))
  have h1 : ∫ v in (-(14 / 5 : ℝ))..(14 / 5), Fint τ (v + y3 * I) =
      P (((14 / 5 : ℝ) : ℂ) + y3 * I) - P (((-(14 / 5) : ℝ) : ℂ) + y3 * I) := by
    have hd : ∀ v ∈ [[-(14 / 5 : ℝ), 14 / 5]],
        HasDerivAt (fun v : ℝ ↦ P (v + y3 * I)) (Fint τ (v + y3 * I)) v := fun v hv ↦
      ((hP _ (hseg v hv)).comp_add_const (v : ℂ) (y3 * I)).comp_ofReal
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_Fint_line hτ n76_qd_y3_pos).intervalIntegrable _ _)]
  have h2 := n76_qd_ftc_path isOpen_ball hfc hP hA (fun r hr ↦ n76_qd_up_an hr)
    (fun r hr ↦ hKb (Or.inl (Or.inr ⟨r, hr, rfl⟩)))
  have h3 := n76_qd_ftc_path isOpen_ball hfc hP hA (fun r hr ↦ n76_qd_um_an hr)
    (fun r hr ↦ hKb (Or.inr (Or.inl ⟨r, hr, rfl⟩)))
  have h4 : ∫ s in (-n76_qd_S)..n76_qd_S, Fint τ (U s) * deriv U s =
      P (U n76_qd_S) - P (U ((-n76_qd_S : ℝ) : ℂ)) := by
    have hd : ∀ s ∈ [[-n76_qd_S, n76_qd_S]],
        HasDerivAt (fun s : ℝ ↦ P (U s)) (Fint τ (U s) * deriv U s) s := fun s hs ↦ by
      rw [uIcc_of_le (by linarith)] at hs
      have hb := n76_qd_mem_N hU.pos (abs_le.2 hs)
      exact ((hP _ (hKb (Or.inr (Or.inr ⟨s, hs, rfl⟩)))).comp (s : ℂ)
        (hU.diffAt hb).hasDerivAt).comp_ofReal
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((n76_qd_continuousOn_path hU hτ).intervalIntegrable_of_Icc (by linarith))]
  rw [h1, h2, h3, h4, hU.U_S, hU.U_negS, n76_qd_up_r3, n76_qd_um_r3]
  ring

/-! ### Lemma P304 (b) -/

/-- **Lemma P304 (b)** (v232): for every `Λ` there are `t₀`, `C` with, for `τ = t(1 + iσ)`,
`0 < t ≤ t₀`, `|σ| ≤ Λ`,
`g(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₀/τ}[∫₀^{γ₀} e^{−σ/τ}σ^{−1/2}𝔟(σ) dσ + ε₁] + ε₂`,
`|ε₁| ≤ C·t·e^{−A₀ϰ}`, `|ε₂| ≤ C·t^{−1/2}·e^{0.032/t}` (`n76_HypP304 Λ`).

Scope: `t₀ = 1/2` for every `Λ` (no lower bound on `Λ` needed), `𝔟 = n76_fB` (Lemma P304 (a)),
the line of Lemma P184 is taken at height `y₃` directly; the piece `Γ₀` uses `E` holomorphic on
`Ω′` (`n76_qd_Econv_diff`) and the holomorphic extension `u` of Lemma P303's path to a
neighbourhood of `[−𝗌₀, 𝗌₀]` (`n76_qd_hU`).
[formalises: v232 Lemma P304 (b)] -/
theorem n76_lemP304_b (Λ : ℝ) : n76_HypP304 Λ := by
  have hU := n76_qd_hU
  set U := n76_qd_U
  obtain ⟨C1, hC1⟩ := n76_qd_norm_eps1_le hU Λ
  have hA := n76_qd_A0_lt_r3.le
  obtain ⟨Cp, hCp0, hCp⟩ := n76_qd_path_bound hA (fun r hr ↦ n76_qd_up_an hr)
    (fun r hr ↦ n76_qd_up_im hr)
    (fun r hr ↦ ⟨A0 - r, by linarith [hr.1], by
      rw [N52.n52_ift_Phi_up (n76_qd_Icc_sub hr)]; push_cast; ring⟩) Λ
  obtain ⟨Cm, hCm0, hCm⟩ := n76_qd_path_bound hA (fun r hr ↦ n76_qd_um_an hr)
    (fun r hr ↦ n76_qd_um_im_pos hr)
    (fun r hr ↦ ⟨A0 - r, by linarith [hr.1], by
      rw [N52.n52_ift_Phi_um (n76_qd_Icc_sub hr)]; push_cast; ring⟩) Λ
  have hD : 0 < 1 / (4 * (1 + Λ ^ 2)) := by positivity
  have hKT : 0 ≤ n76_qd_KT Λ := by
    unfold n76_qd_KT
    have := n76_qd_cm_nonneg n76_qd_y3_pos
    positivity
  set C2 := Real.exp 1 * (2 * (n76_qd_KT Λ * √(π / (1 / (4 * (1 + Λ ^ 2))))) + Cp + Cm)
  have hC2 : 0 ≤ C2 := by positivity
  refine ⟨1 / 2, max C1 C2, by norm_num, fun t σ ht ht1 hσ ↦ ?_⟩
  set τ : ℂ := (t : ℂ) * (1 + σ * I) with hτdef
  have hτ : 0 < τ.re := by simpa [τ] using ht
  have hσ2 : σ ^ 2 ≤ Λ ^ 2 := by
    rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg _) hσ 2
  set Pf := (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8)
  set T := (∫ v : ℝ, Fint τ (v + n76_qd_y3 * I)) -
    ∫ v in (-(14 / 5 : ℝ))..(14 / 5), Fint τ (v + n76_qd_y3 * I)
  set Gp := ∫ r in A0..n76_qd_r3, Fint τ (N52.n52_ift_up r) * deriv N52.n52_ift_up r
  set Gm := ∫ r in A0..n76_qd_r3, Fint τ (N52.n52_ift_um r) * deriv N52.n52_ift_um r
  refine ⟨n76_qd_eps1 U τ, Pf * (T + Gp - Gm), ?_, ?_, ?_⟩
  · rw [re_inv_tau ht]
    refine (hC1 t σ ht ht1 hσ2).trans ?_
    gcongr
    exact le_max_left _ _
  · set B : ℝ → ℝ := fun v ↦ n76_qd_KT Λ * Real.exp (0.032 / t) *
      Real.exp (-(1 / (4 * (1 + Λ ^ 2))) * v ^ 2)
    have hB : Integrable B := (integrable_exp_neg_mul_sq hD).const_mul _
    have hTb : ‖T‖ ≤ 2 * ∫ v, B v := by
      refine tail_bound (G := fun w : ℝ ↦ Fint τ (w + n76_qd_y3 * I)) (a := 14 / 5)
        (integrable_Fint_line hτ n76_qd_y3_pos) hB (fun v ↦ by positivity) (fun v hv ↦ ?_)
      have h := n76_qd_norm_Fint_tail ht (by linarith) hσ hv
      refine h.trans (le_of_eq ?_)
      simp only [B]; congr 2; ring_nf
    have hIB : ∫ v, B v = n76_qd_KT Λ * Real.exp (0.032 / t) *
        √(π / (1 / (4 * (1 + Λ ^ 2)))) := by
      simp only [B]; rw [integral_const_mul, integral_gaussian]
    have hE1 : 1 ≤ Real.exp (0.032 / t) := Real.one_le_exp (by positivity)
    have hGp := hCp t σ ht (by linarith) hσ
    have hGm := hCm t σ ht (by linarith) hσ
    have hsum : ‖T + Gp - Gm‖ ≤ (2 * (n76_qd_KT Λ * √(π / (1 / (4 * (1 + Λ ^ 2))))) + Cp + Cm) *
        Real.exp (0.032 / t) := by
      have h1 := norm_sub_le (T + Gp) Gm
      have h2 := norm_add_le T Gp
      rw [hIB] at hTb
      nlinarith
    rw [norm_mul]
    have hP := norm_pref_le (σ := σ) ht ht1
    calc ‖Pf‖ * ‖T + Gp - Gm‖ ≤ (Real.exp 1 * (√t)⁻¹) *
          ((2 * (n76_qd_KT Λ * √(π / (1 / (4 * (1 + Λ ^ 2))))) + Cp + Cm) *
            Real.exp (0.032 / t)) := by gcongr
      _ = C2 * (√t)⁻¹ * Real.exp (0.032 / t) := by simp only [C2]; ring
      _ ≤ max C1 C2 * (√t)⁻¹ * Real.exp (0.032 / t) := by gcongr; exact le_max_right _ _
  · rw [gc_eq_Fint hτ n76_qd_y3_pos]
    have hc := n76_qd_contour hU hτ
    have hp := n76_qd_piece_eq hU hτ
    have hm : (∫ σ in (0 : ℝ)..A0, cexp (-(σ : ℂ) / τ) * (((√σ)⁻¹ : ℝ) : ℂ) * bB U σ) =
        n76_pmainI τ := by
      rw [n76_pmainI]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le n76_qd_A0_pos.le] at hx
      rw [n76_qd_bB_eq hU hx]
    have e : ∫ v : ℝ, Fint τ (v + n76_qd_y3 * I) =
        (∫ v in (-(14 / 5 : ℝ))..(14 / 5), Fint τ (v + n76_qd_y3 * I)) + T := by
      simp only [T]; ring
    rw [e, hc, hp, hm]
    simp only [Pf, Gp, Gm]; ring

/-! ### Lemma P304 (a), Lemma P304, Lemma P305 -/

/-- **Lemma P304 (a)** (v232): `𝔟` of Lemma P304, defined by the formula of Lemma P242 with the
path `u` of Lemma P303 (extended holomorphically to a neighbourhood of `[−𝗌₀, 𝗌₀]`,
`n76_qd_U`), is on `[0, γ₀]` the analytic continuation `n76_fB = Σ_j 𝔟_jσ^j` of `𝔟` of
Lemma P242 (b) (which is `bB uL` on `B(0, ρ_B)`), and `|𝔟_j| ≤ K_b·ρ₁^{−j}`, `ρ₁ = 1.95`.

Scope: the coefficient bound and the holomorphy of `n76_fB` on `B(0, ρ₁)` are Theorem 240 (b)
of v230 (`n76_thm240_full`); `γ₀ = A₀`; `0 ≤ σ ≤ A₀` real.
[formalises: v232 Lemma P304 (a)] -/
theorem n76_lemP304_a :
    ∃ K, 0 ≤ K ∧ (∀ j, ‖bj uL j‖ ≤ K * n76_fR⁻¹ ^ j) ∧
      AnalyticOnNhd ℂ n76_fB (ball 0 n76_fR) ∧ (∀ σ ∈ ball (0 : ℂ) rhoB, n76_fB σ = bB uL σ) ∧
      A0 < n76_fR ∧ (∀ σ : ℝ, σ ∈ Icc 0 A0 → bB n76_qd_U σ = n76_fB σ) := by
  obtain ⟨K, hK0, hK, hA, hB, -⟩ := n76_thm240_full.2.1
  refine ⟨K, hK0, hK, hA, hB, ?_, fun σ hσ ↦ n76_qd_bB_eq n76_qd_hU hσ⟩
  have := n76_qd_A0_bounds
  norm_num [n76_fR]; linarith

/-- **Lemma P304** (v232): parts (a) (`n76_lemP304_a`) and (b) (`n76_lemP304_b`, every `Λ`);
see those for the scope.
[formalises: v232 Lemma P304] -/
theorem n76_lemP304 :
    (∃ K, 0 ≤ K ∧ (∀ j, ‖bj uL j‖ ≤ K * n76_fR⁻¹ ^ j) ∧
      AnalyticOnNhd ℂ n76_fB (ball 0 n76_fR) ∧ (∀ σ ∈ ball (0 : ℂ) rhoB, n76_fB σ = bB uL σ) ∧
      A0 < n76_fR ∧ (∀ σ : ℝ, σ ∈ Icc 0 A0 → bB n76_qd_U σ = n76_fB σ)) ∧
    ∀ Λ : ℝ, n76_HypP304 Λ :=
  ⟨n76_lemP304_a, n76_lemP304_b⟩

/-- **Lemma P305** of v232, (a) and (b), for every `Λ`: `n76_lemP305_of_P304` with Lemma P304 (b)
proved (`n76_lemP304_b`); the scope is that of `n76_lemP305`.
[formalises: v232 Lemma P305] -/
theorem n76_lemP305_full (Λ : ℝ) :
    (∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ t₀ → |σ| ≤ Λ → 1 ≤ J →
      ‖V189.gc 1 ((t : ℂ) * (1 + σ * I)) - ((√(2 / √5) : ℝ) : ℂ) *
          cexp (A0 / ((t : ℂ) * (1 + σ * I))) *
          ∑ j ∈ Finset.range J, V190.aP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
        C * (√t)⁻¹ * Real.exp (0.032 / t) +
        C * (1 + Real.exp (A0 * (1 / ((t : ℂ) * (1 + σ * I))).re) *
            (J * n76_pMJ J (1 / ((t : ℂ) * (1 + σ * I))).re))) ∧
    ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → |σ| ≤ Λ →
      ‖V189.gc 1 ((t : ℂ) * (1 + σ * I))‖ ≤
        C * (√t)⁻¹ * (Real.exp (A0 * (1 / ((t : ℂ) * (1 + σ * I))).re) +
          Real.exp (0.032 / t)) :=
  n76_lemP305_of_P304 (n76_lemP304_b Λ)

end MockTheta.N76
