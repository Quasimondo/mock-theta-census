module

public import MockTheta.N75KZData
import Mathlib.Tactic

/-!
# v219 Lemma P273: the integrand of `G_{±z}` near the saddle, and the kernel tail

`n75_k_ig_eq`: for `Im ũ > 0`, `Re τ > 0`, the integrand
`𝔦_c(ũ) = e^{iũ/2}e^{−ũ²/(2τ)}/(c·e^{iũ}; −Q)_∞`, `c = e^{iθ}z`, equals
`A_θ(û)e^{Φ̂(û)/τ′}(1 + ∫₀^∞ e^{−s/τ′}K_θ(û, s) ds)` with `û = 2ũ + π/2`, `τ′ = 4τ`
(Lemma P272 (b) of v219, `Φ⁽⁴⁾(ũ) = ¼Φ̂(û)`, and `s ↦ s/4` in the Laplace integral).

`n75_k_tail`: the tail `∫_{1/2}^∞` of that Laplace integral on `Im û = t′/2` is at most
`(160/3)e^{160/3}·e^{−ϰ′/4}` (the proof of Lemma P244 (b) of v211, with the bound
`|ρ̂⁽⁴⁾(w, s)| ≤ 5|w|/(6(1 − |w|))` of Lemma P272 (a)).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N75

/-- `c = e^{iθ}z`. -/
def n75_k_cz (θ : ℝ) : ℂ := cexp (I * θ) * V215.zq

/-- The integrand `𝔦_c(ũ) = e^{iũ/2}e^{−ũ²/(2τ)}/(c·e^{iũ}; −Q)_∞`. -/
def n75_k_ig (θ : ℝ) (τ u : ℂ) : ℂ := cexp (I * u / 2) * cexp (-u ^ 2 / (2 * τ)) *
  (∏' k : ℕ, (1 - n75_k_cz θ * cexp (I * u) * (-1 * cexp (-2 * τ)) ^ k))⁻¹

/-- The Laplace integral `∫₀^∞ e^{−s/τ′}K_θ(û, s) ds`. -/
def n75_k_LapK (θ : ℝ) (τ w : ℂ) : ℂ := ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * n75_k_Kz θ (w, s)

lemma n75_k_cz_mul (θ : ℝ) (u : ℂ) :
    n75_k_cz θ * cexp (I * u) = cexp (I * ((2 * u + π / 2) / 2 + θ)) := by
  rw [n75_k_cz, V215.zq, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring

lemma n75_k_norm_cz (θ : ℝ) : ‖n75_k_cz θ‖ = 1 := by
  rw [n75_k_cz, norm_mul, V215.norm_zq, mul_one, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-! ### The kernel on the real line -/

lemma n75_k_contK4 {ν : ℂ} (hw : ‖cexp (I * ν)‖ < 1) :
    Continuous fun x : ℝ ↦ N48.n48_fK4 (ν, (x : ℂ)) := by
  set w := cexp (I * ν)
  have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
  have c1 := V210.continuous_rhoHat_real hw
  have c2 := V210.continuous_rhoHat_real hw'
  have h2 : Continuous fun x : ℝ ↦ V210.rhoHat w ((2 * x : ℝ) : ℂ) :=
    c1.comp (continuous_const.mul continuous_id)
  have h3 : Continuous fun x : ℝ ↦ V210.rhoHat (-w) ((2 * x : ℝ) : ℂ) :=
    c2.comp (continuous_const.mul continuous_id)
  have e : (fun x : ℝ ↦ N48.n48_fK4 (ν, (x : ℂ))) = fun x : ℝ ↦
      2 * V210.rhoHat w ((2 * x : ℝ) : ℂ) + V210.rhoHat (-w) (x : ℂ) -
        2 * V210.rhoHat (-w) ((2 * x : ℝ) : ℂ) := by
    funext x; simp only [N48.n48_fK4, N48.n48_frho4, w]; push_cast; ring
  rw [e]
  exact ((continuous_const.mul h2).add c2).sub (continuous_const.mul h3)

lemma n75_k_measE4 {ν : ℂ} (hw : ‖cexp (I * ν)‖ < 1) :
    Measurable fun x : ℝ ↦ N48.n48_fE4 (ν, (x : ℂ)) := by
  have hK := n75_k_contK4 hw
  have e : (fun x : ℝ ↦ N48.n48_fE4 (ν, (x : ℂ))) = fun x : ℝ ↦
      ∑' n : ℕ, QSeries.Analytic.convPowR N48.n48_fK4 ν n x / ((n + 1).factorial : ℂ) := by
    funext x; rfl
  rw [e]
  exact Measurable.tsum fun n ↦
    ((QSeries.Analytic.continuous_convPowR hK n).div_const _).measurable

/-- `c(w) = 5|w|/(6(1 − |w|))`. -/
def n75_k_c4 (ν : ℂ) : ℝ := 5 * ‖cexp (I * ν)‖ / (6 * (1 - ‖cexp (I * ν)‖))

lemma n75_k_c4_nonneg {ν : ℂ} (hw : ‖cexp (I * ν)‖ < 1) : 0 ≤ n75_k_c4 ν :=
  div_nonneg (by positivity) (by linarith)

lemma n75_k_normE4 {ν : ℂ} (hw : ‖cexp (I * ν)‖ < 1) (x : ℝ) :
    ‖N48.n48_fE4 (ν, (x : ℂ))‖ ≤ n75_k_c4 ν * Real.exp (2 * √(n75_k_c4 ν * |x|)) := by
  have hτ1 : (0 : ℝ) < (1 : ℂ).re := by simp
  have hB := (N48.n48_fP272_a hw hτ1).2.2
  have h := N48.n48_fP272_b.2.2.2.2.1 ν x (n75_k_c4 ν) fun t _ ↦ by
    rw [show (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) by push_cast; rfl]
    exact hB _
  rwa [Complex.norm_real, Real.norm_eq_abs] at h

lemma n75_k_normKz {θ : ℝ} {w : ℂ} (hw : ‖cexp (I * (w / 2 + θ))‖ < 1) (x : ℝ) :
    ‖n75_k_Kz θ (w, (x : ℂ))‖ ≤ n75_k_c4 (w / 2 + θ) / 4 *
      Real.exp (2 * √(n75_k_c4 (w / 2 + θ) / 4 * |x|)) := by
  have h := n75_k_normE4 hw (x / 4)
  rw [n75_k_Kz, norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num,
    show ((x : ℂ) / 4) = ((x / 4 : ℝ) : ℂ) by push_cast; ring]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
  have e : n75_k_c4 (w / 2 + θ) * (|x| / 4) = n75_k_c4 (w / 2 + θ) / 4 * |x| := by ring
  rw [e] at h
  have h4 : (0 : ℝ) < 4 := by norm_num
  rw [div_le_iff₀ h4]
  calc ‖N48.n48_fE4 (w / 2 + θ, ((x / 4 : ℝ) : ℂ))‖ ≤ _ := h
    _ = _ := by ring

lemma n75_k_measKz (θ : ℝ) {w : ℂ} (hw : ‖cexp (I * (w / 2 + θ))‖ < 1) :
    Measurable fun x : ℝ ↦ n75_k_Kz θ (w, (x : ℂ)) := by
  have h := (n75_k_measE4 hw).comp (measurable_id.div_const (4 : ℝ))
  have e : (fun x : ℝ ↦ n75_k_Kz θ (w, (x : ℂ))) =
      fun x : ℝ ↦ N48.n48_fE4 (w / 2 + θ, ((x / 4 : ℝ) : ℂ)) / 4 := by
    funext x; rw [n75_k_Kz]; push_cast; ring_nf
  rw [e]
  exact h.div_const _

lemma n75_k_norm_lt (θ : ℝ) {w : ℂ} (hw : 0 < w.im) : ‖cexp (I * (w / 2 + θ))‖ < 1 := by
  rw [V210.norm_cexp_I_mul]
  exact Real.exp_lt_one_iff.2 (by simp; linarith)

lemma n75_k_integrableOn {θ : ℝ} {w τ : ℂ} (hw : 0 < w.im) (hτ : 0 < τ.re) :
    IntegrableOn (fun s : ℝ ↦ cexp (-(s : ℂ) / τ) * n75_k_Kz θ (w, (s : ℂ))) (Ioi 0) := by
  have hz := n75_k_norm_lt θ hw
  set c := n75_k_c4 (w / 2 + θ) / 4
  have hc : 0 ≤ c := div_nonneg (n75_k_c4_nonneg hz) (by norm_num)
  set κ := (1 / τ).re
  have hκ : 0 < κ := V210.inv_re_pos hτ
  have hb := (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < κ / 2)).const_mul
    (c * Real.exp (2 * c / κ))
  refine hb.mono' (((by fun_prop : Continuous fun s : ℝ ↦ cexp (-(s : ℂ) / τ)).measurable.mul
    (n75_k_measKz θ hz)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs ↦ ?_)
  have hs0 : 0 ≤ s := le_of_lt hs
  rw [norm_mul, V210.norm_cexp_neg_div]
  have h1 := n75_k_normKz hz s
  rw [abs_of_nonneg hs0] at h1
  have h2 : 2 * √(c * s) ≤ κ / 2 * s + c / (κ / 2) := V210.two_sqrt_le hc hs0 (by positivity)
  calc Real.exp (-κ * s) * ‖n75_k_Kz θ (w, (s : ℂ))‖
      ≤ Real.exp (-κ * s) * (c * Real.exp (κ / 2 * s + c / (κ / 2))) := by
        gcongr; exact h1.trans (by gcongr)
    _ = c * Real.exp (2 * c / κ) * Real.exp (-(κ / 2) * s) := by
        rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2; field_simp; ring

/-! ### The integrand near the saddle -/

theorem n75_k_ig_eq {θ : ℝ} (hθ : θ = 0 ∨ θ = π) {τ u : ℂ} (hτ : 0 < τ.re) (hu : 0 < u.im) :
    n75_k_ig θ τ u = n75_k_Az θ (2 * u + π / 2) * cexp (V211.PhiW (2 * u + π / 2) / (4 * τ)) *
      (1 + n75_k_LapK θ (4 * τ) (2 * u + π / 2)) := by
  set ν : ℂ := (2 * u + π / 2) / 2 + θ with hν
  have hνi : 0 < ν.im := by simp [ν]; linarith
  obtain ⟨hP, hF⟩ := N48.n48_fP272_b.2.2.2.2.2 ν τ hνi hτ
  have hprod : (∏' k : ℕ, (1 - n75_k_cz θ * cexp (I * u) * (-1 * cexp (-2 * τ)) ^ k)) =
      cexp (-N48.n48_fL4 (cexp (I * ν)) τ) := by
    rw [n75_k_cz_mul]
    simp_rw [neg_one_mul]
    exact hP.tprod_eq
  rw [n75_k_ig, hprod, hF]
  -- the pieces
  have hA : cexp (I * u / 2) * (1 - cexp (I * ν)) ^ (-1 / 2 : ℂ) = n75_k_Az θ (2 * u + π / 2) := by
    rw [n75_k_Az]; congr 2; ring
  have h2 : cexp (I * ν) ^ 2 = cexp (I * (2 * u + π / 2)) := by
    rw [← Complex.exp_nat_mul]
    have e : ((2 : ℕ) : ℂ) * (I * ν) = I * (2 * u + π / 2) + I * (2 * θ) := by
      simp only [ν]; push_cast; ring
    rw [e, Complex.exp_add, n75_k_cexp_two_theta hθ, mul_one]
  have hlt : ‖cexp (I * (2 * u + π / 2))‖ < 1 := by
    rw [V210.norm_cexp_I_mul]; exact Real.exp_lt_one_iff.2 (by simp; linarith)
  have hne : cexp (I * (2 * u + π / 2)) ≠ 1 := fun h ↦ by
    rw [h, norm_one] at hlt; exact lt_irrefl _ hlt
  have hPhi : V211.PhiW (2 * u + π / 2) =
      -(2 * u) ^ 2 / 2 + V210.Li2 (cexp (I * (2 * u + π / 2))) / 2 := by
    rw [V211.PhiW, add_sub_cancel_right, V189.PhiIc, V211.I_mul_cexp,
      V189.Li2c_eq_Li2 hlt.le hne]
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hE : cexp (-u ^ 2 / (2 * τ)) * cexp (V210.Li2 (cexp (I * ν) ^ 2) / (8 * τ)) =
      cexp (V211.PhiW (2 * u + π / 2) / (4 * τ)) := by
    rw [← Complex.exp_add, hPhi, h2]; congr 1; field_simp; ring
  -- the Laplace integral
  have hL : ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * N48.n48_fE4 (ν, (s : ℂ)) =
      n75_k_LapK θ (4 * τ) (2 * u + π / 2) := by
    rw [n75_k_LapK]
    have h := MeasureTheory.integral_comp_mul_left_Ioi
      (fun s : ℝ ↦ cexp (-(s : ℂ) / τ) * N48.n48_fE4 (ν, (s : ℂ))) 0
      (by norm_num : (0 : ℝ) < 1 / 4)
    rw [mul_zero] at h
    have e : (fun s : ℝ ↦ cexp (-(s : ℂ) / (4 * τ)) * n75_k_Kz θ (2 * u + π / 2, (s : ℂ))) =
        fun s : ℝ ↦ (1 / 4 : ℂ) * (cexp (-(((1 / 4 * s : ℝ)) : ℂ) / τ) *
          N48.n48_fE4 (ν, (((1 / 4 * s : ℝ)) : ℂ))) := by
      funext s
      rw [n75_k_Kz]
      simp only [ν]
      push_cast
      field_simp
    rw [e, integral_const_mul, h, inv_div, div_one, Complex.real_smul]
    push_cast
    ring
  rw [← hL, ← hA, ← hE]
  ring

/-! ### The tail of the Laplace integral (Lemma P244 (b) of v211 for `K_θ`) -/

/-- The constant of the tail. -/
def n75_k_CT : ℝ := 160 / 3 * Real.exp (160 / 3)

lemma n75_k_CT_nonneg : 0 ≤ n75_k_CT := by unfold n75_k_CT; positivity

theorem n75_k_tail {θ : ℝ} {w : ℂ} {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) (hσ : σ ^ 2 ≤ 15)
    (hw : w.im = t / 2) :
    ‖n75_k_LapK θ ((t : ℂ) * (1 + σ * I)) w -
        ∫ s in (0 : ℝ)..(1 / 2), cexp (-(s : ℂ) / ((t : ℂ) * (1 + σ * I))) *
          n75_k_Kz θ (w, (s : ℂ))‖ ≤
      n75_k_CT * Real.exp (-(1 / (t * (1 + σ ^ 2))) / 4) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hτ : 0 < τ.re := by simpa [τ] using ht
  have hw0 : 0 < w.im := by rw [hw]; positivity
  have hz := n75_k_norm_lt θ hw0
  set c := n75_k_c4 (w / 2 + θ) / 4
  have hc : 0 ≤ c := div_nonneg (n75_k_c4_nonneg hz) (by norm_num)
  have hc2 : c ≤ 5 / (3 * t) := by
    have hn : ‖cexp (I * (w / 2 + θ))‖ = Real.exp (-(t / 4)) := by
      rw [V210.norm_cexp_I_mul]; congr 1; simp [hw]; ring
    have h1 := V189.one_sub_exp_neg_ge (L := t / 4) (by positivity) (by linarith)
    have h2 : Real.exp (-(t / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    simp only [c, n75_k_c4, hn]
    rw [div_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith
  set κ := 1 / (t * (1 + σ ^ 2)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκre : (1 / τ).re = κ := V210.re_inv_tau ht
  have hκt : 1 / κ ≤ 16 * t := by rw [hκ, one_div_one_div]; nlinarith
  have hcκ : c / (κ / 2) ≤ 160 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : c * (1 / κ) ≤ 5 / (3 * t) * (16 * t) := mul_le_mul hc2 hκt (by positivity)
      (by positivity)
    have e : 5 / (3 * t) * (16 * t) = 80 / 3 := by field_simp; ring
    rw [e] at this
    have : c = c * (1 / κ) * κ := by field_simp
    nlinarith
  have hi := n75_k_integrableOn (θ := θ) hw0 hτ
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsplit : n75_k_LapK θ τ w - ∫ s in (0 : ℝ)..(1 / 2), cexp (-(s : ℂ) / τ) *
      n75_k_Kz θ (w, (s : ℂ)) =
        ∫ s in Ioi (1 / 2 : ℝ), cexp (-(s : ℂ) / τ) * n75_k_Kz θ (w, (s : ℂ)) := by
    rw [n75_k_LapK, ← Ioc_union_Ioi_eq_Ioi h12, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
      (hi.mono_set (Ioi_subset_Ioi h12)), intervalIntegral.integral_of_le h12]
    ring
  rw [hsplit]
  set K := c * Real.exp (160 / 3)
  have hint := (exp_neg_integrableOn_Ioi (1 / 2) (by positivity : 0 < κ / 2)).const_mul K
  refine (norm_integral_le_of_norm_le hint ?_).trans ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs ↦ ?_)
    have hs0 : 0 ≤ s := h12.trans (le_of_lt hs)
    rw [norm_mul, V210.norm_cexp_neg_div, hκre]
    have h1 := n75_k_normKz hz s
    rw [abs_of_nonneg hs0] at h1
    have h2 : 2 * √(c * s) ≤ κ / 2 * s + c / (κ / 2) := V210.two_sqrt_le hc hs0 (by positivity)
    calc Real.exp (-κ * s) * ‖n75_k_Kz θ (w, (s : ℂ))‖
        ≤ Real.exp (-κ * s) * (c * Real.exp (κ / 2 * s + 160 / 3)) := by
          gcongr; exact h1.trans (by gcongr; linarith)
      _ = K * Real.exp (-(κ / 2) * s) := by
          simp only [K]
          rw [Real.exp_add, show -(κ / 2) * s = -κ * s + κ / 2 * s by ring, Real.exp_add]; ring
  · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) _, neg_div_neg_eq]
    simp only [K, n75_k_CT]
    have e : Real.exp (-(κ / 2) * (1 / 2)) = Real.exp (-κ / 4) := by ring_nf
    rw [e]
    have hc' : c * (1 / (κ / 2)) ≤ 160 / 3 := by rw [mul_one_div]; exact hcκ
    calc c * Real.exp (160 / 3) * (Real.exp (-κ / 4) / (κ / 2))
        = c * (1 / (κ / 2)) * Real.exp (160 / 3) * Real.exp (-κ / 4) := by ring
      _ ≤ 160 / 3 * Real.exp (160 / 3) * Real.exp (-κ / 4) := by gcongr

end MockTheta.N75
