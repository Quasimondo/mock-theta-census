module

public import MockTheta.N75DGen
public import MockTheta.N75DT175b
import Mathlib.Tactic

/-!
# Theorem 175 (v176) for an abstract factor `P`: the limit of `L_n` and the statement

For `P` with `n75_d_y_Hyp P` and `P(t, s) = κ·2^s + O(t)` uniformly on `|s| ≤ S`:
`L_n − κ/(1 + 2e^{−bv}) → 0` uniformly for `v = nt ≤ V` (`n75_d_y_L_unif`), and the statement of
Theorem 175 with `κ/(1 + 2e^{−bv})` (`n75_d_y_thm175`). The proof is that of `N75DT175b.lean`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60

variable {P : ℝ → ℂ → ℂ} [hP : n75_d_y_Hyp P]

set_option maxHeartbeats 1000000 in
-- one long chain of estimates in a single proof
/-- **The limit of `L_n`** for an abstract `P` with `P(t, s) = κ·2^s + O(t)`: for every `V ≥ 0`,
`L_n − κ/(1 + 2e^{−bv}) → 0` as `t → 0`, uniformly in the `n` with `v = nt ≤ V`. -/
lemma n75_d_y_L_unif {a : ℝ} (b d : ℝ) (ha : 1 ≤ a) {κ : ℂ}
    (hasy : ∀ S : ℝ, 0 < S → ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∀ s : ℂ, ‖s‖ ≤ S → ‖P t s - κ * cexp (s * Real.log 2)‖ ≤ C * t)
    (V : ℝ) (_hV : 0 ≤ V) (ε : ℝ) (hε : 0 < ε) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ n : ℕ, (n : ℝ) * t ≤ V →
      ‖n75_d_y_L P a b d t n - κ / (1 + 2 * (Real.exp (-(b * (n * t))) : ℂ))‖ ≤ ε := by
  set J := ∫ τ, n75_d_D τ with hJ
  have hJ0 : 0 ≤ J := integral_nonneg n75_d_D_nonneg
  have hCP := n75_d_y_CP_pos P
  have h0 := n75_d_th0_pos ha
  set EV := Real.exp (|b| * V / 2) with hEV
  set B := 2 * (n75_d_y_CP P * Real.exp (|d| / 4) + ‖κ‖) * EV with hB
  have hB0 : 0 < B := by positivity
  -- the cut `T₀`
  obtain ⟨T₀, hT₀1, hT₀⟩ : ∃ T₀ : ℝ, 1 ≤ T₀ ∧ B * J * Real.exp (-(π * T₀ / 4)) ≤ ε := by
    have hlim : Tendsto (fun T : ℝ ↦ B * J * Real.exp (-(π * T / 4))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ ↦ π * T / 4) atTop atTop :=
        (tendsto_id.const_mul_atTop Real.pi_pos).atTop_div_const (by norm_num)
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (B * J)
    obtain ⟨T, hT⟩ := ((hlim.eventually (ge_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
    exact ⟨T, hT.2, hT.1⟩
  set S := T₀ + 1 with hS
  have hS0 : 0 < S := by linarith
  obtain ⟨CS, t₀, hCS, ht₀, hP⟩ := hasy S hS0
  set Cw := (a * S ^ 2 + |d| * S) / 2 + 1 with hCw
  have hCw0 : 0 < Cw := by
    have : (0 : ℝ) ≤ a := by linarith
    have : 0 ≤ (a * S ^ 2 + |d| * S) / 2 := by positivity
    linarith
  set Ab := EV * (3 * CS + 2 * ‖κ‖ * Cw) with hAb
  have hAb0 : 0 < Ab := by positivity
  set t₁ := min (min 1 t₀) (min (n75_d_th0 a / (T₀ + 1)) (min (1 / Cw) (ε / (Ab * J + 1))))
    with ht₁
  have ht₁0 : 0 < t₁ := by
    refine lt_min (lt_min one_pos ht₀) (lt_min (by positivity) (lt_min (by positivity) ?_))
    positivity
  refine ⟨t₁, ht₁0, fun t ht htt n hn ↦ ?_⟩
  have ht1 : t ≤ 1 := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htt0 : t ≤ t₀ := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htθ : t ≤ n75_d_th0 a / (T₀ + 1) := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htC : t ≤ 1 / Cw :=
    htt.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htε : t ≤ ε / (Ab * J + 1) :=
    htt.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  set v : ℝ := n * t with hv
  have hv0 : 0 ≤ v := by positivity
  set l : ℝ := Real.log 2 - b * v with hl
  have hl2 := Real.log_pos one_lt_two
  have hlV : Real.exp (-(l / 2)) ≤ EV := by
    refine Real.exp_le_exp.2 ?_
    have : b * v ≤ |b| * V := (le_abs_self b).trans' le_rfl |>.trans' le_rfl |> fun _ ↦ by
      calc b * v ≤ |b| * v := mul_le_mul_of_nonneg_right (le_abs_self b) hv0
        _ ≤ |b| * V := mul_le_mul_of_nonneg_left hn (abs_nonneg b)
    rw [hl]; linarith
  set τ₀ := n75_d_th0 a / t with hτ₀
  have hτ₀T : T₀ + 1 ≤ τ₀ := by
    rw [hτ₀, le_div_iff₀ ht]; rw [le_div_iff₀ (by linarith)] at htθ; linarith
  -- the functions
  set φ : ℝ → ℂ := fun τ ↦
    n75_d_y_g P a b d t n (((-1 / 2 : ℝ) : ℂ) + τ * I) / (Real.cosh (π * τ) : ℂ) with hφ
  set ψ : ℝ → ℂ := fun τ ↦
    κ * cexp ((l : ℂ) * (((-1 / 2 : ℝ) : ℂ) + τ * I)) / (Real.cosh (π * τ) : ℂ) with hψ
  have hφc : ContinuousOn φ (Icc (-τ₀) τ₀) := fun τ hτ ↦
    (n75_d_y_L_integrand_contAt (P := P) a b d ht n
      ((abs_le.2 hτ).trans_lt (n75_d_y_th0_div_lt ha ht))).continuousWithinAt
  have hψc : Continuous ψ := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun τ ↦ ?_
    exact_mod_cast (Real.cosh_pos _).ne'
  have hψn : ∀ τ, ‖ψ τ‖ ≤ ‖κ‖ * EV / Real.cosh (π * τ) := by
    intro τ
    simp only [hψ]
    rw [norm_div, norm_mul, n75_d_norm_cexp_left, Complex.norm_real,
      Real.norm_of_nonneg (Real.cosh_pos _).le]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlV (norm_nonneg _))
      (Real.cosh_pos _).le
  have hψi : Integrable ψ := by
    refine (n75_d_D_integrable.const_mul (‖κ‖ * EV)).mono' hψc.aestronglyMeasurable
      (Eventually.of_forall fun τ ↦ (hψn τ).trans ?_)
    have := n75_d_inv_cosh_le_D τ
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  set Ioc0 := Ioc (-τ₀) τ₀ with hIoc
  have hφi : Integrable (Ioc0.indicator φ) :=
    (integrable_indicator_iff measurableSet_Ioc).2
      ((hφc.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  -- `L` and `1/(1 + r)` as integrals over `ℝ`
  have hL : n75_d_y_L P a b d t n = (1 / 2) * ∫ τ, Ioc0.indicator φ τ := by
    rw [n75_d_y_L, MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [div_pos h0 ht])]
  have hR : κ / (1 + 2 * (Real.exp (-(b * (n * t))) : ℂ)) = (1 / 2) * ∫ τ, ψ τ := by
    have h := n57_lemmaP170_ad.2 (2 * Real.exp (-(b * v))) (by positivity)
    have e : ((1 : ℂ) + ((2 * Real.exp (-(b * v)) : ℝ) : ℂ)) =
        1 + 2 * (Real.exp (-(b * (n * t))) : ℂ) := by rw [hv]; push_cast; ring
    rw [e] at h
    rw [div_eq_mul_one_div, ← h, ← mul_assoc, mul_comm κ (1 / 2), mul_assoc,
      ← MeasureTheory.integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    simp only [hψ]
    rw [n75_d_cpow_eq, Complex.ofReal_cosh, mul_div_assoc]
    push_cast
    congr 3; simp only [hl]; push_cast; ring
  rw [hL, hR, ← mul_sub, ← integral_sub hφi hψi, norm_mul]
  -- the pointwise bound
  set bnd : ℝ → ℝ := fun τ ↦ (Ab * t + B * Real.exp (-(π * T₀ / 4))) * n75_d_D τ with hbnd
  have hpt : ∀ τ, ‖Ioc0.indicator φ τ - ψ τ‖ ≤ bnd τ := by
    intro τ
    have hD := n75_d_D_nonneg τ
    have hc := Real.cosh_pos (π * τ)
    rcases le_or_gt |τ| T₀ with hτ | hτ
    · -- the main part
      have hmem : τ ∈ Ioc0 := by
        rw [hIoc]
        exact ⟨by linarith [neg_abs_le τ], by linarith [le_abs_self τ]⟩
      rw [indicator_of_mem hmem]
      set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + τ * I with hs
      have hsS : ‖s‖ ≤ S := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
        norm_num; linarith
      have hPs := hP t ht htt0 s hsS
      set w : ℂ := -(t * ((a * s ^ 2 + d * s) / 2)) with hw
      have hwn : ‖w‖ ≤ Cw * t := by
        have h1 : ‖a * s ^ 2 + d * s‖ ≤ a * S ^ 2 + |d| * S := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ a), Real.norm_eq_abs]
          have : ‖s‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsS 2
          gcongr
        have h2 : ‖w‖ ≤ t * ((a * S ^ 2 + |d| * S) / 2) := by
          rw [hw, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, norm_div,
            Complex.norm_ofNat]
          gcongr
        calc ‖w‖ ≤ t * ((a * S ^ 2 + |d| * S) / 2) := h2
          _ ≤ Cw * t := by rw [hCw]; nlinarith
      have hw1 : ‖w‖ ≤ 1 := by
        refine hwn.trans ?_
        rw [le_div_iff₀ hCw0] at htC; linarith
      set z : ℂ := cexp (-(t * (b * n * s))) with hz
      have hgw : n75_d_y_g P a b d t n s = z * (cexp w * P t s) := by
        rw [n75_d_y_g, hz, hw, ← mul_assoc, ← Complex.exp_add]
        congr 2; ring
      have hls : cexp ((l : ℂ) * s) = z * cexp (s * Real.log 2) := by
        rw [hz, ← Complex.exp_add]; congr 1; rw [hl, hv]; push_cast; ring
      have hzn : ‖z‖ ≤ EV := by
        rw [hz, Complex.norm_exp]
        refine Real.exp_le_exp.2 ?_
        have : (-((t : ℂ) * (b * n * s))).re = b * (n * t) / 2 := by
          rw [hs]; simp; ring
        rw [this]
        have : b * v ≤ |b| * V :=
          calc b * v ≤ |b| * v := mul_le_mul_of_nonneg_right (le_abs_self b) hv0
            _ ≤ |b| * V := mul_le_mul_of_nonneg_left hn (abs_nonneg b)
        rw [hv] at this; linarith
      have h2n : ‖cexp (s * Real.log 2)‖ ≤ 1 := by
        rw [Complex.norm_exp]
        refine Real.exp_le_one_iff.2 ?_
        have : (s * Real.log 2).re = -(Real.log 2 / 2) := by
          rw [hs]
          simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
          ring
        rw [this]; linarith
      have hwe : ‖cexp w‖ ≤ 3 := by
        rw [Complex.norm_exp]
        calc Real.exp w.re ≤ Real.exp 1 :=
              Real.exp_le_exp.2 ((Complex.re_le_norm w).trans hw1)
          _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
      have hdiff : ‖n75_d_y_g P a b d t n s - κ * cexp ((l : ℂ) * s)‖ ≤ Ab * t := by
        rw [hgw, hls, show z * (cexp w * P t s) - κ * (z * cexp (s * Real.log 2)) =
          z * (cexp w * (P t s - κ * cexp (s * Real.log 2)) +
            κ * cexp (s * Real.log 2) * (cexp w - 1)) by ring]
        have hk := norm_exp_sub_one_le hw1
        calc ‖z * (cexp w * (P t s - κ * cexp (s * Real.log 2)) +
              κ * cexp (s * Real.log 2) * (cexp w - 1))‖ ≤
            EV * (3 * (CS * t) + ‖κ‖ * 1 * (2 * (Cw * t))) := by
              rw [norm_mul]
              refine mul_le_mul hzn ((norm_add_le _ _).trans (add_le_add ?_ ?_))
                (norm_nonneg _) (by positivity)
              · rw [norm_mul]
                exact mul_le_mul hwe hPs (norm_nonneg _) (by norm_num)
              · rw [norm_mul, norm_mul]
                exact mul_le_mul (mul_le_mul_of_nonneg_left h2n (norm_nonneg _))
                  (hk.trans (by linarith)) (norm_nonneg _) (by positivity)
          _ = Ab * t := by rw [hAb]; ring
      have e : φ τ - ψ τ =
          (n75_d_y_g P a b d t n s - κ * cexp ((l : ℂ) * s)) / (Real.cosh (π * τ) : ℂ) := by
        simp only [hφ, hψ, hs]; ring
      rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
      calc _ ≤ Ab * t / Real.cosh (π * τ) := div_le_div_of_nonneg_right hdiff hc.le
        _ = Ab * t * (1 / Real.cosh (π * τ)) := by ring
        _ ≤ Ab * t * n75_d_D τ := mul_le_mul_of_nonneg_left (n75_d_inv_cosh_le_D τ) (by positivity)
        _ ≤ _ := by
          simp only [hbnd]
          have : 0 ≤ B * Real.exp (-(π * T₀ / 4)) * n75_d_D τ := by positivity
          have e : (Ab * t + B * Real.exp (-(π * T₀ / 4))) * n75_d_D τ =
            Ab * t * n75_d_D τ + B * Real.exp (-(π * T₀ / 4)) * n75_d_D τ := by ring
          linarith
    · -- the tails
      have hgφ : ‖Ioc0.indicator φ τ‖ ≤
          n75_d_y_CP P * Real.exp (|d| / 4) * EV *
            (Real.exp (π / 2 * |τ|) / Real.cosh (π * τ)) := by
        by_cases hmem : τ ∈ Ioc0
        · rw [indicator_of_mem hmem]
          have hτ' : t * |τ| ≤ n75_d_th0 a := by
            have : |τ| ≤ τ₀ := abs_le.2 ⟨hmem.1.le, hmem.2⟩
            rwa [hτ₀, le_div_iff₀ ht, mul_comm] at this
          have hg := n75_d_y_g_left (P := P) (b := b) (d := d) ha ht ht1 n hτ'
          simp only [hφ]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
          have hbv : Real.exp (b * (n * t) / 2) ≤ EV := by
            refine Real.exp_le_exp.2 ?_
            have : b * v ≤ |b| * V :=
              calc b * v ≤ |b| * v := mul_le_mul_of_nonneg_right (le_abs_self b) hv0
                _ ≤ |b| * V := mul_le_mul_of_nonneg_left hn (abs_nonneg b)
            rw [← hv]; linarith
          calc _ ≤ n75_d_y_CP P * Real.exp (|d| / 4) * Real.exp (b * (n * t) / 2) *
                Real.exp (π / 2 * |τ|) / Real.cosh (π * τ) := div_le_div_of_nonneg_right hg hc.le
            _ ≤ n75_d_y_CP P * Real.exp (|d| / 4) * EV * Real.exp (π / 2 * |τ|) /
                Real.cosh (π * τ) := by gcongr
            _ = _ := by ring
        · rw [indicator_of_notMem hmem, norm_zero]; positivity
      have hψ2 : ‖ψ τ‖ ≤ ‖κ‖ * EV * (Real.exp (π / 2 * |τ|) / Real.cosh (π * τ)) := by
        refine (hψn τ).trans ?_
        rw [div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hc.le) (by positivity)
        exact Real.one_le_exp (by positivity)
      have hk := n75_d_exp_div_cosh_le (π / 2) τ
      have hk2 : Real.exp ((π / 2 - 3 * π / 4) * |τ|) ≤ Real.exp (-(π * T₀ / 4)) :=
        Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
      calc _ ≤ ‖Ioc0.indicator φ τ‖ + ‖ψ τ‖ := norm_sub_le _ _
        _ ≤ (n75_d_y_CP P * Real.exp (|d| / 4) + ‖κ‖) * EV *
            (Real.exp (π / 2 * |τ|) / Real.cosh (π * τ)) :=
            le_of_le_of_eq (add_le_add hgφ hψ2) (by ring)
        _ ≤ (n75_d_y_CP P * Real.exp (|d| / 4) + ‖κ‖) * EV *
            (2 * Real.exp ((π / 2 - 3 * π / 4) * |τ|) * n75_d_D τ) := by gcongr
        _ ≤ (n75_d_y_CP P * Real.exp (|d| / 4) + ‖κ‖) * EV *
            (2 * Real.exp (-(π * T₀ / 4)) * n75_d_D τ) := by gcongr
        _ = B * Real.exp (-(π * T₀ / 4)) * n75_d_D τ := by rw [hB]; ring
        _ ≤ _ := by
          simp only [hbnd]
          have : 0 ≤ Ab * t * n75_d_D τ := by positivity
          have e : (Ab * t + B * Real.exp (-(π * T₀ / 4))) * n75_d_D τ =
            Ab * t * n75_d_D τ + B * Real.exp (-(π * T₀ / 4)) * n75_d_D τ := by ring
          linarith
  have hint := norm_integral_le_of_norm_le (n75_d_D_integrable.const_mul
    (Ab * t + B * Real.exp (-(π * T₀ / 4)))) (Eventually.of_forall hpt)
  rw [MeasureTheory.integral_const_mul, ← hJ] at hint
  have h1 : Ab * t * J ≤ ε := by
    rw [le_div_iff₀ (by positivity)] at htε
    nlinarith
  have h2 : B * Real.exp (-(π * T₀ / 4)) * J ≤ ε := by linarith [hT₀]
  calc ‖(1 / 2 : ℂ)‖ * ‖∫ τ, Ioc0.indicator φ τ - ψ τ‖ ≤
      ‖(1 / 2 : ℂ)‖ * ((Ab * t + B * Real.exp (-(π * T₀ / 4))) * J) := by gcongr
    _ = (Ab * t * J + B * Real.exp (-(π * T₀ / 4)) * J) / 2 := by
      rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by rw [norm_div, norm_one, Complex.norm_ofNat] ]; ring
    _ ≤ ε := by linarith

/-- Theorem 175 for an abstract factor `P` (see the module docstring). -/
theorem n75_d_y_thm175 (a b d : ℝ) (ha : 1 ≤ a) {κ : ℂ}
    (hasy : ∀ S : ℝ, 0 < S → ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∀ s : ℂ, ‖s‖ ≤ S → ‖P t s - κ * cexp (s * Real.log 2)‖ ≤ C * t) :
    ∃ C C₁ : ℝ, 0 < C ∧ 0 < C₁ ∧
      (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
        Summable (fun m : ℕ ↦ (-1 : ℂ) ^ m * n75_d_y_g P a b d t n m) ∧
        ‖n75_d_y_L P a b d t n‖ ≤ C * Real.exp (b * (n * t) / 2) ∧
        ‖n75_d_y_I P a b d t n - n75_d_y_L P a b d t n‖ ≤
          C / t * Real.exp (C₁ * (n * t)) *
            Real.exp ((n75_d_M a b (n * t) - π ^ 2 / (2 * a + 1)) / t)) ∧
      (∀ V : ℝ, 0 ≤ V → ∀ ε : ℝ, 0 < ε → ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ →
        ∀ n : ℕ, (n : ℝ) * t ≤ V →
          ‖n75_d_y_L P a b d t n - κ / (1 + 2 * (Real.exp (-(b * (n * t))) : ℂ))‖ ≤ ε) := by
  obtain ⟨CT, C₁, hCT, hC₁, hT⟩ := n75_d_y_T_bound (P := P) b d ha
  obtain ⟨CL, hCL, hL⟩ := n75_d_y_L_bound (P := P) b d ha
  refine ⟨max CT CL, C₁, lt_max_of_lt_left hCT, hC₁, fun t ht ht1 n ↦
    ⟨n75_d_y_summable (P := P) ha ht ht1 n,
    (hL t ht ht1 n).trans (by gcongr; exact le_max_right _ _),
    (hT t ht ht1 n).trans (by gcongr; exact le_max_left _ _)⟩,
    fun V hV ε hε ↦ n75_d_y_L_unif b d ha hasy V hV ε hε⟩

end MockTheta.N75
