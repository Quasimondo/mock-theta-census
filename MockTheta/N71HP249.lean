module

public import MockTheta.N71HNum
public import MockTheta.N71C2Real
public import MockTheta.N71C2Cl2
public import MockTheta.N71CV
public import MockTheta.N52CBP283
import Mathlib.Tactic

/-!
# v212, Lemma P249: the points `x^±` with `|f_i(x^±)| = σ₁ = 0.2`, the arcs and the real line

`f = f_i = A₁ − Φ_i`, `x₀ = −π/6`, `N(x) = |f(x)|` on the real line (strictly decreasing on
`(−π/2, x₀]`, strictly increasing on `[x₀, 7π/6)`, Lemma P245 (b) of v211 (`N48`)).

* (a) `x⁻ ∈ [x₀ − 0.6473, x₀ − 0.6472]` from the intermediate value theorem, with
  `|f(x₀ − 0.6472)| < 0.2 < |f(x₀ − 0.6473)|` from `y − y·log y + y³/72 ≤ Cl₂(y) ≤
  y − y·log y + y³/72 + y⁵/2000` (`N71C2Cl2`, `N52CBP283`), the series of `log(1 − x)` and
  `V = 1.0149416064…` (`N71CV`); `x⁺ ∈ [x₀ + 0.6472, x₀ + 0.731]`. `δ = x₀ − x⁻ < x⁺ − x₀`
  because `Cl₂(π/3 − h) < Cl₂(π/3 + h)` for `0 < h < π/3` (the derivative of the difference is
  `−log(2cos h − 1) > 0`). `κ₀ = (3/8)δ² = σ₁cos(2α⁻) ∈ [0.157077, 0.157126]`;
  `𝗌(x⁺) = 𝗌₁e^{iα⁺}`, `𝗌(x⁻) = −𝗌₁e^{iα⁻}` (`𝗌 = n71_b_sg`, `𝗌₁ = 0.4^{1/2}`).
* (b) `Re((Φ_i(u(𝗌)) − A₁)/τ) ≤ −κ₀ϰ` on the arcs `𝗌 = ±𝗌₁e^{iα}`, `0 ≤ α ≤ α^±`.
* (c) `Re(Φ_i(x)/τ) ≤ Re(A₁/τ) − κ₀ϰ` for real `x ∉ (x⁻, x⁺)` (Lemma P245 (e) of v211).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N71

/-! ### `log` and `Cl₂` near `0.4` -/

lemma n71_h_log_le {y : ℝ} (hy0 : 0 < y) (hx : |1 - 2 * y| < 1) :
    Real.log y ≤ -(∑ i ∈ Finset.range 6, (1 - 2 * y) ^ (i + 1) / (i + 1)) +
      |1 - 2 * y| ^ 7 / (1 - |1 - 2 * y|) - 0.6931471803 := by
  have h := Real.abs_log_sub_add_sum_range_le hx 6
  rw [show 1 - (1 - 2 * y) = 2 * y by ring, Real.log_mul (by norm_num) hy0.ne'] at h
  have := (abs_le.1 h).2
  have h2 := Real.log_two_gt_d9
  linarith

lemma n71_h_log_ge {y : ℝ} (hy0 : 0 < y) (hx : |1 - 2 * y| < 1) :
    -(∑ i ∈ Finset.range 6, (1 - 2 * y) ^ (i + 1) / (i + 1)) -
      |1 - 2 * y| ^ 7 / (1 - |1 - 2 * y|) - 0.6931471808 ≤ Real.log y := by
  have h := Real.abs_log_sub_add_sum_range_le hx 6
  rw [show 1 - (1 - 2 * y) = 2 * y by ring, Real.log_mul (by norm_num) hy0.ne'] at h
  have := (abs_le.1 h).1
  have h2 := Real.log_two_lt_d9
  linarith

/-- `Cl₂(π/3 − 0.6472) ≥ 0.76739`. -/
lemma n71_h_cl_a : 0.76739 ≤ V189.Cl2 (π / 3 - 0.6472) := by
  have hp := Real.pi_gt_d6
  have hl := n71_h_log_le (y := 149999 / 375000) (by norm_num) (by norm_num [abs_lt])
  have h1 := n71_c2_Cl2_ge (y := 149999 / 375000) (by norm_num) (by norm_num)
  have h2 : V189.Cl2 (149999 / 375000) ≤ V189.Cl2 (π / 3 - 0.6472) :=
    V189.Cl2_monotoneOn ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  norm_num [Finset.sum_range_succ, abs_of_pos] at hl
  have h3 := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 149999 / 375000 by norm_num)
  linarith

/-- `Cl₂(π/3 − 0.6473) ≤ 0.76733`. -/
lemma n71_h_cl_b : V189.Cl2 (π / 3 - 0.6473) ≤ 0.76733 := by
  have hp' := Real.pi_lt_d6
  have hp := Real.pi_gt_d6
  have hl := n71_h_log_ge (y := 1199693 / 3000000) (by norm_num) (by norm_num [abs_lt])
  have h1 := N52.n52_cb_Cl2_le_U (y := 1199693 / 3000000) (by norm_num) (by norm_num)
  have h2 : V189.Cl2 (π / 3 - 0.6473) ≤ V189.Cl2 (1199693 / 3000000) :=
    V189.Cl2_monotoneOn ⟨by linarith [Real.pi_gt_three], by linarith⟩ ⟨by norm_num, by linarith⟩
      (by linarith)
  rw [N52.n52_cb_U] at h1
  norm_num [Finset.sum_range_succ, abs_of_pos] at hl
  have h3 := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 1199693 / 3000000 by norm_num)
  linarith

/-- `Cl₂(π/3 − h) < Cl₂(π/3 + h)` for `0 < h < π/3`. -/
lemma n71_h_cl_sym {h : ℝ} (h0 : 0 < h) (h1 : h < π / 3) :
    V189.Cl2 (π / 3 - h) < V189.Cl2 (π / 3 + h) := by
  have hp := Real.pi_gt_three
  set g : ℝ → ℝ := fun y ↦ V189.Cl2 (π / 3 + 1 * y) - V189.Cl2 (π / 3 + -1 * y) with hg
  have hd : ∀ y ∈ Ioo (0 : ℝ) h, HasDerivAt g
      (-Real.log (2 * Real.sin ((π / 3 + 1 * y) / 2)) * 1 -
        -Real.log (2 * Real.sin ((π / 3 + -1 * y) / 2)) * -1) y := fun y hy ↦ by
    obtain ⟨hy0, hy1⟩ := hy
    exact (n71_c2_hd_Cl2 (π / 3) 1 y (by linarith) (by linarith)).sub
      (n71_c2_hd_Cl2 (π / 3) (-1) y (by linarith) (by linarith))
  have hpos : ∀ y ∈ Ioo (0 : ℝ) h, 0 < -Real.log (2 * Real.sin ((π / 3 + 1 * y) / 2)) * 1 -
      -Real.log (2 * Real.sin ((π / 3 + -1 * y) / 2)) * -1 := fun y hy ↦ by
    obtain ⟨hy0, hy1⟩ := hy
    have ha : 0 < 2 * Real.sin ((π / 3 + 1 * y) / 2) :=
      V189.two_sin_half_pos (by linarith) (by linarith)
    have hb : 0 < 2 * Real.sin ((π / 3 + -1 * y) / 2) :=
      V189.two_sin_half_pos (by linarith) (by linarith)
    have hprod : 2 * Real.sin ((π / 3 + 1 * y) / 2) * (2 * Real.sin ((π / 3 + -1 * y) / 2)) =
        2 * Real.cos y - 1 := by
      have e1 : (π / 3 + 1 * y) / 2 = π / 6 + y / 2 := by ring
      have e2 : (π / 3 + -1 * y) / 2 = π / 6 - y / 2 := by ring
      rw [e1, e2, Real.sin_add, Real.sin_sub]
      have hc : Real.cos y = 2 * Real.cos (y / 2) ^ 2 - 1 := by
        have := Real.cos_sq (y / 2)
        rw [show 2 * (y / 2) = y by ring] at this; linarith
      have hs := Real.sin_sq_add_cos_sq (y / 2)
      rw [hc, Real.sin_pi_div_six, Real.cos_pi_div_six]
      have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hc1 : Real.cos y < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hy0
    have hc2 : 1 / 2 < Real.cos y := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hy0.le (by linarith) (by linarith)
    have hlog : Real.log (2 * Real.sin ((π / 3 + 1 * y) / 2)) +
        Real.log (2 * Real.sin ((π / 3 + -1 * y) / 2)) < 0 := by
      rw [← Real.log_mul ha.ne' hb.ne', hprod]
      exact Real.log_neg (by linarith) (by linarith)
    linarith
  have hcont : ContinuousOn g (Icc 0 h) := by
    have := V189.continuous_Cl2
    exact (by fun_prop : Continuous g).continuousOn
  have hmono : StrictMonoOn g (Icc 0 h) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 h) hcont fun y hy ↦ ?_
    rw [interior_Icc] at hy
    rw [(hd y hy).deriv]
    exact hpos y hy
  have := hmono ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0
  simp only [hg, add_zero, neg_zero, sub_self, one_mul, neg_mul] at this
  rw [show π / 3 + -h = π / 3 - h by ring] at this
  linarith

/-! ### The points -/

lemma n71_h_N_cont : ContinuousOn (fun x : ℝ ↦ ‖n71_fi x‖) (Ioo (-(π / 2)) (3 * π / 2)) :=
  N48.n48_fN_cont

/-- `|f(x)|² = ((3/8)(x − x₀)²)² + ((V − Cl₂(x + π/2))/2)²`. -/
lemma n71_h_N_sq {x : ℝ} (h1 : -(π / 2) < x) (h2 : x < 3 * π / 2) :
    ‖n71_fi x‖ ^ 2 = (3 / 8 * (x + π / 6) ^ 2) ^ 2 +
      ((V210.Vcl - V189.Cl2 (x + π / 2)) / 2) ^ 2 := by
  obtain ⟨hre, him⟩ := n71_h_fi_real h1 h2
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring

lemma n71_h_N_a : ‖n71_fi ((-(π / 6) - 0.6472 : ℝ) : ℂ)‖ < 0.2 := by
  have hp := Real.pi_gt_d6
  have hV := n71_c_V_bounds
  have hc := n71_h_cl_a
  have hsq := n71_h_N_sq (x := -(π / 6) - 0.6472) (by linarith) (by linarith)
  rw [show -(π / 6) - 0.6472 + π / 6 = -0.6472 by ring,
    show -(π / 6) - 0.6472 + π / 2 = π / 3 - 0.6472 by ring] at hsq
  have hcl := V189.Cl2_Icc (x := π / 3 - 0.6472) (by linarith) (by linarith)
  have hle : V189.Cl2 (π / 3 - 0.6472) ≤ V210.Vcl := by rw [V210.Vcl_eq]; exact hcl.2
  have : ‖n71_fi ((-(π / 6) - 0.6472 : ℝ) : ℂ)‖ ^ 2 < 0.2 ^ 2 := by rw [hsq]; nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 this

lemma n71_h_N_b : 0.2 < ‖n71_fi ((-(π / 6) - 0.6473 : ℝ) : ℂ)‖ := by
  have hp := Real.pi_gt_d6
  have hV := n71_c_V_bounds
  have hc := n71_h_cl_b
  have hsq := n71_h_N_sq (x := -(π / 6) - 0.6473) (by linarith) (by linarith)
  rw [show -(π / 6) - 0.6473 + π / 6 = -0.6473 by ring,
    show -(π / 6) - 0.6473 + π / 2 = π / 3 - 0.6473 by ring] at hsq
  have : 0.2 ^ 2 < ‖n71_fi ((-(π / 6) - 0.6473 : ℝ) : ℂ)‖ ^ 2 := by rw [hsq]; nlinarith
  exact (pow_lt_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1 this

/-- `|f(x₀ + h)| < |f(x₀ − h)|` for `0 < h < π/3`. -/
lemma n71_h_N_sym {h : ℝ} (h0 : 0 < h) (h1 : h < π / 3) :
    ‖n71_fi ((-(π / 6) + h : ℝ) : ℂ)‖ < ‖n71_fi ((-(π / 6) - h : ℝ) : ℂ)‖ := by
  have hp := Real.pi_gt_three
  have hs := n71_h_cl_sym h0 h1
  have hA := n71_h_N_sq (x := -(π / 6) + h) (by linarith) (by linarith)
  have hB := n71_h_N_sq (x := -(π / 6) - h) (by linarith) (by linarith)
  rw [show -(π / 6) + h + π / 6 = h by ring,
    show -(π / 6) + h + π / 2 = π / 3 + h by ring] at hA
  rw [show -(π / 6) - h + π / 6 = -h by ring,
    show -(π / 6) - h + π / 2 = π / 3 - h by ring] at hB
  have hcl := V189.Cl2_Icc (x := π / 3 + h) (by linarith) (by linarith)
  have hle : V189.Cl2 (π / 3 + h) ≤ V210.Vcl := by rw [V210.Vcl_eq]; exact hcl.2
  have : ‖n71_fi ((-(π / 6) + h : ℝ) : ℂ)‖ ^ 2 < ‖n71_fi ((-(π / 6) - h : ℝ) : ℂ)‖ ^ 2 := by
    rw [hA, hB]; nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem n71_h_xL_ex :
    ∃ x ∈ Icc (-(π / 6) - 0.6473) (-(π / 6) - 0.6472), ‖n71_fi x‖ = 0.2 := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  have hc : ContinuousOn (fun x : ℝ ↦ ‖n71_fi x‖)
      (Icc (-(π / 6) - 0.6473) (-(π / 6) - 0.6472)) :=
    n71_h_N_cont.mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' (by linarith) hc ⟨n71_h_N_a.le, n71_h_N_b.le⟩
  exact ⟨x, hx, hfx⟩

lemma n71_h_N_right : 0.2 ≤ ‖n71_fi ((-(π / 6) + 0.731 : ℝ) : ℂ)‖ := by
  have hp := Real.pi_gt_d6
  obtain ⟨hre, -⟩ := n71_h_fi_real (x := -(π / 6) + 0.731) (by linarith) (by linarith)
  rw [show -(π / 6) + 0.731 + π / 6 = 0.731 by ring] at hre
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  rw [hre]; norm_num

theorem n71_h_xR_ex :
    ∃ x ∈ Icc (-(π / 6) + 0.6472) (-(π / 6) + 0.731), ‖n71_fi x‖ = 0.2 := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  have hc : ContinuousOn (fun x : ℝ ↦ ‖n71_fi x‖)
      (Icc (-(π / 6) + 0.6472) (-(π / 6) + 0.731)) :=
    n71_h_N_cont.mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlo : ‖n71_fi ((-(π / 6) + 0.6472 : ℝ) : ℂ)‖ ≤ 0.2 :=
    ((n71_h_N_sym (h := 0.6472) (by norm_num) (by linarith)).trans n71_h_N_a).le
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (by linarith) hc ⟨hlo, n71_h_N_right⟩
  exact ⟨x, hx, hfx⟩

/-- `x⁻`. -/
def n71_h_xL : ℝ := n71_h_xL_ex.choose

/-- `x⁺`. -/
def n71_h_xR : ℝ := n71_h_xR_ex.choose

lemma n71_h_xL_spec : n71_h_xL ∈ Icc (-(π / 6) - 0.6473) (-(π / 6) - 0.6472) ∧
    ‖n71_fi n71_h_xL‖ = 0.2 := n71_h_xL_ex.choose_spec

lemma n71_h_xR_spec : n71_h_xR ∈ Icc (-(π / 6) + 0.6472) (-(π / 6) + 0.731) ∧
    ‖n71_fi n71_h_xR‖ = 0.2 := n71_h_xR_ex.choose_spec

/-- `δ = x₀ − x⁻`. -/
def n71_h_δ : ℝ := -(π / 6) - n71_h_xL

/-- `κ₀ = (3/8)δ²`. -/
def n71_h_κ0 : ℝ := 3 / 8 * n71_h_δ ^ 2

lemma n71_h_δ_bounds : 0.6472 ≤ n71_h_δ ∧ n71_h_δ ≤ 0.6473 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := n71_h_xL_spec
  unfold n71_h_δ; constructor <;> linarith

lemma n71_h_κ0_bounds : 0.157075 ≤ n71_h_κ0 ∧ n71_h_κ0 ≤ 0.157126 := by
  obtain ⟨h1, h2⟩ := n71_h_δ_bounds
  have h3 := mul_le_mul h1 h1 (by norm_num) (by linarith)
  have h4 := mul_le_mul h2 h2 (by linarith) (by norm_num)
  unfold n71_h_κ0; constructor <;> nlinarith

/-- The real points with `|f| = 0.2` in `(−π/2, 7π/6)` are exactly `x⁻` and `x⁺`. -/
theorem n71_h_two_points {x : ℝ} (h1 : -(π / 2) < x) (h2 : x < 7 * π / 6) :
    ‖n71_fi x‖ = 0.2 ↔ x = n71_h_xL ∨ x = n71_h_xR := by
  have hp := Real.pi_gt_d6
  obtain ⟨⟨a1, a2⟩, ha⟩ := n71_h_xL_spec
  obtain ⟨⟨b1, b2⟩, hb⟩ := n71_h_xR_spec
  constructor
  · intro hx
    rcases le_total x (-(π / 6)) with h | h
    · left
      refine N48.n48_fN_anti.injOn ⟨h1, h⟩ ⟨by linarith, by linarith⟩ ?_
      change ‖n71_fi x‖ = ‖n71_fi n71_h_xL‖; rw [hx, ha]
    · right
      refine N48.n48_fN_mono.injOn ⟨h, h2⟩ ⟨by linarith, by linarith⟩ ?_
      change ‖n71_fi x‖ = ‖n71_fi n71_h_xR‖; rw [hx, hb]
  · rintro (rfl | rfl)
    · exact ha
    · exact hb

lemma n71_h_δ_lt : n71_h_δ < n71_h_xR - -(π / 6) := by
  have hp := Real.pi_gt_d6
  obtain ⟨d1, d2⟩ := n71_h_δ_bounds
  obtain ⟨⟨b1, b2⟩, hb⟩ := n71_h_xR_spec
  obtain ⟨-, ha⟩ := n71_h_xL_spec
  by_contra hcon
  push Not at hcon
  have hs := n71_h_N_sym (h := n71_h_δ) (by linarith) (by linarith)
  rw [show -(π / 6) - n71_h_δ = n71_h_xL by unfold n71_h_δ; ring, ha] at hs
  have hm := N48.n48_fN_mono.monotoneOn (a := n71_h_xR) (b := -(π / 6) + n71_h_δ)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  change ‖n71_fi n71_h_xR‖ ≤ ‖n71_fi ((-(π / 6) + n71_h_δ : ℝ) : ℂ)‖ at hm
  rw [hb] at hm
  linarith

lemma n71_h_xL_Gi : (n71_h_xL : ℂ) ∈ n71_Gi := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  obtain ⟨⟨a1, a2⟩, -⟩ := n71_h_xL_spec
  exact n71_gp2a_real_mem (by linarith) (by linarith)

lemma n71_h_xR_Gi : (n71_h_xR : ℂ) ∈ n71_Gi := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  obtain ⟨⟨a1, a2⟩, -⟩ := n71_h_xR_spec
  exact n71_gp2a_real_mem (by linarith) (by linarith)

/-- `α⁻ = arg f(x⁻)/2`. -/
def n71_h_aL : ℝ := arg (n71_fi n71_h_xL) / 2

/-- `α⁺ = arg f(x⁺)/2`. -/
def n71_h_aR : ℝ := arg (n71_fi n71_h_xR) / 2

lemma n71_h_args : π / 6 ≤ 2 * n71_h_aL ∧ 2 * n71_h_aL < π / 4 ∧ 0 < 2 * n71_h_aR ∧
    2 * n71_h_aR ≤ π / 6 := by
  have hp := Real.pi_gt_d6
  obtain ⟨⟨a1, a2⟩, -⟩ := n71_h_xL_spec
  obtain ⟨⟨b1, b2⟩, -⟩ := n71_h_xR_spec
  obtain ⟨l1, l2⟩ := n71_c2_arg_left n71_h_xL_Gi (by linarith)
  obtain ⟨r1, r2⟩ := n71_c2_arg_right n71_h_xR_Gi (by linarith)
  unfold n71_h_aL n71_h_aR
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma n71_h_κ0_eq : n71_h_κ0 = 0.2 * Real.cos (2 * n71_h_aL) := by
  have hp := Real.pi_gt_d6
  obtain ⟨⟨a1, a2⟩, ha⟩ := n71_h_xL_spec
  obtain ⟨hre, -⟩ := n71_h_fi_real (x := n71_h_xL) (by linarith) (by linarith)
  have h := Complex.norm_mul_cos_arg (n71_fi n71_h_xL)
  rw [ha, hre] at h
  unfold n71_h_κ0 n71_h_δ n71_h_aL
  rw [show 2 * (arg (n71_fi n71_h_xL) / 2) = arg (n71_fi n71_h_xL) by ring, h]
  ring

/-- `|f(x)| = 0.2` gives `2f(x) = (𝗌₁e^{iα})²`, `2α = arg f(x)`. -/
lemma n71_h_two_f {x : ℝ} (hx : ‖n71_fi x‖ = 0.2) :
    2 * n71_fi x = (((√0.4 : ℝ) : ℂ) * cexp ((arg (n71_fi x) / 2 : ℝ) * I)) ^ 2 := by
  have h := Complex.norm_mul_exp_arg_mul_I (n71_fi x)
  rw [hx] at h
  rw [mul_pow, ← Complex.exp_nat_mul, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  nth_rewrite 1 [← h]
  push_cast
  ring_nf

lemma n71_h_sg_xR : n71_b_sg n71_h_xR = ((√0.4 : ℝ) : ℂ) * cexp ((n71_h_aR : ℝ) * I) := by
  have hp := Real.pi_gt_d6
  obtain ⟨⟨b1, b2⟩, hb⟩ := n71_h_xR_spec
  have hsq : n71_b_sg n71_h_xR ^ 2 = (((√0.4 : ℝ) : ℂ) * cexp ((n71_h_aR : ℝ) * I)) ^ 2 := by
    rw [n71_b_sg_sq, n71_h_two_f hb]; rfl
  have hre := n71_gp2a_sg_re_right (x := n71_h_xR) (by linarith) (by linarith)
  obtain ⟨-, -, r1, r2⟩ := n71_h_args
  have hw : 0 < (((√0.4 : ℝ) : ℂ) * cexp ((n71_h_aR : ℝ) * I)).re := by
    rw [re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have : 0 < Real.cos n71_h_aR :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have : 0 < √0.4 := Real.sqrt_pos.2 (by norm_num)
    positivity
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact h
  · rw [h, neg_re] at hre; linarith

lemma n71_h_sg_xL : n71_b_sg n71_h_xL = -(((√0.4 : ℝ) : ℂ) * cexp ((n71_h_aL : ℝ) * I)) := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  obtain ⟨⟨a1, a2⟩, ha⟩ := n71_h_xL_spec
  have hsq : n71_b_sg n71_h_xL ^ 2 = (((√0.4 : ℝ) : ℂ) * cexp ((n71_h_aL : ℝ) * I)) ^ 2 := by
    rw [n71_b_sg_sq, n71_h_two_f ha]; rfl
  have hre := n71_gp2a_sg_re_left (x := n71_h_xL) (by linarith) (by linarith)
  obtain ⟨l1, l2, -, -⟩ := n71_h_args
  have hw : 0 < (((√0.4 : ℝ) : ℂ) * cexp ((n71_h_aL : ℝ) * I)).re := by
    rw [re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have : 0 < Real.cos n71_h_aL :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have : 0 < √0.4 := Real.sqrt_pos.2 (by norm_num)
    positivity
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · rw [h] at hre; linarith
  · exact h

/-! ### The tagged statements -/

/-- **Lemma P249 (a)** of v212: the two real points `x⁻ < x₀ < x⁺` of `(−π/2, 7π/6)` with
`|f_i(x^±)| = σ₁ = 0.2`, in `G_i`; `2α^± = arg f_i(x^±)`; `𝗌(x⁺) = 𝗌₁e^{iα⁺}`,
`𝗌(x⁻) = −𝗌₁e^{iα⁻}`; `δ = x₀ − x⁻ < x⁺ − x₀`; `κ₀ = (3/8)δ² = σ₁cos(2α⁻)`.

Scope: `f_i = n71_fi`, `𝗌 = n71_b_sg` (the inverse of the Morse coordinate, `𝗌² = 2f_i` on
`G_i`), `𝗌₁ = 0.4^{1/2}`. The numerical values are enclosures, coarser than the text's digits:
`x⁻ ∈ [−1.1709, −1.1707]`, `δ ∈ [0.6472, 0.6473]`, `κ₀ ∈ [0.157075, 0.157126]` (text:
`−1.170830807…`, `0.64723…`, `0.15709…`), `x⁺ ∈ [0.1236, 0.2075]` (text: `0.172992335…`), and
for the angles only `π/6 ≤ 2α⁻ < π/4`, `0 < 2α⁺ ≤ π/6` (text: `0.66737…`, `0.42794…`).

[formalises: v212 Lemma P249 (a, with x⁺ and the angles α^± coarsely enclosed)] -/
theorem n71_h_P249_a :
    (∀ x : ℝ, -(π / 2) < x → x < 7 * π / 6 →
      (‖n71_fi x‖ = 0.2 ↔ x = n71_h_xL ∨ x = n71_h_xR)) ∧
    n71_h_xL < -(π / 6) ∧ -(π / 6) < n71_h_xR ∧
    (n71_h_xL : ℂ) ∈ n71_Gi ∧ (n71_h_xR : ℂ) ∈ n71_Gi ∧
    (-1.1709 ≤ n71_h_xL ∧ n71_h_xL ≤ -1.1707) ∧ (0.1236 ≤ n71_h_xR ∧ n71_h_xR ≤ 0.2075) ∧
    (π / 6 ≤ 2 * n71_h_aL ∧ 2 * n71_h_aL < π / 4 ∧ 0 < 2 * n71_h_aR ∧
      2 * n71_h_aR ≤ π / 6) ∧
    n71_b_sg n71_h_xR = ((√0.4 : ℝ) : ℂ) * cexp ((n71_h_aR : ℝ) * I) ∧
    n71_b_sg n71_h_xL = -(((√0.4 : ℝ) : ℂ) * cexp ((n71_h_aL : ℝ) * I)) ∧
    n71_h_δ < n71_h_xR - -(π / 6) ∧ (0.6472 ≤ n71_h_δ ∧ n71_h_δ ≤ 0.6473) ∧
    n71_h_κ0 = 0.2 * Real.cos (2 * n71_h_aL) ∧ (0.157075 ≤ n71_h_κ0 ∧ n71_h_κ0 ≤ 0.157126) := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  obtain ⟨⟨a1, a2⟩, -⟩ := n71_h_xL_spec
  obtain ⟨⟨b1, b2⟩, -⟩ := n71_h_xR_spec
  exact ⟨fun x h1 h2 ↦ n71_h_two_points h1 h2, by linarith, by linarith, n71_h_xL_Gi,
    n71_h_xR_Gi, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, n71_h_args,
    n71_h_sg_xR, n71_h_sg_xL, n71_h_δ_lt, n71_h_δ_bounds, n71_h_κ0_eq, n71_h_κ0_bounds⟩

/-- `Re(−σ₁e^{iθ}/τ) ≤ −κ₀ϰ` for `0 ≤ θ ≤ 2α⁻`, `σ ≥ 0`. -/
lemma n71_h_arc_key {θ t σ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * n71_h_aL) (ht : 0 < t)
    (hσ : 0 ≤ σ) :
    ((((-0.2 : ℝ) : ℂ) * cexp (θ * I)) / ((t : ℂ) * (1 + σ * I))).re ≤
      -(n71_h_κ0 * (1 / ((t : ℂ) * (1 + σ * I))).re) := by
  have hp := Real.pi_gt_three
  obtain ⟨l1, l2, -, -⟩ := n71_h_args
  have e : (((-0.2 : ℝ) : ℂ) * cexp (θ * I)) / ((t : ℂ) * (1 + σ * I)) =
      ((-0.2 : ℝ) : ℂ) * (cexp (θ * I) * (1 / ((t : ℂ) * (1 + σ * I)))) := by ring
  rw [e, re_ofReal_mul, mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    V210.re_inv_tau ht, V211.SaddleData.im_inv_tau ht, n71_h_κ0_eq]
  have hc : Real.cos (2 * n71_h_aL) ≤ Real.cos θ :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hκ : 0 ≤ 1 / (t * (1 + σ ^ 2)) := by positivity
  nlinarith [mul_nonneg (mul_nonneg hσ hs) hκ, mul_le_mul_of_nonneg_right hc hκ]

lemma n71_h_arc_pt {c α : ℝ} (hc : c ^ 2 = 1) :
    V189.PhiIc (n71_b_M.u ((c : ℂ) * (((√0.4 : ℝ) : ℂ) * cexp ((α : ℝ) * I)))) - V211.A1 =
      ((-0.2 : ℝ) : ℂ) * cexp (((2 * α : ℝ) : ℂ) * I) := by
  set s := (c : ℂ) * (((√0.4 : ℝ) : ℂ) * cexp ((α : ℝ) * I))
  have hs2 : s ^ 2 = ((0.4 : ℝ) : ℂ) * cexp (((2 * α : ℝ) : ℂ) * I) := by
    simp only [s, mul_pow, ← ofReal_pow, hc, Real.sq_sqrt (show (0 : ℝ) ≤ 0.4 by norm_num),
      ← Complex.exp_nat_mul]
    push_cast; ring_nf
  have hn : ‖s‖ = √0.4 := by
    simp only [s, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have : |c| = 1 := by
      have := sq_abs c; rw [hc] at this
      nlinarith [abs_nonneg c, sq_nonneg (|c| - 1)]
    rw [this, one_mul]
  have hb : s ∈ Metric.ball (0 : ℂ) √(2 * 0.3855) := by
    rw [mem_ball_zero_iff, hn]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h := n71_b_M.eq s hb
  unfold n71_fi at h
  rw [hs2] at h
  push_cast at h ⊢
  linear_combination -h

/-- **Lemma P249 (b)** of v212: for `𝗌 = ±𝗌₁e^{iα}` with `0 ≤ α ≤ α^±` and `σ ≥ 0`:
`Re((Φ_i(u(𝗌)) − A₁)/τ) ≤ −κ₀ϰ`.

Scope: `Φ_i = V189.PhiIc`, `u = n71_b_M.u` (Lemma P248 (b), `ρ_G = 0.3855`), `𝗌₁ = 0.4^{1/2}`,
`α^±`, `κ₀` of part (a) (`n71_h_P249_a`), `τ = t(1 + iσ)`, `ϰ = Re(1/τ)`; every `σ ≥ 0` (the
text: `0 ≤ σ ≤ λ`).

[formalises: v212 Lemma P249 (b)] -/
theorem n71_h_P249_b :
    (∀ α t σ : ℝ, 0 ≤ α → α ≤ n71_h_aR → 0 < t → 0 ≤ σ →
      ((V189.PhiIc (n71_b_M.u (((√0.4 : ℝ) : ℂ) * cexp ((α : ℝ) * I))) - V211.A1) /
        ((t : ℂ) * (1 + σ * I))).re ≤ -(n71_h_κ0 * (1 / ((t : ℂ) * (1 + σ * I))).re)) ∧
    (∀ α t σ : ℝ, 0 ≤ α → α ≤ n71_h_aL → 0 < t → 0 ≤ σ →
      ((V189.PhiIc (n71_b_M.u (-(((√0.4 : ℝ) : ℂ) * cexp ((α : ℝ) * I)))) - V211.A1) /
        ((t : ℂ) * (1 + σ * I))).re ≤ -(n71_h_κ0 * (1 / ((t : ℂ) * (1 + σ * I))).re)) := by
  obtain ⟨l1, l2, r1, r2⟩ := n71_h_args
  refine ⟨fun α t σ h0 h1 ht hσ ↦ ?_, fun α t σ h0 h1 ht hσ ↦ ?_⟩
  · have e := n71_h_arc_pt (c := 1) (α := α) (by norm_num)
    rw [ofReal_one, one_mul] at e
    rw [e]
    exact n71_h_arc_key (by linarith) (by linarith) ht hσ
  · have e := n71_h_arc_pt (c := -1) (α := α) (by norm_num)
    rw [ofReal_neg, ofReal_one, neg_one_mul] at e
    rw [e]
    exact n71_h_arc_key (by linarith) (by linarith) ht hσ

/-- **Lemma P249 (c)** of v212: for real `x` outside `(x⁻, x⁺)` and `σ ≥ 0`:
`Re(Φ_i(x)/τ) ≤ Re(A₁/τ) − κ₀ϰ`.

Scope: `Φ_i = V189.PhiI` on the real line (as in Lemma P245 (e), `N48.n48_fP245_e`), `x^±`,
`κ₀ = (3/8)δ²` of part (a), `τ = t(1 + iσ)`, `ϰ = Re(1/τ)`; every `σ ≥ 0` (the text:
`0 ≤ σ ≤ λ`).

[formalises: v212 Lemma P249 (c)] -/
theorem n71_h_P249_c : ∀ x : ℝ, (x ≤ n71_h_xL ∨ n71_h_xR ≤ x) → ∀ t σ : ℝ, 0 < t → 0 ≤ σ →
    (V189.PhiI x / ((t : ℂ) * (1 + σ * I))).re ≤
      (V211.A1 / ((t : ℂ) * (1 + σ * I))).re -
        n71_h_κ0 * (1 / ((t : ℂ) * (1 + σ * I))).re := by
  intro x hx t σ ht hσ
  have hp := Real.pi_gt_d6
  obtain ⟨⟨a1, a2⟩, -⟩ := n71_h_xL_spec
  obtain ⟨⟨b1, b2⟩, -⟩ := n71_h_xR_spec
  have h := N48.n48_fP245_e.1 n71_h_xL n71_h_xR (by linarith) (by linarith) x hx t σ ht hσ
  have hδ := n71_h_δ_lt
  have hmin : min (n71_h_xR + π / 6) (-(π / 6) - n71_h_xL) = n71_h_δ := by
    have hd : n71_h_δ = -(π / 6) - n71_h_xL := rfl
    rw [min_eq_right (by linarith)]; exact hd.symm
  rw [hmin] at h
  rw [V210.re_inv_tau ht]
  unfold n71_h_κ0
  have hs : 0 < 1 + σ ^ 2 := by positivity
  have e : 3 / 8 * n71_h_δ ^ 2 * (1 / (t * (1 + σ ^ 2))) =
      (3 / 8 * n71_h_δ ^ 2 / (1 + σ ^ 2)) / t := by field_simp
  rw [e]
  have h2 : (V189.PhiI x / ((t : ℂ) * (1 + σ * I))).re ≤
      (t * (V211.A1 / ((t : ℂ) * (1 + σ * I))).re - 3 / 8 * n71_h_δ ^ 2 / (1 + σ ^ 2)) / t := by
    rw [le_div_iff₀ ht]; linarith
  rw [sub_div, mul_div_cancel_left₀ _ ht.ne'] at h2
  exact h2

/-- **Lemma P249** of v212 (parts (a), (b), (c)), with the scope notes of `n71_h_P249_a`,
`n71_h_P249_b`, `n71_h_P249_c` (enclosures coarser than the text's digits in (a); all `σ ≥ 0`).

[formalises: v212 Lemma P249 (a and b and c, x⁺ and α^± coarsely enclosed)] -/
theorem n71_h_P249 :
    ((∀ x : ℝ, -(π / 2) < x → x < 7 * π / 6 →
      (‖n71_fi x‖ = 0.2 ↔ x = n71_h_xL ∨ x = n71_h_xR)) ∧
    n71_h_xL < -(π / 6) ∧ -(π / 6) < n71_h_xR ∧
    (n71_h_xL : ℂ) ∈ n71_Gi ∧ (n71_h_xR : ℂ) ∈ n71_Gi ∧
    (-1.1709 ≤ n71_h_xL ∧ n71_h_xL ≤ -1.1707) ∧ (0.1236 ≤ n71_h_xR ∧ n71_h_xR ≤ 0.2075) ∧
    (π / 6 ≤ 2 * n71_h_aL ∧ 2 * n71_h_aL < π / 4 ∧ 0 < 2 * n71_h_aR ∧
      2 * n71_h_aR ≤ π / 6) ∧
    n71_b_sg n71_h_xR = ((√0.4 : ℝ) : ℂ) * cexp ((n71_h_aR : ℝ) * I) ∧
    n71_b_sg n71_h_xL = -(((√0.4 : ℝ) : ℂ) * cexp ((n71_h_aL : ℝ) * I)) ∧
    n71_h_δ < n71_h_xR - -(π / 6) ∧ (0.6472 ≤ n71_h_δ ∧ n71_h_δ ≤ 0.6473) ∧
    n71_h_κ0 = 0.2 * Real.cos (2 * n71_h_aL) ∧ (0.157075 ≤ n71_h_κ0 ∧ n71_h_κ0 ≤ 0.157126)) ∧
    ((∀ α t σ : ℝ, 0 ≤ α → α ≤ n71_h_aR → 0 < t → 0 ≤ σ →
      ((V189.PhiIc (n71_b_M.u (((√0.4 : ℝ) : ℂ) * cexp ((α : ℝ) * I))) - V211.A1) /
        ((t : ℂ) * (1 + σ * I))).re ≤ -(n71_h_κ0 * (1 / ((t : ℂ) * (1 + σ * I))).re)) ∧
    (∀ α t σ : ℝ, 0 ≤ α → α ≤ n71_h_aL → 0 < t → 0 ≤ σ →
      ((V189.PhiIc (n71_b_M.u (-(((√0.4 : ℝ) : ℂ) * cexp ((α : ℝ) * I)))) - V211.A1) /
        ((t : ℂ) * (1 + σ * I))).re ≤ -(n71_h_κ0 * (1 / ((t : ℂ) * (1 + σ * I))).re))) ∧
    (∀ x : ℝ, (x ≤ n71_h_xL ∨ n71_h_xR ≤ x) → ∀ t σ : ℝ, 0 < t → 0 ≤ σ →
      (V189.PhiI x / ((t : ℂ) * (1 + σ * I))).re ≤
        (V211.A1 / ((t : ℂ) * (1 + σ * I))).re -
          n71_h_κ0 * (1 / ((t : ℂ) * (1 + σ * I))).re) :=
  ⟨n71_h_P249_a, n71_h_P249_b, n71_h_P249_c⟩

end MockTheta.N71
