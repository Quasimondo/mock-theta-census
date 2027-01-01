module

public import MockTheta.Dilog
public import MockTheta.N60BLemmaP34
public import QSeries.Analytic.DecreasingLaplaceMax
public import MockTheta.N73BCorJ
public import MockTheta.N6C101
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# The three dilogarithm densities of v71 Lemma P34 and their maxima

The densities `g₁(s) = −log(1 − e^{−s})` and `g₃(s) = log(1 + e^{−s})` (and `g₂ = 2g₁`) satisfy
the hypotheses of Lemma P34 (`n60_lemmaP34`), with antiderivatives `−Li₂(e^{−s})` and
`Li₂(−e^{−s})`. With the classical values `Li₂(½) = π²/12 − ½log²2`,
`Li₂(ϕ²) = π²/15 − log²ϕ`, `Li₂(−ϕ) = −π²/15 + ½log²ϕ` (`ϕ = 1/φ`, from Landen, duplication and
`Li₂(ϕ) = π²/10 − log²ϕ`, `MockTheta.V189`) the maxima of `Φ` are:

* (i) `g₁`, `a = ½`, `β = 2`: `Φ* = π²/20` at `ξ* = log φ`;
* (ii) `2g₁`, `a = 2`, `β = 2`: `Φ* = π²/12` at `ξ* = ½log 2`;
* (iii) `g₃`, `a = 1`, `β = 2`: `Φ* = π²/120` at `ξ* = ½log φ`.
-/

@[expose] public section

open Real Set Filter Topology QSeries.Analytic
open MockTheta.V189

noncomputable section

namespace MockTheta.N73

/-! ### Values of the dilogarithm -/

lemma n73b_t62d_Li2_half : Li2R (1 / 2) = π ^ 2 / 12 - (log 2) ^ 2 / 2 := by
  have h := Li2R_reflection (x := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv] at h
  linarith

lemma n73b_t62d_Li2_neg_one : Li2R (-1) = -(π ^ 2 / 12) := by
  have h := Li2R_dup (x := 1) (by norm_num)
  rw [one_pow, Li2R_one] at h
  linarith

lemma n73b_t62d_gold : goldenRatio⁻¹ ^ 2 + goldenRatio⁻¹ = 1 := by
  have hφ0 : goldenRatio ≠ 0 := goldenRatio_pos.ne'
  have hsq : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  generalize goldenRatio = φ at *
  field_simp
  linear_combination -hsq

lemma n73b_t62d_Li2_gold_sq :
    Li2R (goldenRatio⁻¹ ^ 2) = π ^ 2 / 15 - (log goldenRatio) ^ 2 := by
  have hφ : 1 < goldenRatio := one_lt_goldenRatio
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  have hg := n73b_t62d_gold
  have hi0 : 0 < goldenRatio⁻¹ := inv_pos.2 hφ0
  have hi1 : goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ
  have hL := Li2R_landen (y := -goldenRatio⁻¹) (by linarith) (by linarith)
  have hsq : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  have e1 : -goldenRatio⁻¹ / (-goldenRatio⁻¹ - 1) = goldenRatio⁻¹ ^ 2 := by
    have h1 : -goldenRatio⁻¹ - 1 ≠ 0 := by linarith
    rw [div_eq_iff h1]
    generalize goldenRatio = φ at *
    field_simp
    linear_combination -hsq
  have e2 : 1 - -goldenRatio⁻¹ = goldenRatio := by
    clear hL
    generalize goldenRatio = φ at *
    field_simp
    linear_combination -hsq
  rw [e1, e2] at hL
  have hD := Li2R_dup (x := goldenRatio⁻¹) (by rw [abs_of_pos hi0]; exact hi1.le)
  have hG := Li2R_inv_gold
  linarith

lemma n73b_t62d_Li2_neg_gold :
    Li2R (-goldenRatio⁻¹) = -(π ^ 2 / 15) + (log goldenRatio) ^ 2 / 2 := by
  have hi0 : 0 < goldenRatio⁻¹ := inv_pos.2 goldenRatio_pos
  have hi1 : goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio
  have hD := Li2R_dup (x := goldenRatio⁻¹) (by rw [abs_of_pos hi0]; exact hi1.le)
  rw [n73b_t62d_Li2_gold_sq, Li2R_inv_gold] at hD
  linarith

/-! ### The densities -/

/-- `g₁(s) = −log(1 − e^{−s})`. -/
def n73b_t62d_g1 (s : ℝ) : ℝ := -log (1 - exp (-s))

/-- `g₂(s) = −2log(1 − e^{−s})`. -/
def n73b_t62d_g2 (s : ℝ) : ℝ := 2 * n73b_t62d_g1 s

/-- `g₃(s) = log(1 + e^{−s})`. -/
def n73b_t62d_g3 (s : ℝ) : ℝ := log (1 + exp (-s))

/-- The antiderivative `−Li₂(e^{−s})` of `g₁`. -/
def n73b_t62d_F1 (s : ℝ) : ℝ := -Li2R (exp (-s))

/-- The antiderivative `−2Li₂(e^{−s})` of `g₂`. -/
def n73b_t62d_F2 (s : ℝ) : ℝ := 2 * n73b_t62d_F1 s

/-- The antiderivative `Li₂(−e^{−s})` of `g₃`. -/
def n73b_t62d_F3 (s : ℝ) : ℝ := Li2R (-exp (-s))

lemma n73b_t62d_exp_lt {s : ℝ} (hs : 0 < s) : exp (-s) < 1 := by
  calc exp (-s) < exp 0 := exp_lt_exp.2 (by linarith)
    _ = 1 := exp_zero

lemma n73b_t62d_abs_exp {s : ℝ} (hs : 0 < s) : |exp (-s)| < 1 := by
  rw [abs_of_pos (exp_pos _)]; exact n73b_t62d_exp_lt hs

lemma n73b_t62d_F1_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt n73b_t62d_F1 (n73b_t62d_g1 s) s := by
  have h := (hasDerivAt_Li2R (n73b_t62d_abs_exp hs)).comp s ((hasDerivAt_neg s).exp)
  have hm := mul_Li2d (n73b_t62d_abs_exp hs)
  exact h.neg.congr_deriv (by rw [n73b_t62d_g1]; linear_combination hm)

lemma n73b_t62d_F3_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt n73b_t62d_F3 (n73b_t62d_g3 s) s := by
  have ha : |-exp (-s)| < 1 := by rw [abs_neg]; exact n73b_t62d_abs_exp hs
  have h := (hasDerivAt_Li2R ha).comp s ((hasDerivAt_neg s).exp.neg)
  have hm := mul_Li2d ha
  rw [sub_neg_eq_add] at hm
  exact h.congr_deriv (by rw [n73b_t62d_g3]; linear_combination -hm)

lemma n73b_t62d_F2_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt n73b_t62d_F2 (n73b_t62d_g2 s) s :=
  (n73b_t62d_F1_deriv hs).const_mul 2

lemma n73b_t62d_mem {s : ℝ} (hs : 0 ≤ s) : exp (-s) ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith [exp_pos (-s)], by rw [exp_le_one_iff]; linarith⟩

lemma n73b_t62d_F1_cont : ContinuousOn n73b_t62d_F1 (Ici 0) :=
  (continuousOn_Li2R.comp (by fun_prop) fun _ hs ↦ n73b_t62d_mem hs).neg

lemma n73b_t62d_F2_cont : ContinuousOn n73b_t62d_F2 (Ici 0) :=
  n73b_t62d_F1_cont.const_smul (2 : ℝ)

lemma n73b_t62d_F3_cont : ContinuousOn n73b_t62d_F3 (Ici 0) :=
  continuousOn_Li2R.comp (by fun_prop) fun s hs ↦
    ⟨by linarith [(n73b_t62d_mem hs).2], by linarith [exp_pos (-s)]⟩

lemma n73b_t62d_tendsto_exp : Tendsto (fun s : ℝ ↦ exp (-s)) atTop (𝓝[Icc (-1) 1] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_exp_neg_atTop_nhds_zero,
    eventually_atTop.2 ⟨0, fun _ hs ↦ n73b_t62d_mem hs⟩⟩

lemma n73b_t62d_Li2_cont0 : ContinuousWithinAt Li2R (Icc (-1) 1) 0 :=
  continuousOn_Li2R 0 ⟨by norm_num, by norm_num⟩

lemma n73b_t62d_F1_tendsto : Tendsto n73b_t62d_F1 atTop (𝓝 0) := by
  have h := (n73b_t62d_Li2_cont0.tendsto.comp n73b_t62d_tendsto_exp).neg
  rw [Li2R_zero, neg_zero] at h
  exact h

lemma n73b_t62d_F3_tendsto : Tendsto n73b_t62d_F3 atTop (𝓝 0) := by
  have h2 : Tendsto (fun s : ℝ ↦ -exp (-s)) atTop (𝓝[Icc (-1) 1] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_exp_neg_atTop_nhds_zero.neg,
      eventually_atTop.2 ⟨0, fun s hs ↦
        ⟨by linarith [(n73b_t62d_mem hs).2], by linarith [exp_pos (-s)]⟩⟩⟩
  have h := n73b_t62d_Li2_cont0.tendsto.comp h2
  rw [Li2R_zero] at h
  exact h

lemma n73b_t62d_g1_pos {s : ℝ} (hs : 0 < s) : 0 < n73b_t62d_g1 s := by
  rw [n73b_t62d_g1, neg_pos]
  exact log_neg (by linarith [n73b_t62d_exp_lt hs]) (by linarith [exp_pos (-s)])

lemma n73b_t62d_g3_pos (s : ℝ) : 0 < n73b_t62d_g3 s :=
  log_pos (by linarith [exp_pos (-s)])

lemma n73b_t62d_g1_anti : AntitoneOn n73b_t62d_g1 (Ioi 0) := by
  intro x hx y hy hxy
  simp only [n73b_t62d_g1, neg_le_neg_iff]
  refine log_le_log (by linarith [n73b_t62d_exp_lt (mem_Ioi.1 hx)]) ?_
  linarith [exp_le_exp.2 (neg_le_neg hxy)]

lemma n73b_t62d_g3_anti : AntitoneOn n73b_t62d_g3 (Ioi 0) := by
  intro x _ y _ hxy
  simp only [n73b_t62d_g3]
  exact log_le_log (by linarith [exp_pos (-y)]) (by linarith [exp_le_exp.2 (neg_le_neg hxy)])

/-! ### The hypotheses of Lemma P34 -/

lemma n73b_t62d_g1_int : MeasureTheory.IntegrableOn n73b_t62d_g1 (Ioi 0) :=
  lapG_integrableOn_of_deriv (n73b_t62d_F1_cont 0 self_mem_Ici) (fun _ hs ↦ n73b_t62d_F1_deriv hs)
    (fun _ hs ↦ (n73b_t62d_g1_pos hs).le) n73b_t62d_F1_tendsto

lemma n73b_t62d_g3_int : MeasureTheory.IntegrableOn n73b_t62d_g3 (Ioi 0) :=
  lapG_integrableOn_of_deriv (n73b_t62d_F3_cont 0 self_mem_Ici) (fun _ hs ↦ n73b_t62d_F3_deriv hs)
    (fun s _ ↦ (n73b_t62d_g3_pos s).le) n73b_t62d_F3_tendsto

lemma n73b_t62d_g2_int : MeasureTheory.IntegrableOn n73b_t62d_g2 (Ioi 0) :=
  n73b_t62d_g1_int.const_mul 2

lemma n73b_t62d_g2_pos {s : ℝ} (hs : 0 < s) : 0 < n73b_t62d_g2 s :=
  mul_pos two_pos (n73b_t62d_g1_pos hs)

lemma n73b_t62d_g2_anti : AntitoneOn n73b_t62d_g2 (Ioi 0) := fun _ hx _ hy hxy ↦
  mul_le_mul_of_nonneg_left (n73b_t62d_g1_anti hx hy hxy) two_pos.le

lemma n73b_t62d_g1_log {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    n73b_t62d_g1 s ≤ 1 * (1 + log (1 / s)) := by
  have h1 : 1 + s ≤ exp s := by linarith [add_one_le_exp s]
  have he : exp (-s) ≤ 1 / (1 + s) := by
    rw [exp_neg, one_div]; exact inv_anti₀ (by linarith) h1
  have h2 : s / 2 ≤ 1 - exp (-s) := by
    have : s / 2 ≤ 1 - 1 / (1 + s) := by
      rw [show 1 - 1 / (1 + s) = s / (1 + s) by field_simp; ring]
      exact div_le_div_of_nonneg_left hs.le (by linarith) (by linarith)
    linarith
  rw [n73b_t62d_g1, one_mul, one_div, log_inv]
  have h3 := log_le_log (by positivity) h2
  rw [log_div hs.ne' two_ne_zero] at h3
  linarith [log_two_lt_d9]

lemma n73b_t62d_g2_log {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    n73b_t62d_g2 s ≤ 2 * (1 + log (1 / s)) := by
  have := n73b_t62d_g1_log hs hs1
  rw [n73b_t62d_g2]; linarith

lemma n73b_t62d_g3_log {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    n73b_t62d_g3 s ≤ 1 * (1 + log (1 / s)) := by
  have h1 : n73b_t62d_g3 s ≤ log 2 :=
    log_le_log (by linarith [exp_pos (-s)]) (by linarith [n73b_t62d_exp_lt hs])
  have h2 : 0 ≤ log (1 / s) := log_nonneg (by rw [le_div_iff₀ hs]; linarith)
  linarith [log_two_lt_d9]

/-! ### The maxima -/

lemma n73b_t62d_exp_log_inv {x : ℝ} (hx : 0 < x) (k : ℕ) : exp (-(k * log x)) = x⁻¹ ^ k := by
  rw [exp_neg, ← log_pow, exp_log (pow_pos hx k), inv_pow]

/-- Case (i): `g₁`, `a = ½`, `β = 2`; `ξ* = log φ`, `Φ* = π²/20`. -/
lemma n73b_t62d_max1 :
    (∀ ξ, 0 ≤ ξ → lapPhi n73b_t62d_g1 (1 / 2) 2 ξ ≤ lapPhi n73b_t62d_g1 (1 / 2) 2 (log goldenRatio))
      ∧ lapPhi n73b_t62d_g1 (1 / 2) 2 (log goldenRatio) = π ^ 2 / 20 := by
  have hφ := one_lt_goldenRatio
  have hl : 0 < log goldenRatio := log_pos hφ
  have he : exp (-(2 * log goldenRatio)) = goldenRatio⁻¹ ^ 2 := by
    have := n73b_t62d_exp_log_inv goldenRatio_pos 2; push_cast at this; exact this
  have hg := n73b_t62d_gold
  refine ⟨lapPhi_le_of_root (by norm_num) two_pos n73b_t62d_g1_int n73b_t62d_F1_cont
    (fun _ hs ↦ n73b_t62d_F1_deriv hs) n73b_t62d_g1_anti hl ?_, ?_⟩
  · rw [n73b_t62d_g1, he, show 1 - goldenRatio⁻¹ ^ 2 = goldenRatio⁻¹ by linarith, log_inv]
    ring
  · rw [lapPhi, lapG_eq_of_deriv n73b_t62d_g1_int n73b_t62d_F1_cont
      (fun _ hs ↦ n73b_t62d_F1_deriv hs) (by positivity), n73b_t62d_F1, n73b_t62d_F1, he,
      neg_zero, exp_zero, Li2R_one, n73b_t62d_Li2_gold_sq]
    ring

/-- Case (ii): `g₂`, `a = 2`, `β = 2`; `ξ* = ½log 2`, `Φ* = π²/12`. -/
lemma n73b_t62d_max2 :
    (∀ ξ, 0 ≤ ξ → lapPhi n73b_t62d_g2 2 2 ξ ≤ lapPhi n73b_t62d_g2 2 2 (log 2 / 2)) ∧
      lapPhi n73b_t62d_g2 2 2 (log 2 / 2) = π ^ 2 / 12 := by
  have hl : 0 < log 2 := log_pos one_lt_two
  have he : exp (-(2 * (log 2 / 2))) = 1 / 2 := by
    rw [show 2 * (log 2 / 2) = 1 * log 2 by ring]
    have := n73b_t62d_exp_log_inv two_pos 1; push_cast at this; rw [this]; norm_num
  refine ⟨lapPhi_le_of_root two_pos two_pos n73b_t62d_g2_int n73b_t62d_F2_cont
    (fun _ hs ↦ n73b_t62d_F2_deriv hs) n73b_t62d_g2_anti (by positivity) ?_, ?_⟩
  · rw [n73b_t62d_g2, n73b_t62d_g1, he, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, log_inv]
    ring
  · rw [lapPhi, lapG_eq_of_deriv n73b_t62d_g2_int n73b_t62d_F2_cont
      (fun _ hs ↦ n73b_t62d_F2_deriv hs) (by positivity), n73b_t62d_F2, n73b_t62d_F2,
      n73b_t62d_F1, n73b_t62d_F1, he, neg_zero, exp_zero, Li2R_one, n73b_t62d_Li2_half]
    ring

/-- Case (iii): `g₃`, `a = 1`, `β = 2`; `ξ* = ½log φ`, `Φ* = π²/120`. -/
lemma n73b_t62d_max3 :
    (∀ ξ, 0 ≤ ξ → lapPhi n73b_t62d_g3 1 2 ξ ≤ lapPhi n73b_t62d_g3 1 2 (log goldenRatio / 2)) ∧
      lapPhi n73b_t62d_g3 1 2 (log goldenRatio / 2) = π ^ 2 / 120 := by
  have hφ := one_lt_goldenRatio
  have hl : 0 < log goldenRatio := log_pos hφ
  have he : exp (-(2 * (log goldenRatio / 2))) = goldenRatio⁻¹ := by
    rw [show 2 * (log goldenRatio / 2) = 1 * log goldenRatio by ring]
    have := n73b_t62d_exp_log_inv goldenRatio_pos 1; push_cast at this; rw [this, pow_one]
  have hg := n73b_t62d_gold
  have h1 : 1 + goldenRatio⁻¹ = goldenRatio := by
    have hsq : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
    have hφ0 : goldenRatio ≠ 0 := goldenRatio_pos.ne'
    clear hg
    generalize goldenRatio = φ at *
    field_simp
    linear_combination -hsq
  refine ⟨lapPhi_le_of_root one_pos two_pos n73b_t62d_g3_int n73b_t62d_F3_cont
    (fun _ hs ↦ n73b_t62d_F3_deriv hs) n73b_t62d_g3_anti (by positivity) ?_, ?_⟩
  · rw [n73b_t62d_g3, he, h1]
    ring
  · rw [lapPhi, lapG_eq_of_deriv n73b_t62d_g3_int n73b_t62d_F3_cont
      (fun _ hs ↦ n73b_t62d_F3_deriv hs) (by positivity), n73b_t62d_F3, n73b_t62d_F3, he,
      neg_zero, exp_zero, n73b_t62d_Li2_neg_one, n73b_t62d_Li2_neg_gold]
    ring

/-! ### The sums of Theorem 62 (d), (e) -/

lemma n73b_t62d_fac (ε : ℝ) (k : ℕ) :
    exp (-ε) * (exp (-ε) ^ 2) ^ k = exp (-((1 + k * 2) * ε)) := by
  rw [← pow_mul, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring

lemma n73b_t62d_powe (ε : ℝ) (j : ℕ) {x : ℝ} (h : x = j * ε) : exp (-ε) ^ j = exp (-x) := by
  rw [← exp_nat_mul, h]; ring_nf

lemma n73b_t62d_om_real {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    lapT n73b_t62d_g2 2 2 1 2 1 ε n = exp (-ε) ^ (2 * n * (n + 1)) /
      (∏ k ∈ Finset.range (n + 1), (1 - exp (-ε) * (exp (-ε) ^ 2) ^ k)) ^ 2 := by
  have hk : ∀ k ∈ Finset.range (n + 1), exp (n73b_t62d_g2 ((1 + k * 2) * ε)) =
      ((1 - exp (-ε) * (exp (-ε) ^ 2) ^ k) ^ 2)⁻¹ := by
    intro k _
    have hy : 0 < 1 - exp (-((1 + k * 2) * ε)) := by
      linarith [n73b_t62d_exp_lt (by positivity : 0 < (1 + k * 2) * ε)]
    rw [n73b_t62d_fac, n73b_t62d_g2, n73b_t62d_g1,
      show 2 * -log (1 - exp (-((1 + k * 2) * ε))) =
        -log ((1 - exp (-((1 + k * 2) * ε))) ^ 2) by rw [log_pow]; push_cast; ring,
      exp_neg, exp_log (by positivity)]
  rw [lapT, exp_add, exp_sum, Finset.prod_congr rfl hk, Finset.prod_inv_distrib,
    Finset.prod_pow, n73b_t62d_powe ε (2 * n * (n + 1)) (x := 2 * ε * n ^ 2 + 2 * ε * n)
      (by push_cast; ring), div_eq_mul_inv]
  congr 2; ring

lemma n73b_t62d_om_term {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (exp (-ε) : ℂ) ^ (2 * n * (n + 1)) / qPochhammer (exp (-ε) : ℂ) ((exp (-ε) : ℂ) ^ 2) (n + 1) ^ 2
      = (lapT n73b_t62d_g2 2 2 1 2 1 ε n : ℂ) := by
  rw [n73b_t62d_om_real hε, qPochhammer]
  push_cast
  rfl

lemma n73b_t62d_phi_real {ε : ℝ} (_hε : 0 < ε) (n : ℕ) (b : ℝ) :
    lapT n73b_t62d_g3 1 b 1 2 0 ε n = exp (-(ε * n ^ 2 + b * ε * n)) *
      ∏ k ∈ Finset.range n, (1 + exp (-ε) * (exp (-ε) ^ 2) ^ k) := by
  rw [lapT, exp_add, add_zero, exp_sum]
  congr 1
  · congr 1; ring
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [n73b_t62d_fac, n73b_t62d_g3, exp_log (by positivity)]

lemma n73b_t62d_phi0_term {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (exp (-ε) : ℂ) ^ (n ^ 2) * qPochhammer (-(exp (-ε) : ℂ)) ((exp (-ε) : ℂ) ^ 2) n =
      (lapT n73b_t62d_g3 1 0 1 2 0 ε n : ℂ) := by
  rw [n73b_t62d_phi_real hε n 0,
    ← n73b_t62d_powe ε (n ^ 2) (x := ε * n ^ 2 + 0 * ε * n) (by push_cast; ring), qPochhammer]
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_; ring

lemma n73b_t62d_phi1_term {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (exp (-ε) : ℂ) ^ ((n + 1) ^ 2) * qPochhammer (-(exp (-ε) : ℂ)) ((exp (-ε) : ℂ) ^ 2) n =
      (exp (-ε) * lapT n73b_t62d_g3 1 2 1 2 0 ε n : ℝ) := by
  rw [n73b_t62d_phi_real hε n 2,
    ← n73b_t62d_powe ε (n ^ 2 + 2 * n) (x := ε * n ^ 2 + 2 * ε * n) (by push_cast; ring),
    ← mul_assoc, ← pow_succ', qPochhammer]
  push_cast
  congr 1
  · congr 1; ring
  · refine Finset.prod_congr rfl fun k _ ↦ ?_; ring

/-- Lemma P34 with a known maximiser: the bounds with `Φ* = Φs`. -/
lemma n73b_t62d_P34 {g : ℝ → ℝ} {C₀ a b α β ξs Φs : ℝ} {m : ℕ}
    (hpos : ∀ s, 0 < s → 0 < g s) (hanti : AntitoneOn g (Ioi 0))
    (hint : MeasureTheory.IntegrableOn g (Ioi 0))
    (hlog : ∀ s, 0 < s → s ≤ 1 → g s ≤ C₀ * (1 + log (1 / s)))
    (ha : 0 < a) (hα : 0 < α) (hαβ : α ≤ β) (hm : m ≤ 1) (hξs : 0 ≤ ξs)
    (hmax : ∀ ξ, 0 ≤ ξ → lapPhi g a β ξ ≤ lapPhi g a β ξs) (hval : lapPhi g a β ξs = Φs)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      Summable (lapT g a b α β m ε) ∧
      c * ε ^ κ * exp (Φs / ε) ≤ ∑' n, lapT g a b α β m ε n ∧
      ∑' n, lapT g a b α β m ε n ≤ C * ε ^ (-κ) * exp (Φs / ε) := by
  obtain ⟨c, hc, C, hC, κ, hκ, h⟩ :=
    (MockTheta.N60.n60_lemmaP34 (b := b) hpos hanti hint hlog ha hα hαβ hm).2 ξs hξs hmax ε₀ hε₀
  refine ⟨c, hc, C, hC, κ, hκ, fun ε hε hεε ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h ε hε hεε
  rw [hval] at h2 h4
  exact ⟨h1, h2.trans h3, h4⟩

/-- **Theorem 62 (d), first part** of v71: `c·ε^κ·e^{π²/(12ε)} ≤ ω(e^{−ε}) ≤ C·ε^{−κ}·e^{π²/(12ε)}`
for `0 < ε ≤ ε₀`.

Scope: for every `ε₀ > 0` there are `c, C, κ > 0`; `ω = n73b_om`, whose value at `e^{−ε}` is the
real number `w`. Proof as in the text: the terms are those of Lemma P34, case (ii)
(`g = −2log(1 − e^{−s})`, `a = b = 2`, `α = 1`, `β = 2`, `m = 1`), and `Φ* = π²/12` at
`ξ* = ½log 2` (`n73b_t62d_max2`, from `Li₂(½) = π²/12 − ½log²2`).
[formalises: v71 Theorem 62 (first part of d)] -/
theorem n73b_theorem62_d1 {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ w : ℝ, n73b_om (exp (-ε) : ℂ) = w ∧ c * ε ^ κ * exp (π ^ 2 / (12 * ε)) ≤ w ∧
        w ≤ C * ε ^ (-κ) * exp (π ^ 2 / (12 * ε)) := by
  obtain ⟨c, hc, C, hC, κ, hκ, h⟩ := n73b_t62d_P34 (b := 2) (α := 1) (m := 1)
    (fun _ hs ↦ n73b_t62d_g2_pos hs) n73b_t62d_g2_anti n73b_t62d_g2_int
    (fun _ hs hs1 ↦ n73b_t62d_g2_log hs hs1) two_pos one_pos one_le_two le_rfl
    (by positivity : (0 : ℝ) ≤ log 2 / 2) n73b_t62d_max2.1 n73b_t62d_max2.2 hε₀
  refine ⟨c, hc, C, hC, κ, hκ, fun ε hε hεε ↦ ?_⟩
  obtain ⟨_, h2, h3⟩ := h ε hε hεε
  rw [div_div] at h2 h3
  refine ⟨_, ?_, h2, h3⟩
  rw [n73b_om, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ n73b_t62d_om_term hε n

/-- **Theorem 62 (e)** of v71: `φ₀(e^{−ε})` and `φ₁(e^{−ε})` lie between `c·ε^κ·e^{π²/(120ε)}` and
`C·ε^{−κ}·e^{π²/(120ε)}` for `0 < ε ≤ ε₀`.

Scope: for every `ε₀ > 0` there are such constants (one set for `φ₀`, one for `φ₁`);
`φ₀ = n6_c101_phi0`, `φ₁ = n6_c101_phi1`, with real values `x`, `y`. Proof as in the text: the
terms of `φ₀` are those of Lemma P34, case (iii) (`g = log(1 + e^{−s})`, `a = 1`, `b = 0`,
`α = 1`, `β = 2`, `m = 0`), those of `φ₁/r` have `b = 2`, and `Φ* = π²/120` at `ξ* = ½log φ`
(`n73b_t62d_max3`, from `Li₂(−ϕ) = −π²/15 + ½log²ϕ`).
[formalises: v71 Theorem 62 (e)] -/
theorem n73b_theorem62_e {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    (∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ x : ℝ, MockTheta.N6.n6_c101_phi0 (exp (-ε) : ℂ) = x ∧
        c * ε ^ κ * exp (π ^ 2 / (120 * ε)) ≤ x ∧ x ≤ C * ε ^ (-κ) * exp (π ^ 2 / (120 * ε))) ∧
    (∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ y : ℝ, MockTheta.N6.n6_c101_phi1 (exp (-ε) : ℂ) = y ∧
        c * ε ^ κ * exp (π ^ 2 / (120 * ε)) ≤ y ∧ y ≤ C * ε ^ (-κ) * exp (π ^ 2 / (120 * ε))) := by
  have hξ : (0 : ℝ) ≤ log goldenRatio / 2 := by
    have := log_pos one_lt_goldenRatio; positivity
  constructor
  · obtain ⟨c, hc, C, hC, κ, hκ, h⟩ := n73b_t62d_P34 (b := 0) (α := 1) (m := 0)
      (fun s _ ↦ n73b_t62d_g3_pos s) n73b_t62d_g3_anti n73b_t62d_g3_int
      (fun _ hs hs1 ↦ n73b_t62d_g3_log hs hs1) one_pos one_pos one_le_two zero_le_one
      hξ n73b_t62d_max3.1 n73b_t62d_max3.2 hε₀
    refine ⟨c, hc, C, hC, κ, hκ, fun ε hε hεε ↦ ?_⟩
    obtain ⟨_, h2, h3⟩ := h ε hε hεε
    rw [div_div] at h2 h3
    refine ⟨_, ?_, h2, h3⟩
    rw [MockTheta.N6.n6_c101_phi0, Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ n73b_t62d_phi0_term hε n
  · obtain ⟨c, hc, C, hC, κ, hκ, h⟩ := n73b_t62d_P34 (b := 2) (α := 1) (m := 0)
      (fun s _ ↦ n73b_t62d_g3_pos s) n73b_t62d_g3_anti n73b_t62d_g3_int
      (fun _ hs hs1 ↦ n73b_t62d_g3_log hs hs1) one_pos one_pos one_le_two zero_le_one
      hξ n73b_t62d_max3.1 n73b_t62d_max3.2 hε₀
    refine ⟨exp (-ε₀) * c, by positivity, C, hC, κ, hκ, fun ε hε hεε ↦ ?_⟩
    obtain ⟨hs, h2, h3⟩ := h ε hε hεε
    rw [div_div] at h2 h3
    have he1 : exp (-ε₀) ≤ exp (-ε) := exp_le_exp.2 (by linarith)
    have he2 : exp (-ε) ≤ 1 := by rw [exp_le_one_iff]; linarith
    have hS : 0 ≤ ∑' n, lapT n73b_t62d_g3 1 2 1 2 0 ε n :=
      tsum_nonneg fun n ↦ (exp_pos _).le
    refine ⟨exp (-ε) * ∑' n, lapT n73b_t62d_g3 1 2 1 2 0 ε n, ?_, ?_, ?_⟩
    · rw [MockTheta.N6.n6_c101_phi1, Complex.ofReal_mul, Complex.ofReal_tsum, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [n73b_t62d_phi1_term hε n]; push_cast; ring
    · rw [mul_assoc, mul_assoc]
      exact mul_le_mul he1 (by rw [← mul_assoc]; exact h2) (by positivity) (exp_pos _).le
    · calc exp (-ε) * ∑' n, lapT n73b_t62d_g3 1 2 1 2 0 ε n
          ≤ 1 * ∑' n, lapT n73b_t62d_g3 1 2 1 2 0 ε n := mul_le_mul_of_nonneg_right he2 hS
        _ ≤ _ := by rw [one_mul]; exact h3

end MockTheta.N73
