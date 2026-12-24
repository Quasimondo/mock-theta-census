module

public import MockTheta.N65ATheorem55
import Mathlib.Tactic

/-!
# v68 Theorem 55 (c): `y_{λ,σ}` at the cusp `1`

For `τ = 1 − 1/w`, `s = e^{πiw}`, `Y = Im w`:
`|y_{λ,σ}(τ)| = 2·8^{−δ}·2^{−12λ}·|w|^{1/2}·e^{πeY}·|G(s)|` with `e = δ − ¼ + 2λ` and `G`
holomorphic in the unit disc, even, `G(0) = 1`, so `|G(s) − 1| ≤ C·e^{−2πY}` for `Y ≥ 1`
(`n65a_theorem55_c`).
-/

@[expose] public section

open Complex QSeries.Modular Set Metric Filter Topology
open scoped Real UpperHalfPlane

noncomputable section

namespace MockTheta.N65

/-- `(−q; q)_∞`. -/
def n65a_P2 (q : ℂ) : ℂ := qPochhammerInf (-q) q

lemma n65a_differentiableOn_P2 : DifferentiableOn ℂ n65a_P2 (ball 0 1) := fun q hq ↦
  (n65a_differentiableAt_poch (a := fun q ↦ -q) (q := id) (by fun_prop) differentiableAt_id
    (by simpa using hq)).differentiableWithinAt

lemma n65a_P2_ne_zero {q : ℂ} (hq : q ∈ ball (0 : ℂ) 1) : n65a_P2 q ≠ 0 := by
  have hq' : ‖q‖ < 1 := by simpa using hq
  refine QSeries.Analytic.qPochhammerInf_ne_zero (-q) hq' fun i h ↦ ?_
  have : ‖-q * q ^ i‖ < 1 := by
    rw [norm_mul, norm_neg, norm_pow]
    calc ‖q‖ * ‖q‖ ^ i ≤ ‖q‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hq'.le
      _ < 1 := by simpa using hq'
  rw [h, norm_one] at this; exact lt_irrefl _ this

lemma n65a_P2_zero : n65a_P2 0 = 1 := by
  rw [n65a_P2, neg_zero]; exact QSeries.Analytic.qPochhammerInf_zero_eq_one (by simp)

lemma n65a_exists_L2 : ∃ Λ : ℂ → ℂ, Λ 0 = 0 ∧ DifferentiableOn ℂ Λ (ball 0 1) ∧
    ∀ z ∈ ball (0 : ℂ) 1, cexp (Λ z) = n65a_P2 z :=
  QSeries.Analytic.exists_log_of_ne_zero n65a_differentiableOn_P2 (fun _ hz ↦ n65a_P2_ne_zero hz)
    n65a_P2_zero one_pos

/-- The holomorphic logarithm of `(−q; q)_∞` on the unit disc, `0` at `q = 0`. -/
def n65a_L2 : ℂ → ℂ := Classical.choose n65a_exists_L2

lemma n65a_L2_zero : n65a_L2 0 = 0 := (Classical.choose_spec n65a_exists_L2).1

lemma n65a_differentiableOn_L2 : DifferentiableOn ℂ n65a_L2 (ball 0 1) :=
  (Classical.choose_spec n65a_exists_L2).2.1

lemma n65a_exp_L2 {q : ℂ} (hq : q ∈ ball (0 : ℂ) 1) : cexp (n65a_L2 q) = n65a_P2 q :=
  (Classical.choose_spec n65a_exists_L2).2.2 q hq

/-- `H(s) = [(−s; s²)⁸_∞ + (s; s²)⁸_∞]/(2(−s²; s²)⁸_∞)`. -/
def n65a_H (s : ℂ) : ℂ :=
  (qPochhammerInf (-s) (s ^ 2) ^ 8 + qPochhammerInf s (s ^ 2) ^ 8) / (2 * n65a_P2 (s ^ 2) ^ 8)

/-- `G(s) = (s²; s²)_∞(−s²; s²)²_∞·H(s)^δ·(−s²; s²)^{−24λ}_∞`. -/
def n65a_G (l : ℝ) (δ : ℕ) (s : ℂ) : ℂ :=
  qPochhammerInf (s ^ 2) (s ^ 2) * n65a_P2 (s ^ 2) ^ 2 * n65a_H s ^ δ *
    cexp (((-24 * l : ℝ) : ℂ) * n65a_L2 (s ^ 2))

lemma n65a_sq_mem {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1) : s ^ 2 ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]; exact n65a_norm_sq_lt hs

lemma n65a_differentiableOn_G (l : ℝ) (δ : ℕ) : DifferentiableOn ℂ (n65a_G l δ) (ball 0 1) := by
  intro s hs
  have h2 := n65a_norm_sq_lt hs
  have hs2 := n65a_sq_mem hs
  have hP := n65a_P2_ne_zero hs2
  have hdP : DifferentiableAt ℂ (fun s : ℂ ↦ n65a_P2 (s ^ 2)) s :=
    (n65a_differentiableOn_P2.differentiableAt (isOpen_ball.mem_nhds hs2)).comp
      (f := fun s : ℂ ↦ s ^ 2) s (by fun_prop)
  have hdL : DifferentiableAt ℂ (fun s : ℂ ↦ n65a_L2 (s ^ 2)) s :=
    (n65a_differentiableOn_L2.differentiableAt (isOpen_ball.mem_nhds hs2)).comp
      (f := fun s : ℂ ↦ s ^ 2) s (by fun_prop)
  have hd1 : DifferentiableAt ℂ (fun r : ℂ ↦ qPochhammerInf (r ^ 2) (r ^ 2)) s :=
    n65a_differentiableAt_poch (by fun_prop) (by fun_prop) h2
  have hd2 : DifferentiableAt ℂ (fun r : ℂ ↦ qPochhammerInf (-r) (r ^ 2)) s :=
    n65a_differentiableAt_poch (by fun_prop) (by fun_prop) h2
  have hd3 : DifferentiableAt ℂ (fun r : ℂ ↦ qPochhammerInf r (r ^ 2)) s :=
    n65a_differentiableAt_poch (by fun_prop) (by fun_prop) h2
  have hH : DifferentiableAt ℂ n65a_H s :=
    ((hd2.pow 8).add (hd3.pow 8)).div ((differentiableAt_const _).mul (hdP.pow 8))
      (mul_ne_zero two_ne_zero (pow_ne_zero _ hP))
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold n65a_G
  exact ((hd1.mul (hdP.pow 2)).mul (hH.pow δ)).mul ((differentiableAt_const _).mul hdL).cexp

lemma n65a_G_zero (l : ℝ) (δ : ℕ) : n65a_G l δ 0 = 1 := by
  have h00 : qPochhammerInf (0 : ℂ) 0 = 1 := QSeries.Analytic.qPochhammerInf_zero_eq_one (by simp)
  have hP : n65a_P2 0 = 1 := n65a_P2_zero
  simp only [n65a_G, n65a_H, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    h00, hP, n65a_L2_zero, mul_zero, Complex.exp_zero, mul_one, one_pow]
  norm_num

lemma n65a_G_neg (l : ℝ) (δ : ℕ) (s : ℂ) : n65a_G l δ (-s) = n65a_G l δ s := by
  simp only [n65a_G, n65a_H, neg_sq, neg_neg]; ring

lemma n65a_norm_cexp_re (z : ℂ) : ‖cexp z‖ = Real.exp z.re := Complex.norm_exp z

lemma n65a_norm_cpow_half (z : ℂ) : ‖z ^ (1 / 2 : ℂ)‖ = ‖z‖ ^ (1 / 2 : ℝ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]

lemma n65a_norm_weberF2 (w : ℂ) :
    ‖weberF2 w‖ = √2 * Real.exp (-(π * w.im) / 12) * ‖n65a_P2 (cexp (π * I * w) ^ 2)‖ := by
  rw [weberF2, n65a_P2, n65a_qOf_eq_sq w, norm_mul, norm_mul, norm_qOf]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
  congr 3
  simp only [Complex.div_im]; norm_num; ring

/-- `|θ₃(1 − 1/w)| = 2|w|^{1/2}e^{−πY/4}|(q; q)_∞(−q; q)²_∞|`. -/
lemma n65a_norm_theta_cusp {w : ℂ} (hw : 0 < w.im) :
    ‖jacobiTheta (1 - 1 / w)‖ = 2 * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (-(π * w.im) / 12) *
      Real.exp (-(π * w.im) / 12) ^ 2 * ‖qPochhammerInf (cexp (π * I * w) ^ 2)
        (cexp (π * I * w) ^ 2)‖ * ‖n65a_P2 (cexp (π * I * w) ^ 2)‖ ^ 2 := by
  have hτ : 0 < (1 - 1 / w).im := by
    rw [show 1 - 1 / w = -1 / w + 1 by ring, Complex.add_im, Complex.one_im, add_zero]
    exact im_neg_inv_pos hw
  rw [jacobiTheta_eq_eta_mul_weberF_sq hτ, eta_cusp_one hw, weberF_cusp_one hw,
    eta_eq_qPochhammerInf hw, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_mul,
    n65a_norm_weberF2 w, n65a_norm_cpow_half, ← n65a_qOf_eq_sq w]
  have h1 : ‖cexp (π * I / 12)‖ = 1 := by rw [n65a_norm_cexp_re]; simp
  have h2 : ‖cexp (-(π * I / 24))‖ = 1 := by rw [n65a_norm_cexp_re]; simp
  have h3 : ‖cexp (2 * π * I * w / 24)‖ = Real.exp (-(π * w.im) / 12) := by
    rw [n65a_norm_cexp_re]; congr 1; simp; ring
  have h4 : ‖-I * w‖ = ‖w‖ := by rw [norm_mul, norm_neg, norm_I, one_mul]
  have h5 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [h1, h2, h3, h4]
  simp only [mul_pow, h5]
  ring

/-- `χ₀(1 − 1/w) = (𝔣(w)⁸ + 𝔣₁(w)⁸)/𝔣₂(w)⁸`. -/
lemma n65a_chi0_cusp {w : ℂ} (hw : 0 < w.im) :
    n65a_chi0 (1 - 1 / w) = (weberF w ^ 8 + weberF1 w ^ 8) / weberF2 w ^ 8 := by
  rw [n65a_chi0, weberF_cusp_one hw, weberF1_cusp_one hw, weberF2_cusp_one hw]
  have hc : cexp (π * I / 12) ^ 8 = -cexp (-(π * I / 24)) ^ 8 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← neg_one_mul, ← Complex.exp_pi_mul_I,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  have hne : cexp (-(π * I / 24)) ^ 8 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  rw [mul_pow, mul_pow, mul_pow, hc]
  by_cases h0 : weberF2 w = 0
  · simp [h0]
  field_simp
  ring

/-- `|χ₀(1 − 1/w)| = e^{πY}/8·|H(s)|`. -/
lemma n65a_norm_chi0_cusp {w : ℂ} (hw : 0 < w.im) :
    ‖n65a_chi0 (1 - 1 / w)‖ = 1 / 8 * Real.exp (π * w.im) * ‖n65a_H (cexp (π * I * w))‖ := by
  rw [n65a_chi0_cusp hw, n65a_H, weberF, weberF1, weberF2, n65a_qOf_half w, n65a_qOf_eq_sq w]
  have hs : ((√2 : ℝ) : ℂ) ^ 8 = 16 := by
    rw [show ((√2 : ℝ) : ℂ) ^ 8 = (((√2 : ℝ) : ℂ) ^ 2) ^ 4 by ring, sqrt_two_sq]; norm_num
  have hq : qOf (-w / 48) ^ 8 = qOf (w / 24) ^ 8 * cexp (π * I * w) * cexp (-(π * I * w)) ^ 2 := by
    simp only [qOf, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hn : ‖cexp (-(π * I * w))‖ = Real.exp (π * w.im) := by
    rw [n65a_norm_cexp_re]; congr 1; simp
  have hn2 : ‖cexp (π * I * w)‖ = Real.exp (-(π * w.im)) := by
    rw [n65a_norm_cexp_re]; congr 1; simp
  rw [mul_pow, mul_pow, mul_pow, mul_pow, hs, ← mul_add, hq]
  have hb : qOf (w / 24) ≠ 0 := qOf_ne_zero _
  set A := qPochhammerInf (-cexp (π * I * w)) (cexp (π * I * w) ^ 2) ^ 8 +
    qPochhammerInf (cexp (π * I * w)) (cexp (π * I * w) ^ 2) ^ 8
  set P := qPochhammerInf (-cexp (π * I * w) ^ 2) (cexp (π * I * w) ^ 2)
  have hP : n65a_P2 (cexp (π * I * w) ^ 2) = P := rfl
  rw [hP]
  by_cases hP0 : P = 0
  · simp [hP0]
  have he : cexp (π * I * w) * cexp (-(π * I * w)) ^ 2 = cexp (-(π * I * w)) := by
    rw [sq, ← mul_assoc, ← Complex.exp_add]; simp
  rw [show qOf (w / 24) ^ 8 * cexp (π * I * w) * cexp (-(π * I * w)) ^ 2 * A /
      (16 * qOf (w / 24) ^ 8 * P ^ 8) = 1 / 8 * cexp (-(π * I * w)) * (A / (2 * P ^ 8)) by
    rw [mul_assoc (qOf (w / 24) ^ 8), he]; field_simp; ring]
  rw [norm_mul, norm_mul, hn]; norm_num

/-- `|𝔣^a(1 − 1/w)| = 2^{a/2}e^{−πaY/12}|e^{aΛ₂(q)}|`, here with `a = −24λ`. -/
lemma n65a_norm_weberFpow_cusp (l : ℝ) {w : ℂ} (hw : 0 < w.im) :
    ‖weberFpow (-24 * l) (1 - 1 / w)‖ = (2 : ℝ) ^ (-12 * l) * Real.exp (2 * π * l * w.im) *
      ‖cexp (((-24 * l : ℝ) : ℂ) * n65a_L2 (cexp (π * I * w) ^ 2))‖ := by
  have hs2 : cexp (π * I * w) ^ 2 ∈ ball (0 : ℂ) 1 := by
    rw [← n65a_qOf_eq_sq, mem_ball_zero_iff]; exact norm_qOf_lt_one hw
  rw [norm_weberFpow_cusp_one _ hw, n65a_norm_weberF2 w, ← n65a_exp_L2 hs2,
    n65a_norm_cexp_re, n65a_norm_cexp_re, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, ← Real.exp_mul,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
  have : (((-24 * l : ℝ) : ℂ) * n65a_L2 (cexp (π * I * w) ^ 2)).re =
      (n65a_L2 (cexp (π * I * w) ^ 2)).re * (-24 * l) := by
    rw [Complex.re_ofReal_mul]; ring
  rw [this]
  congr 2
  · norm_num; ring_nf
  · ring_nf

/-- `|y_{λ,σ}(1 − 1/w)| = 2·8^{−δ}·2^{−12λ}·|w|^{1/2}·e^{πeY}·|G(s)|`. -/
theorem n65a_norm_y_cusp (l : ℝ) (δ : ℕ) {w : ℂ} (hw : 0 < w.im) :
    ‖n65a_y l δ (1 - 1 / w)‖ = 2 * (1 / 8 : ℝ) ^ δ * (2 : ℝ) ^ (-12 * l) * ‖w‖ ^ (1 / 2 : ℝ) *
      Real.exp (π * (δ - 1 / 4 + 2 * l) * w.im) * ‖n65a_G l δ (cexp (π * I * w))‖ := by
  have hE : Real.exp (π * (δ - 1 / 4 + 2 * l) * w.im) = Real.exp (-(π * w.im) / 12) *
      Real.exp (-(π * w.im) / 12) ^ 2 * Real.exp (π * w.im) ^ δ *
        Real.exp (2 * π * l * w.im) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [n65a_y, norm_mul, norm_mul, norm_pow, n65a_norm_theta_cusp hw, n65a_norm_chi0_cusp hw,
    n65a_norm_weberFpow_cusp l hw, hE, n65a_G, norm_mul, norm_mul, norm_mul, norm_pow,
    norm_pow, mul_pow, mul_pow]
  ring

lemma n65a_deriv_G_zero (l : ℝ) (δ : ℕ) : deriv (n65a_G l δ) 0 = 0 := by
  have h : deriv (fun s ↦ n65a_G l δ (-s)) 0 = -deriv (n65a_G l δ) (-0) :=
    deriv_comp_neg (n65a_G l δ) 0
  simp only [n65a_G_neg, neg_zero] at h
  have h' : deriv (fun s ↦ n65a_G l δ s) 0 = deriv (n65a_G l δ) 0 := rfl
  rw [h'] at h
  linear_combination h / 2

/-- `|G(s) − 1| ≤ B|s|²` for `|s| ≤ e^{−π}`. -/
lemma n65a_G_sub_one_le (l : ℝ) (δ : ℕ) :
    ∃ B : ℝ, ∀ s : ℂ, ‖s‖ ≤ Real.exp (-π) → ‖n65a_G l δ s - 1‖ ≤ B * ‖s‖ ^ 2 := by
  have hG0 : n65a_G l δ 0 = 1 := n65a_G_zero l δ
  set G := n65a_G l δ
  have hU : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  have hd1 : DifferentiableOn ℂ (dslope G 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope hU).2 (n65a_differentiableOn_G l δ)
  have hd2 : DifferentiableOn ℂ (dslope (dslope G 0) 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope hU).2 hd1
  have hsub : closedBall (0 : ℂ) (Real.exp (-π)) ⊆ ball 0 1 :=
    closedBall_subset_ball (Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos]))
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (Real.exp (-π))).exists_bound_of_continuousOn
    (hd2.continuousOn.mono hsub)
  refine ⟨B, fun s hs ↦ ?_⟩
  have h1 := sub_smul_dslope G 0 s
  have h2 := sub_smul_dslope (dslope G 0) 0 s
  rw [dslope_same, n65a_deriv_G_zero, sub_zero, smul_eq_mul] at h2
  rw [sub_zero, smul_eq_mul, hG0] at h1
  rw [sub_zero] at h2
  rw [← h1, ← h2, norm_mul, norm_mul, sq, mul_comm B, mul_assoc]
  gcongr
  exact hB s (mem_closedBall_zero_iff.2 hs)

/-- **Theorem 55 (c)** of v68. For `τ = 1 − 1/w`, `Im w > 0`, `s = e^{πiw}`:
`|y_{λ,σ}(τ)| = 2·8^{−δ}·2^{−12λ}·|w|^{1/2}·e^{πe·Im w}·|G(s)|`, `e = δ − ¼ + 2λ`, with `G`
holomorphic in the unit disc, even, `G(0) = 1`; so `|G(s) − 1| ≤ C·e^{−2π·Im w}` for
`Im w ≥ 1`.

Scope: `σ = (−1)^δ`; the factor `1 + O(e^{−2π·Im w})` of the text is `|G(s)|` with the stated
bound on `|G(s) − 1|`; `G` is `n65a_G`, explicit in Pochhammer symbols of `s`.
[formalises: v68 Theorem 55 (c)] -/
theorem n65a_theorem55_c (l : ℝ) (δ : ℕ) :
    DifferentiableOn ℂ (n65a_G l δ) (ball 0 1) ∧ n65a_G l δ 0 = 1 ∧
    (∀ s : ℂ, n65a_G l δ (-s) = n65a_G l δ s) ∧
    (∀ w : ℂ, 0 < w.im → ‖n65a_y l δ (1 - 1 / w)‖ = 2 * (1 / 8 : ℝ) ^ δ * (2 : ℝ) ^ (-12 * l) *
      ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (π * (δ - 1 / 4 + 2 * l) * w.im) *
        ‖n65a_G l δ (cexp (π * I * w))‖) ∧
    ∃ C : ℝ, ∀ w : ℂ, 1 ≤ w.im →
      ‖n65a_G l δ (cexp (π * I * w)) - 1‖ ≤ C * Real.exp (-2 * π * w.im) := by
  refine ⟨n65a_differentiableOn_G l δ, n65a_G_zero l δ, n65a_G_neg l δ,
    fun w hw ↦ n65a_norm_y_cusp l δ hw, ?_⟩
  obtain ⟨B, hB⟩ := n65a_G_sub_one_le l δ
  refine ⟨B, fun w hw ↦ ?_⟩
  have hn : ‖cexp (π * I * w)‖ = Real.exp (-(π * w.im)) := by
    rw [n65a_norm_cexp_re]; congr 1; simp
  have hle : ‖cexp (π * I * w)‖ ≤ Real.exp (-π) := by
    rw [hn]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  refine (hB _ hle).trans_eq ?_
  rw [hn, ← Real.exp_nat_mul]; congr 2; push_cast; ring

end MockTheta.N65
