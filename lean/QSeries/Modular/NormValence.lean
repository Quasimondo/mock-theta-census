module

public import QSeries.Modular.EtaTransform
public import QSeries.Analytic.DiscLog
public import QSeries.Analytic.QPochhammerHolo
public import QSeries.Analytic.QPochhammerJointHolo
public import QSeries.Analytic.QPochhammerParam
public import Mathlib.NumberTheory.Modular
public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

/-!
# A valence bound in real weight for `|f(−1/τ)| = |τ|^K·|f(τ)|`

`eq_zero_of_norm_neg_inv`: let `W(τ) = e^{2πiΛτ}·h(q)` on `Im τ > 0` (`q = e^{2πiτ}`, `h`
holomorphic on the unit disc, `Λ` real) with `|W(−1/τ)| = |τ|^K·|W(τ)|` for a real `K`. If
`Λ > K/12`, then `W = 0`. Equivalently (`le_of_norm_neg_inv`), if `W ≠ 0` then `Λ ≤ K/12`.

Proof: with a holomorphic logarithm `L` of `P = (q; q)_∞` on the disc (`exists_log_of_ne_zero`),
`F(τ) = e^{2πi(Λ − K/12)τ}·h(q)·e^{−2K·L(q)}` is holomorphic with `|F| = |W|/|η|^{2K}`, so `|F|`
is invariant under `S` (`eta_transform`) and `T`, hence under `SL₂(ℤ)`
(`SpecialLinearGroup.SL2Z_generators`). Since `|F| → 0` at `i∞`, `|F|` attains its maximum on
the fundamental domain, hence on `ℍ`; by the maximum modulus principle `F` is constant, hence `0`.
-/

@[expose] public section

open Complex Set Metric Filter Topology
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularGroup

noncomputable section

namespace QSeries.Modular

private lemma nv_diff_P :
    DifferentiableOn ℂ (fun q : ℂ ↦ qPochhammerInf q q) (ball 0 1) := fun q hq ↦
  ((QSeries.Analytic.differentiableAt_qPochhammerInf_prod (mem_ball_zero_iff.1 hq)).comp
    (f := fun q : ℂ ↦ (q, q)) q (differentiableAt_id.prodMk differentiableAt_id))
    |>.differentiableWithinAt

private lemma nv_P_ne {q : ℂ} (hq : q ∈ ball (0 : ℂ) 1) : qPochhammerInf q q ≠ 0 := by
  have hq' : ‖q‖ < 1 := mem_ball_zero_iff.1 hq
  refine QSeries.Analytic.qPochhammerInf_ne_zero q hq' fun i h ↦ ?_
  have : ‖q * q ^ i‖ < 1 := by
    rw [← pow_succ']; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq' (by omega)
  rw [h, norm_one] at this; exact lt_irrefl _ this

private lemma nv_norm_cexp (a : ℝ) (τ : ℂ) :
    ‖cexp (2 * π * I * a * τ)‖ = Real.exp (-(2 * π * a * τ.im)) := by
  rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im]

private lemma nv_neg_inv_im {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have h0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [neg_div, neg_im, div_im]; simp only [one_re, one_im, zero_mul, zero_div, one_mul]
  linarith [div_pos hτ (normSq_pos.2 h0)]

private lemma nv_norm_eta_S {τ : ℂ} (hτ : 0 < τ.im) :
    ‖ModularForm.eta (-1 / τ)‖ = ‖τ‖ ^ (1 / 2 : ℝ) * ‖ModularForm.eta τ‖ := by
  obtain ⟨κ, hκ, h⟩ := eta_transform ModularGroup.S
  have h1 := h ⟨τ, hτ⟩
  have hc : ((ModularGroup.S • (⟨τ, hτ⟩ : ℍ) : ℍ) : ℂ) = -1 / τ := by
    rw [modular_S_smul]; simp [neg_div, inv_neg]
  rw [hc] at h1
  have hd : dnm ModularGroup.S τ = τ := by simp [dnm, ModularGroup.S]
  rw [h1, hd]
  have hκ1 : ‖κ‖ = 1 := by
    have : ‖κ‖ ^ 24 = 1 := by rw [← norm_pow, hκ, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
  rw [norm_mul, norm_mul, hκ1, one_mul]
  congr 1
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_cpow_real _ _

private lemma nv_qOf_add_one (τ : ℂ) : qOf (τ + 1) = qOf τ := by
  rw [qOf_add, show qOf 1 = 1 by simp [qOf, Complex.exp_two_pi_mul_I], mul_one]

/-- **Valence bound in real weight.** Let `W(τ) = e^{2πiΛτ}·h(e^{2πiτ})` on `Im τ > 0` with `h`
holomorphic on the unit disc, and `|W(−1/τ)| = |τ|^K·|W(τ)|` there (`K`, `Λ` real). If
`Λ > K/12`, then `W = 0` on `Im τ > 0`. -/
theorem eq_zero_of_norm_neg_inv {W h : ℂ → ℂ} {Λ K : ℝ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hW : ∀ τ : ℂ, 0 < τ.im → W τ = cexp (2 * π * I * Λ * τ) * h (qOf τ))
    (hS : ∀ τ : ℂ, 0 < τ.im → ‖W (-1 / τ)‖ = ‖τ‖ ^ K * ‖W τ‖) (hΛ : K / 12 < Λ) :
    ∀ τ : ℂ, 0 < τ.im → W τ = 0 := by
  set U : Set ℂ := {z : ℂ | 0 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_im
  obtain ⟨L, -, hLd, hL⟩ := QSeries.Analytic.exists_log_of_ne_zero nv_diff_P
    (fun q hq ↦ nv_P_ne hq) (QSeries.Analytic.qPochhammerInf_zero_eq_one (q := (0 : ℂ))
      (by simp)) one_pos
  set α : ℝ := Λ - K / 12 with hαdef
  have hα : 0 < α := by rw [hαdef]; linarith
  set H : ℂ → ℂ := fun q ↦ h q * cexp (-(2 * K) * L q) with hHdef
  have hHd : DifferentiableOn ℂ H (ball 0 1) := hh.mul ((hLd.const_mul _).cexp)
  set F : ℂ → ℂ := fun τ ↦ cexp (2 * π * I * α * τ) * H (qOf τ) with hFdef
  have hqball : ∀ τ ∈ U, qOf τ ∈ ball (0 : ℂ) 1 := fun τ hτ ↦
    mem_ball_zero_iff.2 (norm_qOf_lt_one hτ)
  have hqd : ∀ τ : ℂ, DifferentiableAt ℂ qOf τ := fun τ ↦
    (differentiableAt_id.const_mul (2 * π * I)).cexp
  have hFd : DifferentiableOn ℂ F U := by
    intro τ hτ
    refine DifferentiableAt.differentiableWithinAt ?_
    exact (differentiableAt_id.const_mul (2 * π * I * α)).cexp.mul
      ((hHd.differentiableAt (isOpen_ball.mem_nhds (hqball τ hτ))).comp τ (hqd τ))
  -- `|F|·|η|^{2K} = |W|`
  have hnorm : ∀ τ ∈ U, ‖F τ‖ * ‖ModularForm.eta τ‖ ^ (2 * K) = ‖W τ‖ := by
    intro τ hτ
    have hq := hqball τ hτ
    have e1 : ‖cexp (2 * π * I * τ / 24)‖ = Real.exp (-(2 * π * τ.im / 24)) := by
      rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im]; ring
    have e2 : ‖cexp (-(2 * (K : ℂ)) * L (qOf τ))‖ = Real.exp (-(2 * K) * (L (qOf τ)).re) := by
      rw [Complex.norm_exp]; congr 1; simp [mul_re]
    have e3 : ‖cexp (L (qOf τ))‖ = Real.exp (L (qOf τ)).re := Complex.norm_exp _
    rw [hW τ hτ, eta_eq_qPochhammerInf hτ, ← hL _ hq]
    simp only [hFdef, hHdef]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, e1, e3, nv_norm_cexp, nv_norm_cexp, e2,
      Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, ← Real.exp_mul]
    have : Real.exp (-(2 * π * α * τ.im)) * Real.exp (-(2 * K) * (L (qOf τ)).re) *
        Real.exp (-(2 * π * τ.im / 24) * (2 * K)) * Real.exp ((L (qOf τ)).re * (2 * K)) =
        Real.exp (-(2 * π * Λ * τ.im)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hαdef]; ring
    linear_combination ‖h (qOf τ)‖ * this
  have heta : ∀ τ ∈ U, 0 < ‖ModularForm.eta τ‖ := fun τ hτ ↦
    norm_pos_iff.2 (ModularForm.eta_ne_zero hτ)
  -- invariance under `S` and `T`
  have hFS : ∀ τ ∈ U, ‖F (-1 / τ)‖ = ‖F τ‖ := by
    intro τ hτ
    have hτ' : -1 / τ ∈ U := nv_neg_inv_im hτ
    have h1 := hnorm _ hτ'
    rw [hS τ hτ, ← hnorm τ hτ, nv_norm_eta_S hτ, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (norm_nonneg _), show (1 / 2 : ℝ) * (2 * K) = K by ring] at h1
    have hpos : 0 < ‖τ‖ ^ K * ‖ModularForm.eta τ‖ ^ (2 * K) := by
      have : 0 < ‖τ‖ := norm_pos_iff.2 (fun h ↦ by simp [h, hU] at hτ)
      have := heta τ hτ
      positivity
    have := hpos.ne'
    apply mul_right_cancel₀ this
    linear_combination h1
  have hFT : ∀ τ : ℂ, ‖F (τ + 1)‖ = ‖F τ‖ := by
    intro τ
    simp only [hFdef, norm_mul, nv_norm_cexp, nv_qOf_add_one, add_im, one_im, add_zero]
  have key : ∀ γ : SL(2, ℤ), ∀ τ : ℍ, ‖F ((γ • τ : ℍ) : ℂ)‖ = ‖F τ‖ := by
    intro γ
    have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top γ
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · intro τ
        rw [modular_S_smul, UpperHalfPlane.coe_mk, show (-(τ : ℂ))⁻¹ = -1 / (τ : ℂ) by
          rw [inv_neg, neg_div, one_div]]
        exact hFS τ τ.im_pos
      · intro τ
        rw [modular_T_smul, UpperHalfPlane.coe_vadd, add_comm]; push_cast
        exact hFT τ
    | one => intro τ; rw [one_smul]
    | mul x y _ _ hx hy => intro τ; rw [mul_smul, hx, hy]
    | inv x _ hx => intro τ; rw [← hx (x⁻¹ • τ), smul_inv_smul]
  -- reduction to the fundamental domain
  have hred : ∀ τ ∈ U, ∃ z ∈ U, ‖F z‖ = ‖F τ‖ ∧ |z.re| ≤ 1 / 2 ∧ 1 / 2 ≤ z.im := by
    intro τ hτ
    obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd (⟨τ, hτ⟩ : ℍ)
    refine ⟨((γ • (⟨τ, hτ⟩ : ℍ) : ℍ) : ℂ), (γ • (⟨τ, hτ⟩ : ℍ)).im_pos, key γ _, hγ.2, ?_⟩
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hγ
    have hp := (γ • (⟨τ, hτ⟩ : ℍ)).im_pos
    change 1 / 2 ≤ (γ • (⟨τ, hτ⟩ : ℍ)).im
    nlinarith
  -- decay at `i∞`
  have hrb : closedBall (0 : ℂ) (Real.exp (-π)) ⊆ ball 0 1 :=
    closedBall_subset_ball (by
      have := Real.exp_lt_exp.2 (show -π < 0 by linarith [Real.pi_pos])
      rwa [Real.exp_zero] at this)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (Real.exp (-π))).exists_bound_of_continuousOn
    (hHd.continuousOn.mono hrb)
  have hdec : ∀ τ : ℂ, 1 / 2 ≤ τ.im → ‖F τ‖ ≤ Real.exp (-(2 * π * α * τ.im)) * M := by
    intro τ hτ
    simp only [hFdef, norm_mul, nv_norm_cexp]
    gcongr
    apply hM
    rw [mem_closedBall_zero_iff, norm_qOf, Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  intro τ₁ hτ₁
  by_contra hW1
  have hm : 0 < ‖F τ₁‖ := by
    have h := hnorm τ₁ hτ₁
    rcases (norm_nonneg (F τ₁)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at h; exact absurd (norm_eq_zero.1 h.symm) hW1
  set m := ‖F τ₁‖ with hmdef
  have htend : Tendsto (fun y : ℝ ↦ Real.exp (-(2 * π * α * y)) * M) atTop (𝓝 (0 * M)) := by
    refine (Real.tendsto_exp_atBot.comp ?_).mul_const M
    refine tendsto_neg_atTop_atBot.comp ?_
    exact tendsto_id.const_mul_atTop (by positivity)
  rw [zero_mul] at htend
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds hm))
  set Y := max Y₀ 1 with hYdef
  have hbig : ∀ z : ℂ, Y < z.im → ‖F z‖ < m := fun z hz ↦
    (hdec z (by linarith [le_max_right Y₀ 1])).trans_lt (hY₀ _ (by linarith [le_max_left Y₀ 1]))
  set C : Set ℂ := {z : ℂ | |z.re| ≤ 1 / 2 ∧ 1 / 2 ≤ z.im ∧ z.im ≤ Y} with hCdef
  have hCc : IsCompact C := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const))
    · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1 / 2 + Y, fun z hz ↦ ?_⟩
      rw [mem_closedBall_zero_iff]
      obtain ⟨h1, h2, h3⟩ := hz
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ 1 / 2 + Y := by rw [abs_of_pos (show (0 : ℝ) < z.im by linarith)]; linarith
  have hCU : C ⊆ U := fun z hz ↦ show 0 < z.im by linarith [hz.2.1]
  obtain ⟨z₁, hz₁U, hz₁, hz₁r, hz₁i⟩ := hred τ₁ hτ₁
  have hz₁C : z₁ ∈ C := by
    refine ⟨hz₁r, hz₁i, ?_⟩
    by_contra hc
    have := hbig z₁ (lt_of_not_ge hc)
    rw [hz₁] at this; exact lt_irrefl _ this
  obtain ⟨τ₀, hτ₀C, hmax⟩ := hCc.exists_isMaxOn ⟨z₁, hz₁C⟩
    ((hFd.mono hCU).continuousOn.norm)
  have hm0 : m ≤ ‖F τ₀‖ := by rw [hmdef, ← hz₁]; exact hmax hz₁C
  have hglob : IsMaxOn (norm ∘ F) U τ₀ := by
    intro τ hτ
    obtain ⟨z, hzU, hz, hzr, hzi⟩ := hred τ hτ
    change ‖F τ‖ ≤ ‖F τ₀‖
    rw [← hz]
    by_cases hzY : z.im ≤ Y
    · exact hmax ⟨hzr, hzi, hzY⟩
    · exact ((hbig z (lt_of_not_ge hzY)).trans_le hm0).le
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected hUo hFd (hCU hτ₀C) hglob
  have hY1 : 0 < Y + 1 := by linarith [le_max_right Y₀ 1]
  have h2 : (I * (Y + 1 : ℝ)).im = Y + 1 := by simp
  have hτ₂ : I * (Y + 1 : ℝ) ∈ U := show 0 < (I * (Y + 1 : ℝ)).im by rw [h2]; exact hY1
  have := hbig _ (by rw [h2]; linarith)
  rw [hconst hτ₂, Function.const_apply] at this
  linarith

/-- **Valence bound in real weight**, contrapositive form: if `W ≢ 0`, then `Λ ≤ K/12`. -/
theorem le_of_norm_neg_inv {W h : ℂ → ℂ} {Λ K : ℝ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hW : ∀ τ : ℂ, 0 < τ.im → W τ = cexp (2 * π * I * Λ * τ) * h (qOf τ))
    (hS : ∀ τ : ℂ, 0 < τ.im → ‖W (-1 / τ)‖ = ‖τ‖ ^ K * ‖W τ‖)
    (hne : ∃ τ : ℂ, 0 < τ.im ∧ W τ ≠ 0) : Λ ≤ K / 12 := by
  by_contra h
  obtain ⟨τ, hτ, hW0⟩ := hne
  exact hW0 (eq_zero_of_norm_neg_inv hh hW hS (lt_of_not_ge h) τ hτ)

end QSeries.Modular
