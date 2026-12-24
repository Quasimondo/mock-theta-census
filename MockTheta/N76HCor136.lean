module

public import MockTheta.N76HCorMain
import Mathlib.Tactic

/-!
# v269 Corollary 136 and v270 Corollary 137 (ii)

`n76_h_cor136_gen`: for `0 < a₁ ≤ a₂ < 1`, a theorem `I((a−1)/b) = n67_u_M·(1 + O(|x|))` on
`[a₁, a₂] × [ε₀, 60°]` gives the law of Observation M109 there: with `K₁` (`arg x ≥ arctan(a/γ) −
40°`, part (1) of Corollary 132) and `K₂` (`arg x ≤ arctan(a/γ) − 40°`, part (2)).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N45
  MockTheta.N46 MockTheta.N51 MockTheta.N53 MockTheta.N54 MockTheta.N67

/-- The law of Observation M109 on `[a₁, a₂] × [ε₀, 60°]`, given the growing term there. -/
theorem n76_h_cor136_gen {ε₀ a₁ a₂ : ℝ} (hε₀ : 0 < ε₀) (ha₁ : 0 < a₁) (ha₂ : a₂ < 1)
    (hT : ∃ C₀ x₀ : ℝ, 0 < x₀ ∧ ∀ a ∈ Icc a₁ a₂, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₀ →
      ‖n29_FI (π / 18) x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C₀ * ‖x‖ * ‖n67_u_M a (n46_W a) x‖) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a₁ a₂, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x → arg x ≤ π / 3 →
      ‖x‖ ≤ x₁ →
      (Real.arctan (a / n45_gamma) - 2 * π / 9 ≤ arg x →
        ∃ η δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) * (1 + δ₃) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₃‖ ≤ 2 * Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) ∧
      (arg x ≤ Real.arctan (a / n45_gamma) - 2 * π / 9 →
        ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) := by
  have hpi := Real.pi_pos
  obtain ⟨C₀, x₀, hx₀, hT⟩ := hT
  have hcont : Continuous fun p : ℝ × ℝ ↦ Real.arctan (p.1 / n45_gamma) - 2 * π / 9 :=
    (Real.continuous_arctan.comp (continuous_fst.div_const _)).sub continuous_const
  set B := Icc a₁ a₂ ×ˢ Icc ε₀ (π / 3)
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  set K₁ := B ∩ {p : ℝ × ℝ | Real.arctan (p.1 / n45_gamma) - 2 * π / 9 ≤ p.2}
  set K₂ := B ∩ {p : ℝ × ℝ | p.2 ≤ Real.arctan (p.1 / n45_gamma) - 2 * π / 9}
  have hK₁ : IsCompact K₁ := hB.inter_right (isClosed_le hcont continuous_snd)
  have hK₂ : IsCompact K₂ := hB.inter_right (isClosed_le continuous_snd hcont)
  obtain ⟨C₁, y₁, hy₁, hc1⟩ := n76_h_cor_one (C₀ := C₀) hε₀ hK₁ (fun p hp ↦ by
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
      exact ⟨by linarith, by linarith, h3, h4,
        lt_min (by simp only [mem_setOf_eq] at h5; linarith)
          (n76_arctan_lt85 (by linarith))⟩) hx₀
    (fun a x hS hx0 hxx ↦ hT a hS.1.1 x hx0 hS.1.2.1 hS.1.2.2 hxx)
  obtain ⟨C₂, y₂, hy₂, hc2⟩ := n76_h_cor_two (C₀ := C₀) hε₀ hK₂ (fun p hp ↦ by
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
      exact ⟨by linarith, by linarith, h3, h4, by simp only [mem_setOf_eq] at h5; linarith⟩) hx₀
    (fun a x hS hx0 hxx ↦ hT a hS.1.1 x hx0 hS.1.2.1 hS.1.2.2 hxx)
  refine ⟨max C₁ C₂, min y₁ y₂, lt_min hy₁ hy₂, fun a ha x hx0 h0 h1 hxx ↦ ⟨fun hk ↦ ?_,
    fun hk ↦ ?_⟩⟩
  · obtain ⟨η, δ₃, R, he, hη, hδ, hR⟩ := hc1 a x ⟨⟨ha, h0, h1⟩, hk⟩ hx0
      (hxx.trans (min_le_left _ _))
    have := norm_nonneg x
    exact ⟨η, δ₃, R, he, hη.trans (by gcongr; exact le_max_left _ _), hδ,
      hR.trans (by gcongr; exact le_max_left _ _)⟩
  · obtain ⟨η, δ₂, R, he, hη, hδ, hR⟩ := hc2 a x ⟨⟨ha, h0, h1⟩, hk⟩ hx0
      (hxx.trans (min_le_right _ _))
    have := norm_nonneg x
    exact ⟨η, δ₂, R, he, hη.trans (by gcongr; exact le_max_right _ _), hδ,
      hR.trans (by gcongr; exact le_max_right _ _)⟩

/-- **Corollary 136** of v269, given Theorem 301 (here: given Lemmas P362, P363, P364, through
`n76_h_thm301`) and v265 Corollary 132. For `0.05 ≤ a ≤ 0.99` and `ε₀ ≤ arg x ≤ 60°`,
uniformly: `F = T_g·(1 + O(|x|)) + S + 1/(1 − 2z) + O(|x|)` with `S = K·(1 + δ₃)` where
`arg x ≥ arctan(a/γ) − 40°` and `S = p·T·K·(1 + δ₂)` where `arg x ≤ arctan(a/γ) − 40°`
(`δ₂`, `δ₃` exponentially small).

Scope: as for `n76_h_cor134` (`T_g`, `K` unexpanded).
[formalises: v269 Corollary 136 (T_g and K unexpanded, given Lemmas P362, P363, P364)] -/
theorem n76_h_cor136 (h362 : n76_h_P362) (h363 : n76_h_P363) (h364b : n76_h_P364b)
    (h364c : n76_h_P364c) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.99, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      (Real.arctan (a / n45_gamma) - 2 * π / 9 ≤ arg x →
        ∃ η δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) * (1 + δ₃) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₃‖ ≤ 2 * Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) ∧
      (arg x ≤ Real.arctan (a / n45_gamma) - 2 * π / 9 →
        ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) := by
  have hpi := Real.pi_pos
  obtain ⟨C₀, x₀, hx₀, h301⟩ := n76_h_thm301 h362 h363 h364b h364c
  exact n76_h_cor136_gen hε₀ (by norm_num) (by norm_num) ⟨C₀, x₀, hx₀,
    fun a ha x hx0 h0 h1 hxx ↦ h301 a ha x hx0 (by linarith) h1 hxx (π / 18) (by positivity)
      (by linarith)⟩

/-- `W₀ = n76_h_W1 a` is the root `n46_W a` with `Im W > 0`, for `0.95 ≤ a < 1`. -/
lemma n76_h_W1_eq {a : ℝ} (h0 : 0.95 ≤ a) (h1 : a < 1) : n76_h_W1 a = n46_W a := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set z : ℂ := 1 + 4 * cexp (-(2 * π * I * a)) with hz
  set S : ℂ := z ^ (1 / 2 : ℂ) with hS
  have hW : n76_h_W1 a = (-1 + S) / 2 := rfl
  set θ : ℝ := 2 * π * (1 - a) with hθ
  have hθ0 : 0 < θ := by simp only [θ]; nlinarith
  have hθ1 : θ ≤ π / 10 := by simp only [θ]; nlinarith
  have he : cexp (-(2 * π * I * a)) = cexp (θ * I) := by
    rw [show (θ : ℂ) * I = -(2 * π * I * a) + 2 * π * I by simp only [θ]; push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hzim : 0 < z.im := by
    simp only [z, he]
    rw [add_im, one_im, mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    norm_num; linarith
  have hS2 : S ^ 2 = z := by
    have := Complex.cpow_nat_inv_pow z (n := 2) two_ne_zero
    simp only [S]; rw [one_div]; exact_mod_cast this
  have hSim : 0 < S.im := by
    simp only [S]; rw [one_div, Complex.cpow_inv_two_im_eq_sqrt hzim.le]
    apply Real.sqrt_pos.2
    have : z.re < ‖z‖ := by
      have h := Complex.abs_re_lt_norm.2 (fun h ↦ by rw [h] at hzim; exact lt_irrefl _ hzim)
      exact (le_abs_self _).trans_lt h
    linarith
  refine n46_W_unique (by linarith) h1 ?_ (by rw [hW]; simp; linarith)
  rw [hW]
  have : ((-1 + S) / 2) ^ 2 + (-1 + S) / 2 = (S ^ 2 - 1) / 4 := by ring
  rw [this, hS2]; simp only [z]
  rw [show -(2 * (π : ℂ) * a * I) = -(2 * π * I * a) by ring]
  ring

/-- **Corollary 137 (ii)** of v270, given Theorem 302 (here: given Lemmas P362, P363, P364 (b),
P365) and v265 Corollary 132: the statement of Corollary 136 on `0.05 ≤ a ≤ a₂` for every
`a₂ < 1`.

Scope: as for `n76_h_cor136`; Theorem 301 (b) is replaced by Theorem 302 on `[0.95, a₂]`.
[formalises: v270 Corollary 137 (ii with T_g and K unexpanded, given Lemmas P362–P365)] -/
theorem n76_h_cor137_ii (h362 : n76_h_P362) (h363 : n76_h_P363) (h364b : n76_h_P364b)
    (h365 : n76_h_P365) {ε₀ a₂ : ℝ} (hε₀ : 0 < ε₀) (ha₂ : a₂ < 1) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) a₂, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      (Real.arctan (a / n45_gamma) - 2 * π / 9 ≤ arg x →
        ∃ η δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) * (1 + δ₃) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₃‖ ≤ 2 * Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) ∧
      (arg x ≤ Real.arctan (a / n45_gamma) - 2 * π / 9 →
        ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) := by
  have hpi := Real.pi_pos
  set a₃ := max a₂ 0.96
  have ha₃ : a₃ < 1 := max_lt ha₂ (by norm_num)
  obtain ⟨C₁, x₁, hx₁, h299⟩ := n76_h_thm299 h362
  obtain ⟨C₂, x₂, hx₂, h300⟩ := n76_h_thm300 h363
  obtain ⟨C₃, x₃, hx₃, h301⟩ := n76_h_thm301a h364b
  obtain ⟨C₄, x₄, hx₄, h302⟩ := n76_h_thm302 h365
  have hT : ∃ C₀ x₀ : ℝ, 0 < x₀ ∧ ∀ a ∈ Icc (0.05 : ℝ) a₃, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₀ →
      ‖n29_FI (π / 18) x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C₀ * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ := by
    refine ⟨max (max C₁ C₂) (max C₃ C₄), min (min x₁ x₂) (min x₃ x₄),
      lt_min (lt_min hx₁ hx₂) (lt_min hx₃ hx₄), fun a ha x hx0 h0 h1 hxx ↦ ?_⟩
    have hn := norm_nonneg (n67_u_M a (n46_W a) x)
    have hxn := norm_nonneg x
    have hδ : (0 : ℝ) < π / 18 := by positivity
    have hδ3 : π / 18 < π / 3 := by linarith
    have hxi : 0 < x.im := by
      rcases n76_h_upper_or_real hx0 (by linarith) h1 with h | ⟨r, hr, rfl⟩
      · exact h
      · rw [arg_ofReal_of_nonneg hr.le] at h0; linarith
    rcases le_or_gt a 0.30 with ha3 | ha3
    · rcases le_or_gt (arg x) (π / 12) with hε | hε
      · refine (h300 a ⟨ha.1, ha3⟩ x hx0 (by linarith) (hε.trans (n76_h_eps1_ge a))
          (hxx.trans ((min_le_left _ _).trans (min_le_right _ _))) _ hδ hδ3).trans ?_
        gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
      · refine (h301 a ⟨ha.1, ha3⟩ x hx0 hε.le h1
          (hxx.trans ((min_le_right _ _).trans (min_le_left _ _))) _ hδ hδ3).trans ?_
        gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
    · rcases le_or_gt a 0.95 with ha9 | ha9
      · refine (h299 a ⟨ha3.le, ha9⟩ x hx0 (by linarith) h1
          (hxx.trans ((min_le_left _ _).trans (min_le_left _ _))) _ hδ hδ3).trans ?_
        gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
      · have hW := n76_h_W1_eq ha9.le (ha.2.trans_lt ha₃)
        have h := h302 a ⟨ha9.le, (ha.2.trans ha₃.le)⟩ x hxi h1
          (hxx.trans ((min_le_right _ _).trans (min_le_right _ _))) _ hδ hδ3
        rw [hW] at h
        refine h.trans ?_
        gcongr; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C, y, hy, h⟩ := n76_h_cor136_gen hε₀ (by norm_num) ha₃ hT
  exact ⟨C, y, hy, fun a ha x ↦ h a ⟨ha.1, ha.2.trans (le_max_left _ _)⟩ x⟩

end MockTheta.N76
