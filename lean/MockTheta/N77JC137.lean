module

public import MockTheta.N77JT302
public import MockTheta.N77CP364b
public import MockTheta.N76DT298
public import MockTheta.N50P358
import Mathlib.Tactic

/-!
# v270 Corollary 137 (i), and Corollary 137

Notation of `MockTheta.N76HCor`: `F = n21_F q z`, `z = e^{2πia}`, `P = N33.n33_P x`,
`I = n29_FI (π/18) x`, `J = n29_FJ (π/18) x`, `K = i·P·e^{−πia}·I(a/b)`,
`T_g = n76_h_Tg a W₀ x = −i·P·e^{−πia}·n67_u_M a W₀ x` with the analytic branch `W₀`.

* `n77_jj_P358`: the strip form of Theorem Z with the bounds of v264 Lemma P358 for `a ≤ 1`
  (`N45`/`N50` have `a < 1`; only `3 − 2a ≥ 1` is used);
* `n77_jj_cor137_i`: Corollary 137 (i), from v265 Theorem 298 (a) at `θ_s = 85°` and (b) at
  `θ_s = ε + 20°` (`K = O(|x|)`), Lemma P358 and Theorem 302;
* `n77_jj_cor137`: (i) and (ii) together.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N76 MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33
  MockTheta.N45 MockTheta.N46 MockTheta.N51 MockTheta.N53 MockTheta.N54 MockTheta.N67

/-- **v264 Lemma P358 with Theorem Z, for `a ≤ 1`**: `F = iPe^{−πia}[J(a/b) −
I((a−1)/b)(1 + δ₁) + pT·I(a/b)(1 + δ₂)]`, `|δ_j| ≤ 2e^{−π sin ε/|x|}`,
`|pT| = e^{−2π(1−a) sin ε/|x|}`. -/
lemma n77_jj_P358 {x : ℂ} {a δ : ℝ} (hx : 0 < x.im) (ha1 : a ≤ 1)
    (hsmall : ‖x‖ ≤ Real.sin (arg x)) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    ∃ δ₁ δ₂ : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) = I * n21_P x * cexp (-(π * I * a)) *
        (n21_J x δ (a / z9_b x) - n21_I x δ ((a - 1) / z9_b x) * (1 + δ₁) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) * n21_I x δ (a / z9_b x) * (1 + δ₂)) ∧
      ‖δ₁‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
      ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
      ‖n21_p x * cexp (π * I * (2 * a - 1) / x)‖ =
        Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set s := Real.sin (arg x) with hs
  have hsx : x.im = ‖x‖ * s := by rw [hs, Complex.sin_arg, mul_div_cancel₀ _ hn.ne']
  have hre : ∀ c : ℝ, (π * I * c / x).re = π * c * s / ‖x‖ := by
    intro c
    rw [div_eq_mul_inv, show (π : ℂ) * I * c * x⁻¹ = ((π * c : ℝ) : ℂ) * (I * x⁻¹) by
      push_cast; ring, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.inv_im, hsx,
      Complex.normSq_eq_norm_sq]
    field_simp
  have hpn : ‖n21_p x‖ = Real.exp (-(π * s / ‖x‖)) := by
    rw [n21_p_eq, Complex.norm_exp, Complex.neg_re,
      show π * I / x = π * I * ((1 : ℝ) : ℂ) / x by push_cast; ring, hre, mul_one]
  have hTn : ‖cexp (π * I * (2 * a - 1) / x)‖ = Real.exp (π * (2 * a - 1) * s / ‖x‖) := by
    rw [Complex.norm_exp, show π * I * (2 * a - 1) / x = π * I * ((2 * a - 1 : ℝ) : ℂ) / x by
      push_cast; ring, hre]
  have hsx1 : 1 ≤ s / ‖x‖ := by rw [le_div_iff₀ hn]; linarith
  have hs0 : 0 ≤ π * s / ‖x‖ := by
    have := Real.pi_pos
    have : 0 ≤ s := by nlinarith
    positivity
  have hle : Real.exp (-(π * s / ‖x‖)) ≤ Real.exp (-π) := by
    apply Real.exp_le_exp.2
    rw [mul_div_assoc]; nlinarith [Real.pi_pos]
  have hρ : ‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2 =
      Real.exp (-(π * (3 - 2 * a) * s / ‖x‖)) := by
    rw [hTn, hpn, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hρle : Real.exp (-(π * (3 - 2 * a) * s / ‖x‖)) ≤ Real.exp (-(π * s / ‖x‖)) := by
    apply Real.exp_le_exp.2
    rw [show π * (3 - 2 * a) * s / ‖x‖ = (3 - 2 * a) * (π * s / ‖x‖) by ring]
    nlinarith
  have h20 := n45_exp_neg_pi_le
  have hp20 : ‖n21_p x‖ ≤ 1 / 20 := by rw [hpn]; linarith
  have hρ20 : ‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2 ≤ 1 / 20 := by
    rw [hρ]; linarith
  have hW1 := n45_norm_W_sub_one_le hp20 hρ20
  have hp1 : ‖n21_p x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (n21_p x)]
  have h2 : ‖n21_p x ^ 2 * cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2 =
      ‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 4 := by
    rw [norm_mul, norm_pow]; ring
  have h4le : ‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 4 ≤
      ‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2 := by
    rw [show ‖n21_p x‖ ^ 4 = ‖n21_p x‖ ^ 2 * ‖n21_p x‖ ^ 2 by ring, ← mul_assoc]
    calc _ ≤ ‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  have h3 : ‖n21_p x ^ 2 * cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2 ≤ 1 / 20 := by
    rw [h2]; linarith
  have hW2 := n45_norm_W_sub_one_le hp20 h3
  rw [h2] at hW2
  refine ⟨n21_W (n21_p x) (cexp (π * I * (2 * a - 1) / x)) - 1,
    n21_W (n21_p x) (n21_p x ^ 2 * cexp (π * I * (2 * a - 1) / x)) - 1, ?_, ?_, ?_, ?_⟩
  · have hZ := (n21_thmZ hx hδ hδ' (a : ℂ)).2.2.1
    rw [hZ, MockTheta.N50.n50_P358_T a hx0]; ring
  · linarith
  · linarith
  · have hp0 : 0 < ‖n21_p x‖ := by rw [hpn]; exact Real.exp_pos _
    rw [norm_mul]
    have e : ‖n21_p x‖ * ‖cexp (π * I * (2 * a - 1) / x)‖ =
        (‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2) / ‖n21_p x‖ := by
      field_simp
    rw [e, hρ, hpn, ← Real.exp_sub]; congr 1; ring

/-! ### The numbers of the proof -/

lemma n77_jj_gamma_bounds : 0.1103 < n45_gamma ∧ n45_gamma < 0.1104 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  unfold n45_gamma
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- Theorem 298 (a) at `θ_s = 85°`: both margins are `≥ 1/50` for `0 < a ≤ 1`. -/
lemma n77_jj_margins_a {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (ha2 : 0.95 ≤ a) :
    1 / 50 ≤ n45_gamma * Real.sin (17 * π / 36) - a * Real.cos (17 * π / 36) ∧
      1 / 50 ≤ (1 + a) * Real.cos (17 * π / 36) - n45_gamma * Real.sin (17 * π / 36) := by
  obtain ⟨g1, g2⟩ := n77_jj_gamma_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  set y := π / 36 with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by simp only [y]; linarith
  have hc : Real.cos (17 * π / 36) = Real.sin y := by
    rw [← Real.sin_pi_div_two_sub]; congr 1; simp only [y]; ring
  have hsn : Real.sin (17 * π / 36) = Real.cos y := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; simp only [y]; ring
  rw [hc, hsn]
  have s1 : Real.sin y ≤ y := Real.sin_le hy0.le
  have s2 : y - y ^ 3 / 6 < Real.sin y := Real.sin_gt_sub_cube hy0
  have c1 : 1 - y ^ 2 / 2 ≤ Real.cos y := Real.one_sub_sq_div_two_le_cos
  have c2 : Real.cos y ≤ 1 := Real.cos_le_one y
  have hs0 : 0 ≤ Real.sin y := by linarith [show 0 ≤ y - y ^ 3 / 6 by nlinarith]
  constructor
  · nlinarith
  · nlinarith

/-- Theorem 298 (b) at `θ_s = ε + 20°`, `40° ≤ ε ≤ 60°`: both margins are `≥ 1/50`. -/
lemma n77_jj_margins_b {a ε : ℝ} (ha1 : a ≤ 1) (ha2 : 0.95 ≤ a) (h0 : 2 * π / 9 ≤ ε)
    (h1 : ε ≤ π / 3) :
    1 / 50 ≤ a * Real.cos (π / 9 + ε) - n45_gamma * Real.sin (π / 9 + ε) ∧
      1 / 50 ≤ n45_gamma * Real.sin (π / 9 + ε) := by
  obtain ⟨g1, g2⟩ := n77_jj_gamma_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  set y := π / 18 with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by simp only [y]; linarith
  have hc : Real.sin y ≤ Real.cos (π / 9 + ε) := by
    rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by simp only [y]; linarith)
      (by simp only [y]; linarith)
  have s2 : y - y ^ 3 / 6 < Real.sin y := Real.sin_gt_sub_cube hy0
  have hsn1 : Real.sin (π / 9 + ε) ≤ 1 := Real.sin_le_one _
  have hsn2 : Real.sin (π / 3) ≤ Real.sin (π / 9 + ε) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [Real.sin_pi_div_three] at hsn2
  have h3 : (1.7 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hy3 : y ^ 3 ≤ 0.18 ^ 3 := by
    have : y ≤ 0.18 := by simp only [y]; linarith
    gcongr
  constructor
  · nlinarith
  · nlinarith

/-- **Corollary 137 (i)** of v270. Uniformly for `0.95 ≤ a ≤ 1` and `40° ≤ arg x ≤ 60°`:
`K = i·P·e^{−πia}·I(a/b) = O(|x|)` and `F(z; q) = T_g·(1 + O(|x|)) + 1/(1 − 2z) + O(|x|)`.

Scope: `T_g = n76_h_Tg a W₀ x` with the analytic branch `W₀ = n76_h_W1 a` (the growing term
with `I((a−1)/b)` replaced by its main term `n67_u_M`; the closed form `T_grow` is not derived);
`F = n21_F (qOf x)`, `z = e^{2πia}`, `P = N33.n33_P x`, `I = n29_FI (π/18) x`. Theorem 298 (a)
is used at `θ_s = 85°` (the text: `84.5°`), (b) at `θ_s = ε + 20°` as in the text.
[formalises: v270 Corollary 137 (i with T_g unexpanded)] -/
theorem n77_jj_cor137_i :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.95 : ℝ) 1, ∀ x : ℂ, x ≠ 0 → 2 * π / 9 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      ‖I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)‖ ≤ C * ‖x‖ ∧
      ∃ η R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n76_h_W1 a) x * (1 + η) + 1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ C * ‖x‖ := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hε₀ : (0 : ℝ) < 2 * π / 9 := by positivity
  obtain ⟨C₈, x₈, hC₈, hx₈, h298⟩ := n76_thm298 (η₀ := 1 / 50) (by norm_num)
  obtain ⟨C₂, x₂, hx₂, h302⟩ := n77_jj_thm302
  set s₁ := Real.sin (min (2 * π / 9) 1)
  have hs1 : 0 < s₁ :=
    Real.sin_pos_of_pos_of_lt_pi (lt_min hε₀ one_pos) ((min_le_right _ _).trans_lt (by linarith))
  refine ⟨max (2 * C₈) (max (3 * |C₂| + 2 / (π * s₁)) (7 * C₈)), min (min x₈ x₂) s₁,
    lt_min (lt_min hx₈ hx₂) hs1, fun a ha x hx0 h0 h1 hxx ↦ ?_⟩
  obtain ⟨ha2, ha1⟩ := ha
  have ha0 : 0 < a := by linarith
  have hxn := norm_nonneg x
  obtain ⟨hxi, hsmall, hδb⟩ := n76_angle_facts hε₀ hx0 h0 h1 (hxx.trans (min_le_right _ _))
  have hx8 : ‖x‖ ≤ x₈ := hxx.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx2 : ‖x‖ ≤ x₂ := hxx.trans ((min_le_left _ _).trans (min_le_right _ _))
  -- Theorem 298 (a) and (b)
  have hA := (h298 x hx0 hx8 (by linarith) h1 (17 * π / 36 - arg x) (by linarith)
    (by linarith) (by linarith) a ha0 ha1).1
  rw [show 17 * π / 36 - arg x + arg x = 17 * π / 36 by ring] at hA
  obtain ⟨m1, m2⟩ := n77_jj_margins_a ha0 ha1 ha2
  have hJI := hA m1 m2
  have hB := (h298 x hx0 hx8 (by linarith) h1 (π / 9) (by positivity) (by linarith)
    (by linarith) a ha0 ha1).2
  obtain ⟨m3, m4⟩ := n77_jj_margins_b ha1 ha2 h0 h1
  have hJ := hB m3 m4
  set c := I * n33_P x * cexp (-(π * I * a)) with hc
  set z' := 1 / (1 - 2 * cexp (2 * π * I * a)) with hz'
  -- `K = O(|x|)`
  have hK : ‖c * n29_FI (π / 18) x (a / z9_b x)‖ ≤ 2 * C₈ * ‖x‖ := by
    have e : c * n29_FI (π / 18) x (a / z9_b x) =
        (c * n29_FJ (π / 18) x (a / z9_b x) - z') -
          (c * (n29_FJ (π / 18) x (a / z9_b x) - n29_FI (π / 18) x (a / z9_b x)) - z') := by
      ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith
  -- the strip form of Theorem Z
  obtain ⟨δ₁, δ₂, hF, hδ₁, hδ₂, hpT⟩ :=
    n77_jj_P358 hxi ha1 hsmall (by positivity : (0 : ℝ) < π / 18) hδb
  have hP : n21_P x = n33_P x := n21_m_P hxi
  -- the growing term
  have hT := h302 a ⟨ha2, ha1⟩ x hx0 (by linarith) h1 hx2 (π / 18) (by positivity)
    (by linarith)
  have hG : ‖-(c * n29_FI (π / 18) x ((a - 1) / z9_b x)) - n76_h_Tg a (n76_h_W1 a) x‖ ≤
      (|C₂| * ‖x‖) * ‖n76_h_Tg a (n76_h_W1 a) x‖ := by
    simp only [n76_h_Tg]
    rw [show -(c * n29_FI (π / 18) x ((a - 1) / z9_b x)) - -(c * n67_u_M a (n76_h_W1 a) x) =
      -(c * (n29_FI (π / 18) x ((a - 1) / z9_b x) - n67_u_M a (n76_h_W1 a) x)) by ring,
      norm_neg, norm_neg, norm_mul c, norm_mul c]
    have := le_abs_self C₂
    calc ‖c‖ * ‖n29_FI (π / 18) x ((a - 1) / z9_b x) - n67_u_M a (n76_h_W1 a) x‖ ≤
        ‖c‖ * (C₂ * ‖x‖ * ‖n67_u_M a (n76_h_W1 a) x‖) := by gcongr
      _ ≤ ‖c‖ * (|C₂| * ‖x‖ * ‖n67_u_M a (n76_h_W1 a) x‖) := by gcongr
      _ = _ := by ring
  have hsin0 : 0 ≤ Real.sin (arg x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hv2 : 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ≤ 2 := by
    have : Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      have : 0 ≤ π * Real.sin (arg x) / ‖x‖ := by positivity
      linarith
    linarith
  obtain ⟨η, hη, hηb⟩ := n76_h_absorb (by positivity) hG hδ₁ hv2
  have hlin := n76_h_exp_lin hε₀ hx0 h0 h1 (κ := 1) le_rfl
  rw [one_mul] at hlin
  have hpT1 : ‖n21_p x * cexp (π * I * (2 * a - 1) / x)‖ ≤ 1 := by
    rw [hpT]; apply Real.exp_le_one_iff.2
    have : 0 ≤ 2 * π * (1 - a) * Real.sin (arg x) / ‖x‖ := by
      have : 0 ≤ 1 - a := by linarith
      positivity
    linarith
  have hδ₂2 : ‖1 + δ₂‖ ≤ 3 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  set R := (c * n29_FJ (π / 18) x (a / z9_b x) - z') +
    n21_p x * cexp (π * I * (2 * a - 1) / x) * (c * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂)
  refine ⟨hK.trans ?_, η, R, ?_, ?_, ?_⟩
  · gcongr; exact le_max_left _ _
  · rw [← hη, hF, hP]
    simp only [R, c, z', n76_FI_upper hxi, n76_FJ_upper hxi]; ring
  · calc ‖η‖ ≤ 3 * (|C₂| * ‖x‖) + 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) := hηb
      _ ≤ 3 * (|C₂| * ‖x‖) + 2 * (‖x‖ / (π * s₁)) := by gcongr
      _ = (3 * |C₂| + 2 / (π * s₁)) * ‖x‖ := by ring
      _ ≤ _ := by gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
  · have hR : ‖R‖ ≤ 7 * C₈ * ‖x‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have h1' : ‖n21_p x * cexp (π * I * (2 * a - 1) / x)‖ *
          ‖c * n29_FI (π / 18) x (a / z9_b x)‖ * ‖1 + δ₂‖ ≤ 1 * (2 * C₈ * ‖x‖) * 3 := by
        gcongr
      linarith
    refine hR.trans ?_
    gcongr; exact (le_max_right _ _).trans (le_max_right _ _)

/-- **Corollary 137** of v270: (i) `n77_jj_cor137_i` and (ii) `n77_c_cor137_ii`.

Scope: as in the parts: `T_g` (and in (ii) `K`) unexpanded.
[formalises: v270 Corollary 137 (T_g and K unexpanded)] -/
theorem n77_jj_cor137 :
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.95 : ℝ) 1, ∀ x : ℂ, x ≠ 0 → 2 * π / 9 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      ‖I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)‖ ≤ C * ‖x‖ ∧
      ∃ η R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n76_h_W1 a) x * (1 + η) + 1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ C * ‖x‖) ∧
    ∀ {ε₀ a₂ : ℝ}, 0 < ε₀ → a₂ < 1 →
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
        ‖R‖ ≤ C * ‖x‖) :=
  ⟨n77_jj_cor137_i, fun hε₀ ha₂ ↦ n77_c_cor137_ii hε₀ ha₂⟩

end MockTheta.N77
