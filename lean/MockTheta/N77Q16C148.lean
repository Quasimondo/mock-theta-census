module

public import MockTheta.N77Q16Refl
import Mathlib.Tactic

/-!
# v280 Corollary 148 for `ψ₀*`; Corollary 148 whole

* `n77_q16_psi0_cut`: the `ψ₀*` formula of the v12 Corollary with the cut-plane `J`;
* `n77_q16_PI_B1`: `P q^{1/2} I(b + 1/(2b)) = −i q^{1/4}(κ/2)𝓑₁` above the axis;
* `n77_q16_cor148_one_psi0`, `n77_q16_cor148_two_psi0` (tagged), and the whole (1), (2) and
  Corollary 148 with the `ψ₁*` formulas `n77_q15_cor148_one`, `n77_q15_cor148_two`.
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
  QSeries.Modular
open scoped Real Nat QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N24 MockTheta.N29 MockTheta.N33 MockTheta.N62

lemma n77_q16_d0 {x : ℂ} (hx : 0 < x.im) :
    0 < n33_d0 x ∧ n33_d0 x < π / 2 - arg (z9_b x) := by
  have hs : x ∈ slitPlane := by rw [mem_slitPlane_iff]; right; exact hx.ne'
  obtain ⟨h0, h1⟩ := n33_d0_adm hs
  exact ⟨h0, lt_of_lt_of_le h1 (by have := le_abs_self (arg (z9_b x)); linarith)⟩

/-- The `ψ₀*` formula of the v12 Corollary with the cut-plane `J` (`Im x > 0`). -/
lemma n77_q16_psi0_cut {x : ℂ} (hx : 0 < x.im) :
    qOf x * n21_F (qOf x) (-qOf x) = n77_q16_GJ x -
      I * qOf (x / 4) * (n24_kappa x / 2) * (n24_B1 x * (n21_p x * n21_W (n21_p x) (n21_p x ^ 2)) +
        n24_B3 x * n21_W (n21_p x) 1) := by
  obtain ⟨h0, h1⟩ := n77_q16_d0 hx
  have hJ : n33_FJ x (z9_b x + 1 / (2 * z9_b x)) =
      n21_J x (n33_d0 x) (z9_b x + 1 / (2 * z9_b x)) := by
    rw [n33_FJ, n29_FJ, ite_eq_left hx]
  have hPP : n33_P x = n21_P x := (n21_m_P hx).symm
  rw [n77_q16_GJ, hJ, hPP]; exact n77_q15_cor12_psi0 hx h0 h1

/-- `P q^{1/2} I(b + 1/(2b)) = −i q^{1/4}(κ/2)𝓑₁` (`Im x > 0`). -/
theorem n77_q16_PI_B1 {x : ℂ} (hx : 0 < x.im) :
    n33_P x * qOf (x / 2) * n33_FI x (z9_b x + 1 / (2 * z9_b x)) =
      -I * qOf (x / 4) * (n24_kappa x / 2) * n24_B1 x := by
  obtain ⟨h0, h1⟩ := n77_q16_d0 hx
  obtain ⟨-, -, hB1, -, hk⟩ := n24_thmC_special hx h0 h1
  have hI : n33_FI x (z9_b x + 1 / (2 * z9_b x)) =
      n21_I x (n33_d0 x) (z9_b x + 1 / (2 * z9_b x)) := by
    rw [n33_FI, n29_FI, ite_eq_left hx]
  have hPP : n33_P x = n21_P x := (n21_m_P hx).symm
  have hP := n21_P_ne hx
  have hk' : n21_P x * (n21_c x * qOf (-1 / x / 16)) = n24_kappa x / 2 := by
    rw [hk]; field_simp
  have hq4 : qOf (x / 2) * qOf (-x / 4) = qOf (x / 4) := by
    unfold qOf; rw [← Complex.exp_add]; congr 1; ring
  rw [hI, hB1, hPP]
  linear_combination (-I * n24_B1 x) * qOf (x / 2) * qOf (-x / 4) * hk' -
    I * (n24_kappa x / 2) * n24_B1 x * hq4

lemma n77_q16_disc {t : ℂ} (ht0 : t ≠ 0) {R : ℝ} (htR : ‖t‖ < R) :
    cexp (-(arg t * I)) * t ∈ borelDisc R := by
  have hn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have hrot : cexp (-(arg t * I)) * t = (‖t‖ : ℂ) := by
    have e := norm_mul_exp_arg_mul_I t
    conv_lhs => arg 2; rw [← e]
    rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [hrot, mem_borelDisc_iff, ← ofReal_inv, ofReal_re]
  rw [one_div]; exact inv_strictAnti₀ hn htR

/-- **v280 Corollary 148 (1) for `ψ₀*`**: there are `R > 0` and the Borel transform `B₀` of `Φ₀`
(continued to the strips around the rays `[−164°, −19°]`) such that for `0 < |t| < R`,
`−90° < arg t ≤ −19°` (`x = it/2π`, `q = e(x)`, `p = e(−1/(2x))`):
`ψ₀*(q) = 𝒮_{arg t}[B₀](t) − i q^{1/4}(κ/2)[𝓑₁·p·W₃(p) + 𝓑₃·W(p)]`.
Scope: `ψ₀*(q) = q·Ψ(−q)` is `qOf x * n21_F q (−q)`; the Borel transform is the one of
Theorem 316 (1) for `ψ₀*` (`n77_q16_thm316_one_J0`).
[formalises: v280 Corollary 148 (1, the ψ₀* formula)] -/
theorem n77_q16_cor148_one_psi0 :
    ∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc (n77_m9_deg (-164)) (n77_m9_deg (-19)),
        cexp (-(θ * I)) * ξ ∈ borelStrip ρ} ∧
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n62_s_a0 k * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < R → -(π / 2) < arg t → arg t ≤ n77_m9_deg (-19) →
        qOf (I * t / (2 * π)) * n21_F (qOf (I * t / (2 * π))) (-qOf (I * t / (2 * π))) =
          borelSum (arg t) B t - I * qOf (I * t / (2 * π) / 4) * (n24_kappa (I * t / (2 * π)) / 2) *
            (n24_B1 (I * t / (2 * π)) * (n21_p (I * t / (2 * π)) *
              n21_W (n21_p (I * t / (2 * π))) (n21_p (I * t / (2 * π)) ^ 2)) +
            n24_B3 (I * t / (2 * π)) * n21_W (n21_p (I * t / (2 * π))) 1) := by
  have hpi := Real.pi_pos
  obtain ⟨A, σ, R, hA, hσ, hR, B, hBd, hBs, -, hBe⟩ := n77_q16_thm316_one_J0
  refine ⟨R, σ⁻¹, hR, inv_pos.2 hσ, B, hBd, hBs, fun t ht0 htR h1 h2 ↦ ?_⟩
  have hd : n77_m9_deg (-19) < π / 2 := by unfold n77_m9_deg; push_cast; linarith
  have e := hBe (arg t) ⟨by unfold n77_m9_deg; push_cast; linarith, h2⟩ t (n77_q16_disc ht0 htR)
  rw [n77_q16_psi0_cut (n77_q15_im_pos ht0 h1 (h2.trans_lt hd)), e]

/-- **v280 Corollary 148 (2) for `ψ₀*`**: there are `R > 0` and the Borel transform `B₀` of `Φ₀`
(continued to the strips around the rays `[−16°, −10.5°]`) such that for `0 < |t| < R`,
`−16° ≤ arg t ≤ −10.5°`: `ψ₀*(q) = 𝒮_{arg t}[B₀](t) − i q^{1/4}(κ/2)[𝓑₁(1 + p·W₃(p)) + 𝓑₃·W(p)]`.
Scope: `ψ₀*(q) = qOf x * n21_F q (−q)`; the Borel transform is the one of Theorem 316 (1) for
`ψ₀*` (`n77_q16_thm316_one_JI0`).
[formalises: v280 Corollary 148 (2, the ψ₀* formula)] -/
theorem n77_q16_cor148_two_psi0 :
    ∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc (n77_m9_deg (-16)) (n77_q10_hd (-21)),
        cexp (-(θ * I)) * ξ ∈ borelStrip ρ} ∧
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n62_s_a0 k * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < R → n77_m9_deg (-16) ≤ arg t → arg t ≤ n77_q10_hd (-21) →
        qOf (I * t / (2 * π)) * n21_F (qOf (I * t / (2 * π))) (-qOf (I * t / (2 * π))) =
          borelSum (arg t) B t - I * qOf (I * t / (2 * π) / 4) * (n24_kappa (I * t / (2 * π)) / 2) *
            (n24_B1 (I * t / (2 * π)) * (1 + n21_p (I * t / (2 * π)) *
              n21_W (n21_p (I * t / (2 * π))) (n21_p (I * t / (2 * π)) ^ 2)) +
            n24_B3 (I * t / (2 * π)) * n21_W (n21_p (I * t / (2 * π))) 1) := by
  have hpi := Real.pi_pos
  obtain ⟨A, σ, R, hA, hσ, hR, B, hBd, hBs, -, hBe⟩ := n77_q16_thm316_one_JI0
  refine ⟨R, σ⁻¹, hR, inv_pos.2 hσ, B, hBd, hBs, fun t ht0 htR h1 h2 ↦ ?_⟩
  have e := hBe (arg t) ⟨h1, h2⟩ t (n77_q16_disc ht0 htR)
  unfold n77_m9_deg at h1; unfold n77_q10_hd at h2; push_cast at h1 h2
  have him := n77_q15_im_pos ht0 (by linarith) (by linarith)
  rw [n77_q16_psi0_cut him, ← e]
  have hI := n77_q16_PI_B1 him
  rw [n77_q16_GJ, n77_q16_GJI]
  linear_combination hI

/-- **v280 Corollary 148 (1)**: the `ψ₁*` and the `ψ₀*` three-sector formulas.
Scope: as in `n77_q15_cor148_one` and `n77_q16_cor148_one_psi0`.
[formalises: v280 Corollary 148 (1)] -/
theorem n77_q16_cor148_one :
    (∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc (n77_m9_deg (-164)) (n77_m9_deg (-19)),
        cexp (-(θ * I)) * ξ ∈ borelStrip ρ} ∧
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (-1) * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < R → -(π / 2) < arg t → arg t ≤ n77_m9_deg (-19) →
        n21_F (qOf (I * t / (2 * π))) (-1) = borelSum (arg t) B t +
          n24_kappa (I * t / (2 * π)) / 2 *
            (n24_B2 (I * t / (2 * π)) * (n21_p (I * t / (2 * π)) *
              n21_W (n21_p (I * t / (2 * π))) (n21_p (I * t / (2 * π)) ^ 2)) -
            n24_B4 (I * t / (2 * π)) * n21_W (n21_p (I * t / (2 * π))) 1)) ∧
    (∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc (n77_m9_deg (-164)) (n77_m9_deg (-19)),
        cexp (-(θ * I)) * ξ ∈ borelStrip ρ} ∧
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n62_s_a0 k * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < R → -(π / 2) < arg t → arg t ≤ n77_m9_deg (-19) →
        qOf (I * t / (2 * π)) * n21_F (qOf (I * t / (2 * π))) (-qOf (I * t / (2 * π))) =
          borelSum (arg t) B t - I * qOf (I * t / (2 * π) / 4) * (n24_kappa (I * t / (2 * π)) / 2) *
            (n24_B1 (I * t / (2 * π)) * (n21_p (I * t / (2 * π)) *
              n21_W (n21_p (I * t / (2 * π))) (n21_p (I * t / (2 * π)) ^ 2)) +
            n24_B3 (I * t / (2 * π)) * n21_W (n21_p (I * t / (2 * π))) 1)) :=
  ⟨n77_q15_cor148_one, n77_q16_cor148_one_psi0⟩

/-- **v280 Corollary 148 (2)**: the `ψ₁*` and the `ψ₀*` central-sector formulas.
Scope: as in `n77_q15_cor148_two` and `n77_q16_cor148_two_psi0`.
[formalises: v280 Corollary 148 (2)] -/
theorem n77_q16_cor148_two :
    (∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc (n77_m9_deg (-16)) (n77_q10_hd (-21)),
        cexp (-(θ * I)) * ξ ∈ borelStrip ρ} ∧
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (-1) * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < R → n77_m9_deg (-16) ≤ arg t → arg t ≤ n77_q10_hd (-21) →
        n21_F (qOf (I * t / (2 * π))) (-1) = borelSum (arg t) B t +
          n24_kappa (I * t / (2 * π)) / 2 *
            (n24_B2 (I * t / (2 * π)) * (1 + n21_p (I * t / (2 * π)) *
              n21_W (n21_p (I * t / (2 * π))) (n21_p (I * t / (2 * π)) ^ 2)) -
            n24_B4 (I * t / (2 * π)) * n21_W (n21_p (I * t / (2 * π))) 1)) ∧
    (∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc (n77_m9_deg (-16)) (n77_q10_hd (-21)),
        cexp (-(θ * I)) * ξ ∈ borelStrip ρ} ∧
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n62_s_a0 k * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < R → n77_m9_deg (-16) ≤ arg t → arg t ≤ n77_q10_hd (-21) →
        qOf (I * t / (2 * π)) * n21_F (qOf (I * t / (2 * π))) (-qOf (I * t / (2 * π))) =
          borelSum (arg t) B t - I * qOf (I * t / (2 * π) / 4) * (n24_kappa (I * t / (2 * π)) / 2) *
            (n24_B1 (I * t / (2 * π)) * (1 + n21_p (I * t / (2 * π)) *
              n21_W (n21_p (I * t / (2 * π))) (n21_p (I * t / (2 * π)) ^ 2)) +
            n24_B3 (I * t / (2 * π)) * n21_W (n21_p (I * t / (2 * π))) 1)) :=
  ⟨n77_q15_cor148_two, n77_q16_cor148_two_psi0⟩

/-- **v280 Corollary 148**: parts (1) and (2) for `ψ₁*` and `ψ₀*`.
Scope: as in the parts.
[formalises: v280 Corollary 148] -/
theorem n77_q16_cor148 :
    ((∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc (n77_m9_deg (-164)) (n77_m9_deg (-19)),
        cexp (-(θ * I)) * ξ ∈ borelStrip ρ} ∧
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (-1) * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < R → -(π / 2) < arg t → arg t ≤ n77_m9_deg (-19) →
        n21_F (qOf (I * t / (2 * π))) (-1) = borelSum (arg t) B t +
          n24_kappa (I * t / (2 * π)) / 2 *
            (n24_B2 (I * t / (2 * π)) * (n21_p (I * t / (2 * π)) *
              n21_W (n21_p (I * t / (2 * π))) (n21_p (I * t / (2 * π)) ^ 2)) -
            n24_B4 (I * t / (2 * π)) * n21_W (n21_p (I * t / (2 * π))) 1)) ∧
    (∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc (n77_m9_deg (-164)) (n77_m9_deg (-19)),
        cexp (-(θ * I)) * ξ ∈ borelStrip ρ} ∧
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n62_s_a0 k * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < R → -(π / 2) < arg t → arg t ≤ n77_m9_deg (-19) →
        qOf (I * t / (2 * π)) * n21_F (qOf (I * t / (2 * π))) (-qOf (I * t / (2 * π))) =
          borelSum (arg t) B t - I * qOf (I * t / (2 * π) / 4) * (n24_kappa (I * t / (2 * π)) / 2) *
            (n24_B1 (I * t / (2 * π)) * (n21_p (I * t / (2 * π)) *
              n21_W (n21_p (I * t / (2 * π))) (n21_p (I * t / (2 * π)) ^ 2)) +
            n24_B3 (I * t / (2 * π)) * n21_W (n21_p (I * t / (2 * π))) 1))) ∧
    ((∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc (n77_m9_deg (-16)) (n77_q10_hd (-21)),
        cexp (-(θ * I)) * ξ ∈ borelStrip ρ} ∧
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (-1) * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < R → n77_m9_deg (-16) ≤ arg t → arg t ≤ n77_q10_hd (-21) →
        n21_F (qOf (I * t / (2 * π))) (-1) = borelSum (arg t) B t +
          n24_kappa (I * t / (2 * π)) / 2 *
            (n24_B2 (I * t / (2 * π)) * (1 + n21_p (I * t / (2 * π)) *
              n21_W (n21_p (I * t / (2 * π))) (n21_p (I * t / (2 * π)) ^ 2)) -
            n24_B4 (I * t / (2 * π)) * n21_W (n21_p (I * t / (2 * π))) 1)) ∧
    (∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧ ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc (n77_m9_deg (-16)) (n77_q10_hd (-21)),
        cexp (-(θ * I)) * ξ ∈ borelStrip ρ} ∧
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n62_s_a0 k * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < R → n77_m9_deg (-16) ≤ arg t → arg t ≤ n77_q10_hd (-21) →
        qOf (I * t / (2 * π)) * n21_F (qOf (I * t / (2 * π))) (-qOf (I * t / (2 * π))) =
          borelSum (arg t) B t - I * qOf (I * t / (2 * π) / 4) * (n24_kappa (I * t / (2 * π)) / 2) *
            (n24_B1 (I * t / (2 * π)) * (1 + n21_p (I * t / (2 * π)) *
              n21_W (n21_p (I * t / (2 * π))) (n21_p (I * t / (2 * π)) ^ 2)) +
            n24_B3 (I * t / (2 * π)) * n21_W (n21_p (I * t / (2 * π))) 1))) :=
  ⟨n77_q16_cor148_one, n77_q16_cor148_two⟩

end MockTheta.N77
