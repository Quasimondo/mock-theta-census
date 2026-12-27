module

public import MockTheta.N77Q12Rem
import Mathlib.Tactic

/-!
# The remainder on a contour with a one-bend right half (v280 Lemma P386 (3)(b))

* `n77_q12_f_far`: `|H̃_a·D_N|` on the far part of the swept region;
* `n77_q12_rem_bent`: `|∫_{Γ_γ} H̃_a·D_N| ≤ (2C/κ + 4K_B/κ)e^{−(log 2 − L(d)c₁)N}`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N43 MockTheta.N49 MockTheta.N62

/-- The quadratic exponent on the far part of the swept region. -/
def n77_q12_Q (ε ψ a rc κ u : ℝ) : ℝ :=
  Real.sin (2 * ψ - ε) * u ^ 2 + (2 * rc + 2 * π * |a|) * u + rc ^ 2 + 2 * π * |a| * rc +
    π ^ 2 / 4 + κ / 2 * (rc + u)

set_option maxHeartbeats 400000 in
-- the far estimate combines several bounds in one declaration
/-- **`H̃_a·D_N` on the far part of the swept region.** -/
theorem n77_q12_f_far {x : ℂ} {a κ γ0 ψ rc uc X0 K1 θm : ℝ}
    (hB : n77_q12_BH x a κ γ0 ψ rc uc X0 K1 θm) (hX : n77_q12_XS x X0 K1) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdX : d ≤ X0 - c₁) (hLc : n77_m9_L d * c₁ ≤ κ / 2) {c u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hu : 0 < u) (hu1 : rc + X0 ≤ u * Real.cos ψ) (hu2 : 2 * (1 + K1) * rc ≤ K1 * (u * Real.cos ψ))
    {s : ℂ}
    (hs : 2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) + (u : ℂ) * n77_q12_E ψ) :
    ‖n77_m9_H x (a + 1) s * n43_D (n62_s_t x) (I * n62_s_t x * s) N‖ ≤
      n77_q12_KB rc uc θm * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
        Real.exp (n77_q12_Q (arg x) ψ a rc κ u / ‖n62_s_t x‖) := by
  obtain ⟨hg, hγ, hψ, hθ, hs1, hs2, hs3, hK1, hK1a, hK1b, -, -, -⟩ := hB
  obtain ⟨hx0, hx4, harg, hneg, hxK⟩ := hX
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := id hg
  have hpi := Real.pi_gt_three
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  have hθc : 0 < Real.cos θm := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_nonneg γ0).trans hγ], hθ⟩
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 g4.le
  have hcr1 : c * rc ≤ rc := by
    have := mul_le_mul_of_nonneg_right hc1 g4.le; linarith
  have hs1' := Real.neg_one_le_sin (arg x - γ0)
  have hc1' := Real.neg_one_le_cos (arg x - γ0)
  have hcs1 : -rc ≤ c * rc * Real.cos (arg x - γ0) := by
    have := mul_nonneg hcr (by linarith : 0 ≤ Real.cos (arg x - γ0) + 1); linarith
  have hss1 : c * rc * Real.sin (arg x - γ0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcr g1
  have hss2 : -rc ≤ c * rc * Real.sin (arg x - γ0) := by
    have := mul_nonneg hcr (by linarith : 0 ≤ Real.sin (arg x - γ0) + 1); linarith
  have hre : X0 ≤ (2 * π * x * s).re := by rw [hs, n77_q12_lin_re]; linarith
  have hY : (2 * π * x * s).im ≤ 0 := by
    rw [hs, n77_q12_lin_im]
    have := mul_nonpos_of_nonneg_of_nonpos hu.le g2.le; linarith
  have hK' : -(2 * π * x * s).im ≤ K1 * (2 * π * x * s).re := by
    rw [hs, n77_q12_lin_im, n77_q12_lin_re]
    have p1 := mul_le_mul_of_nonneg_left hK1b hu.le
    have p2 := mul_le_mul_of_nonneg_left hcs1 hK1.le
    linarith
  have harw : arg (2 * π * x * s) < arg x / 2 := by
    have hφ : |arg x / 2| ≤ π / 2 := by
      have := abs_le.1 harg
      exact abs_le.2 ⟨by linarith only [this.1, hpi], by linarith only [this.2, hpi]⟩
    refine n77_q12_arg_lt (lt_of_lt_of_le g6 hre) hφ ?_
    rw [hs, n77_q12_rot_im, show arg x - γ0 - arg x / 2 = arg x / 2 - γ0 by ring]
    have := mul_nonpos_of_nonneg_of_nonpos hcr hs1.le
    have := mul_neg_of_pos_of_neg hu hs2
    linarith
  have hcone := n77_q12_cone_s hx0 hcr hu.le hγ hψ hθ.le hs
  have hH := n77_q12_H_right (x := x) (s := s) (X0 := X0) (K1 := K1) (θm := θm) hx0 hx4 harg
    hneg g6 hK1.le hxK hθc hcone hre hY hK' harw a
  have hw0 : ‖((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0)‖ ≤ rc := by
    rw [norm_mul, n77_q12_E_norm, Complex.norm_real, Real.norm_of_nonneg hcr]; linarith
  have hfar := n77_q12_far (ε := arg x) (ψ := ψ) (a := a) hu.le hw0 (by rw [← hs]; linarith)
  rw [← hs] at hfar
  have hD := (n77_q12_D_W hg hx0 hd0 hd1 hN hdX hc0 hc1 hu.le hs).1
  have hKR : 2 * Real.exp (1 + 63 * π) * n77_m9_cK θm ≤ n77_q12_KB rc uc θm := by
    unfold n77_q12_KB; have := n77_m9_cK_pos hθc
    nlinarith [Real.exp_pos (1 + 42 * π * Real.exp ((rc + uc) / 2) / (1 / 2))]
  have hc₁ : 0 ≤ c₁ := le_trans (by positivity) hN
  have hL := (n77_m9_L_pos hd0 hd1).le
  rw [norm_mul]
  calc _ ≤ n77_q12_KB rc uc θm * Real.exp ((Real.sin (2 * ψ - arg x) * u ^ 2 +
        (2 * rc + 2 * π * |a|) * u + rc ^ 2 + 2 * π * |a| * rc + π ^ 2 / 4) / ‖n62_s_t x‖) *
        Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N) +
          n77_m9_L d * c₁ * ((c * rc + u) / ‖n62_s_t x‖)) := by
        refine mul_le_mul (hH.trans ?_) hD (norm_nonneg _)
          (mul_nonneg (n77_q12_KB_pos hθc).le (Real.exp_pos _).le)
        exact mul_le_mul hKR (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hfar htn.le))
          (Real.exp_pos _).le (n77_q12_KB_pos hθc).le
    _ ≤ _ := by
        have hKB := (n77_q12_KB_pos (rc := rc) (uc := uc) hθc).le
        rw [mul_assoc, ← Real.exp_add, mul_assoc (n77_q12_KB rc uc θm), ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hKB
        unfold n77_q12_Q
        have h1 : n77_m9_L d * c₁ * ((c * rc + u) / ‖n62_s_t x‖) ≤
            κ / 2 * ((rc + u) / ‖n62_s_t x‖) := by
          have : (c * rc + u) / ‖n62_s_t x‖ ≤ (rc + u) / ‖n62_s_t x‖ :=
            div_le_div_of_nonneg_right (by linarith) htn.le
          have h0 : 0 ≤ (c * rc + u) / ‖n62_s_t x‖ := by positivity
          have hk : 0 ≤ κ / 2 := by linarith [mul_nonneg hL hc₁]
          calc n77_m9_L d * c₁ * ((c * rc + u) / ‖n62_s_t x‖)
              ≤ κ / 2 * ((c * rc + u) / ‖n62_s_t x‖) := mul_le_mul_of_nonneg_right hLc h0
            _ ≤ _ := mul_le_mul_of_nonneg_left this hk
        have e : (Real.sin (2 * ψ - arg x) * u ^ 2 + (2 * rc + 2 * π * |a|) * u + rc ^ 2 +
            2 * π * |a| * rc + π ^ 2 / 4 + κ / 2 * (rc + u)) / ‖n62_s_t x‖ =
            (Real.sin (2 * ψ - arg x) * u ^ 2 + (2 * rc + 2 * π * |a|) * u + rc ^ 2 +
            2 * π * |a| * rc + π ^ 2 / 4) / ‖n62_s_t x‖ + κ / 2 * ((rc + u) / ‖n62_s_t x‖) := by
          ring
        rw [e]; linarith

end MockTheta.N77
