module

public import MockTheta.N77EGS6
public import MockTheta.N76SK
public import MockTheta.N71GP270K
import Mathlib.Tactic

/-!
# v225 Lemma P286, step 5: the line condition on the lifts of `[0, v]`

`n77_e_GeomLift_of`: for a Morse coordinate with values in `G″` and `ρ ≥ 0.3975`, the points of
the two lifts of `[0, γe^{iφ}]` have `ℓ_φ > 0.004` (by (K), Lemma P285 (d): there
`f(u) = (y²/2)e^{iφ} ∈ Y⁽¹⁾_φ`), so they are good (`n77_e_good`) and satisfy the line condition
of Lemma P268 (c) with `ℓ = 0.002`. With step 6 (`n77_e_S6_of`): `n77_e_S6_holds`.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N76

/-- `ℓ_φ(u) = −Im(ûe^{−iφ})`. -/
lemma n77_e_ell_eq (σ : ℝ) (u : ℂ) :
    n76_ss_ell σ u = -((u + π / 2) * cexp (-((Real.arctan σ : ℝ) * I))).im := by
  rw [n71_gp_im_rot, n76_ss_ell, Real.sin_arctan, Real.cos_arctan]
  ring

/-- Points of `G″` with `ℓ_φ ≥ 0.002` are good. -/
lemma n77_e_good_of_Gpp {σ : ℝ} {u : ℂ} (hu : u ∈ n76_kk_Gpp) (hℓ : 0.002 ≤ n76_ss_ell σ u) :
    n77_e_good σ u := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  refine ⟨?_, ?_, ?_, ?_, by rw [← n77_e_ell_eq]; exact hℓ⟩ <;>
    simp only [add_re, add_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im, add_zero] <;>
    linarith

/-- The line condition on the lifts of `[0, v]` (`ℓ = 0.002`), from (K). -/
theorem n77_e_GeomLift_of {ρ : ℝ} (hρ : 0.3975 ≤ ρ) (M : n77_e_MorseInv ρ) :
    n77_e_GeomLift M := by
  refine ⟨0.002, by norm_num, fun σ hσ0 hσ1 y hy ↦ ?_⟩
  set s : ℂ := y * cexp ((Real.arctan σ / 2 : ℝ) * I) with hs
  have hγ := n76_ss_gam_lt hσ0 hσ1
  have hγ0 := n76_ss_gam_nonneg σ
  have hsn : ‖s‖ = |y| := by
    rw [hs, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hball : s ∈ ball (0 : ℂ) √(2 * ρ) := by
    rw [mem_ball_zero_iff, hsn]
    exact hy.trans_lt (Real.sqrt_lt_sqrt (by linarith) (by linarith))
  have hG := M.mapsTo hball
  have hσpos : 0 < σ := by linarith
  have hm : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hm1 : √(1 + σ ^ 2) ≤ 1 + σ := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  suffices hℓ : 0.002 ≤ n76_ss_ell σ (M.u s) from
    (n77_e_good_spec hσ0 (n77_e_good_of_Gpp hG hℓ)).2
  rcases eq_or_ne y 0 with hy0 | hy0
  · have : s = 0 := by rw [hs, hy0]; simp
    rw [this, M.zero, n76_ss_ell, Real.sin_arctan, Real.cos_arctan]
    have hpi := Real.pi_gt_three
    simp only [add_re, add_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im, zero_mul,
      sub_zero]
    rw [show (-(π / 6) + π / 2) * (σ / √(1 + σ ^ 2)) - (0 + 0 / 2) * (1 / √(1 + σ ^ 2)) =
      π / 3 * σ / √(1 + σ ^ 2) by ring, le_div_iff₀ hm]
    nlinarith
  by_contra hlt
  push_neg at hlt
  have hK := n76_lemP285_d hσ0 hσ1 (u := M.u s)
    ⟨hG.1.le, hG.2.1.le, hG.2.2.1.le, hG.2.2.2.le⟩ (by norm_num at hlt ⊢; linarith)
  apply hK
  have hf : n71_fi (M.u s) = ((y ^ 2 / 2 : ℝ) : ℂ) * cexp ((Real.arctan σ : ℝ) * I) := by
    rw [M.eq s hball, hs, mul_pow, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  have hφ : 0 < Real.arctan σ ∧ Real.arctan σ < π / 2 :=
    ⟨Real.arctan_pos.2 hσpos, Real.arctan_lt_pi_div_two σ⟩
  have hy2 : 0 < y ^ 2 / 2 := by positivity
  refine Or.inl ⟨?_, ?_, ?_, ?_⟩
  · rw [hf]; exact mul_ne_zero (by exact_mod_cast hy2.ne') (Complex.exp_ne_zero _)
  · rw [hf, n71_gp_arg_polar hy2 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  · rw [hf, n71_gp_arg_polar hy2 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    exact hφ.2.le
  · rw [n76_ss_rot, hf, mul_left_comm, ← Complex.exp_add,
      show -((Real.arctan σ : ℝ) : ℂ) * I + (Real.arctan σ : ℝ) * I = 0 by ring,
      Complex.exp_zero, mul_one, ofReal_re]
    have : y ^ 2 ≤ 2 * n76_ss_gam σ := by
      have h := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
      rwa [Real.sq_sqrt (by linarith)] at h
    linarith

/-- Step 6 of the proof of Lemma P286 for the Morse coordinate of Lemma P281 (b) of v222. -/
theorem n77_e_S6_holds : n77_e_S6 n77_e_M :=
  n77_e_S6_of (by norm_num) n77_e_M (n77_e_GeomLift_of (by norm_num) n77_e_M)

end MockTheta.N77
