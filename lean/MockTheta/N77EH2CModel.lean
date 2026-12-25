module

public import MockTheta.N77EHReal
public import QSeries.Analytic.StarPrimitive
import Mathlib.Tactic

/-!
# v225, Lemma P286, steps 5–6: the model `𝔐` is holomorphic on `{û ∈ D_φ}` and bounded there

* `n77_e_hgp2c_model_diff`: `𝔐 = n71_e_model τ φ` (`τ = n71_tau t σ`, `φ = arctan σ`) is holomorphic
  on the convex open set `{u : û ∈ D_φ}` (`û = u + π/2`), from Lemma P268 (b)
  (`N52.n52_rot_B_diff`) and the holomorphy of `A = V210.Aamp`, `Φ̂ = V211.PhiW` for
  `0 < Re û < 2π`;
* `n77_e_hgp2c_prim`: `𝔐` has a primitive on that set
  (`QSeries.Analytic.exists_primitive_of_convex`);
* `n77_e_hgp2c_model_le`: on the good points (`n77_e_good`),
  `|𝔐(u)| ≤ C·|e^{A₁/τ}|·e^{−g(u)/|τ|}` for `0 < t ≤ 1/21`, `0.35 ≤ σ ≤ 20` (`|A(û)|` is bounded on
  the rectangle `n77_e_hgp2c_R` of the good points by compactness,
  `|e^{Φ̂(û)/τ}| = |e^{A₁/τ}|e^{−g/|τ|}`
  and `|𝔅_φ(û)| ≤ C_ℓ` by Lemma P268 (c) with `ℓ = 0.002`);
* `n77_e_hgp2c_g_lip`: `g(w) ≥ g(u) − K|w − u|` on that rectangle (`|f′|` is bounded there);
* `n77_e_hgp2c_deriv_le`: `|u′(𝗌)|` is bounded on `|𝗌| ≤ 0.979` for the Morse coordinate with
  `ρ ≥ 0.482`.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N75 MockTheta.N76

/-- The rectangle `0.03 ≤ Re û ≤ 2.33`, `−1.2 ≤ Im û ≤ 1.21` (`û = u + π/2`) of the good
points. -/
def n77_e_hgp2c_R : Set ℂ :=
  {u | 0.03 ≤ (u + π / 2).re ∧ (u + π / 2).re ≤ 2.33 ∧ -1.2 ≤ (u + π / 2).im ∧
    (u + π / 2).im ≤ 1.21}

lemma n77_e_hgp2c_good_R {σ : ℝ} {u : ℂ} (h : n77_e_good σ u) : u ∈ n77_e_hgp2c_R :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

lemma n77_e_hgp2c_re (u : ℂ) : (u + π / 2).re = u.re + π / 2 := by simp

lemma n77_e_hgp2c_im (u : ℂ) : (u + π / 2).im = u.im := by simp

lemma n77_e_hgp2c_R_compact : IsCompact n77_e_hgp2c_R := by
  have hc : Continuous fun u : ℂ ↦ u + π / 2 := by fun_prop
  have hcl : IsClosed n77_e_hgp2c_R := by
    unfold n77_e_hgp2c_R
    exact ((isClosed_le continuous_const (continuous_re.comp hc)).inter
      ((isClosed_le (continuous_re.comp hc) continuous_const).inter
      ((isClosed_le continuous_const (continuous_im.comp hc)).inter
      (isClosed_le (continuous_im.comp hc) continuous_const))))
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨4, fun u hu ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hu
  rw [n77_e_hgp2c_re] at h1 h2
  rw [n77_e_hgp2c_im] at h3 h4
  have hpi := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
  have e1 : |u.re| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have e2 : |u.im| ≤ 1.21 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

lemma n77_e_hgp2c_R_convex : Convex ℝ n77_e_hgp2c_R := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨y1, y2, y3, y4⟩ := hy
  rw [n77_e_hgp2c_re] at x1 x2 y1 y2
  rw [n77_e_hgp2c_im] at x3 x4 y3 y4
  have hre : (a • x + b • y + π / 2).re = a * (x.re + π / 2) + b * (y.re + π / 2) := by
    rw [n77_e_hgp2c_re]; simp only [add_re, Complex.real_smul, re_ofReal_mul]
    linear_combination (π / 2) * hab.symm
  have him : (a • x + b • y + π / 2).im = a * x.im + b * y.im := by
    rw [n77_e_hgp2c_im]; simp only [add_im, Complex.real_smul, im_ofReal_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hre]; nlinarith
  · rw [hre]; nlinarith
  · rw [him]; nlinarith
  · rw [him]; nlinarith

lemma n77_e_hgp2c_slit {u : ℂ} (hu : u ∈ n77_e_hgp2c_R) : 1 - cexp (I * (u + π / 2)) ∈ slitPlane :=
  N52.n52_rot_slit (by linarith [hu.1]) (by linarith [hu.2.1, Real.pi_gt_three])

/-- `|A(û)| ≤ C_A` on the rectangle. -/
lemma n77_e_hgp2c_Aamp_le :
    ∃ CA : ℝ, 0 ≤ CA ∧ ∀ u ∈ n77_e_hgp2c_R, ‖V210.Aamp (u + π / 2)‖ ≤ CA := by
  have hc : ContinuousOn (fun u : ℂ ↦ V210.Aamp (u + π / 2)) n77_e_hgp2c_R := fun u hu ↦
    ((V211.differentiableAt_Aamp' (n77_e_hgp2c_slit hu)).comp (f := fun u : ℂ ↦ u + π / 2) u
      (by fun_prop)).continuousAt.continuousWithinAt
  obtain ⟨CA, hCA⟩ := n77_e_hgp2c_R_compact.exists_bound_of_continuousOn hc
  exact ⟨max CA 0, le_max_right _ _, fun u hu ↦ (hCA u hu).trans (le_max_left _ _)⟩

/-- `φ = arctan σ` lies in `(0, π/2)` and `sin φ > 0` for `σ > 0`. -/
lemma n77_e_hgp2c_phi {σ : ℝ} (hσ : 0 < σ) :
    0 < Real.arctan σ ∧ Real.arctan σ < π / 2 ∧ 0 < Real.sin (Real.arctan σ) := by
  have h0 : 0 < Real.arctan σ := Real.arctan_pos.2 hσ
  have h1 := Real.arctan_lt_pi_div_two σ
  exact ⟨h0, h1, Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])⟩

lemma n77_e_hgp2c_norm_tau_pos {t : ℝ} (ht : 0 < t) (σ : ℝ) : 0 < ‖n71_tau t σ‖ := by
  have h := (n71_e_norm_tau ht σ)
  have : 0 < ‖(1 : ℂ) + σ * I‖ := by
    refine norm_pos_iff.2 fun h0 ↦ ?_
    have := congrArg Complex.re h0; simp at this
  rw [h]; positivity

/-- **`𝔐` is holomorphic** on `{u : û ∈ D_φ}`. -/
theorem n77_e_hgp2c_model_diff {t σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) :
    DifferentiableOn ℂ (n71_e_model (n71_tau t σ) (Real.arctan σ))
      {u | u + π / 2 ∈ N52.n52_rot_Dphi (Real.arctan σ)} := by
  obtain ⟨hφ0, hφ1, hs⟩ := n77_e_hgp2c_phi hσ
  have hρ := n77_e_hgp2c_norm_tau_pos ht σ
  obtain ⟨hDo, -⟩ := N52.n52_rot_Dphi_open_convex hs
  intro u hu
  have hu' : u + π / 2 ∈ N52.n52_rot_Dphi (Real.arctan σ) := hu
  have hsl := N52.n52_rot_slit hu'.1 hu'.2.1
  have hB : DifferentiableAt ℂ (N48.n48_fB (n71_tau t σ) (Real.arctan σ)) (u + π / 2) := by
    rw [n71_gp_tau_eq ht σ]
    exact (N52.n52_rot_B_diff hρ hs _ hu').differentiableAt (hDo.mem_nhds hu')
  have hadd : DifferentiableAt ℂ (fun u : ℂ ↦ u + π / 2) u := differentiableAt_id.add_const _
  have hA := (V211.differentiableAt_Aamp' hsl).comp u hadd
  have hP := ((V211.differentiableAt_PhiW hsl).comp u hadd).div_const (n71_tau t σ)
  have hB' := hB.comp u hadd
  have := (((differentiableAt_const (cexp (-(π / 4 : ℂ) * I))).mul hA).mul hP.cexp).mul hB'
  exact this.differentiableWithinAt

/-- The set `{u : û ∈ D_φ}` is open and convex. -/
lemma n77_e_hgp2c_U_open_convex {σ : ℝ} (hσ : 0 < σ) :
    IsOpen {u : ℂ | u + π / 2 ∈ N52.n52_rot_Dphi (Real.arctan σ)} ∧
      Convex ℝ {u : ℂ | u + π / 2 ∈ N52.n52_rot_Dphi (Real.arctan σ)} := by
  obtain ⟨-, -, hs⟩ := n77_e_hgp2c_phi hσ
  obtain ⟨hDo, hDc⟩ := N52.n52_rot_Dphi_open_convex hs
  have e : {u : ℂ | u + π / 2 ∈ N52.n52_rot_Dphi (Real.arctan σ)} =
      (fun u : ℂ ↦ u + π / 2) ⁻¹' N52.n52_rot_Dphi (Real.arctan σ) := rfl
  refine ⟨e ▸ hDo.preimage (by fun_prop), ?_⟩
  rw [e]
  exact hDc.translate_preimage_left _

/-- **A primitive of `𝔐`** on `{u : û ∈ D_φ}`. -/
theorem n77_e_hgp2c_prim {t σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) :
    ∃ P : ℂ → ℂ, ∀ z ∈ {u : ℂ | u + π / 2 ∈ N52.n52_rot_Dphi (Real.arctan σ)},
      HasDerivAt P (n71_e_model (n71_tau t σ) (Real.arctan σ) z) z :=
  QSeries.Analytic.exists_primitive_of_convex (n77_e_hgp2c_U_open_convex hσ).1
    (n77_e_hgp2c_U_open_convex hσ).2 (n77_e_hgp2c_model_diff ht hσ)

/-- The bound of `𝔐` on good points, with a nonnegative constant. -/
lemma n77_e_hgp2c_model_le0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ t σ : ℝ, ∀ u : ℂ, 0 < t → t ≤ 1 / 21 →
    0.35 ≤ σ → σ ≤ 20 → n77_e_good σ u →
    ‖n71_e_model (n71_tau t σ) (Real.arctan σ) u‖ ≤
      C * ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n71_gp_g σ u / ‖n71_tau t σ‖)) := by
  obtain ⟨CA, hCA0, hCA⟩ := n77_e_hgp2c_Aamp_le
  obtain ⟨hc0, hc⟩ := N48.n48_fP268_c (ℓ := 0.002) (by norm_num)
  set CB := 1 + 2 * N48.n48_fcl 0.002 * Real.exp (2 * N48.n48_fcl 0.002)
  have hCB : 0 ≤ CB := by positivity
  refine ⟨CA * CB, mul_nonneg hCA0 hCB, fun t σ u ht ht9 hσ0 hσ8 hg ↦ ?_⟩
  obtain ⟨-, hL⟩ := n77_e_good_spec hσ0 hg
  have hτ := n71_gp_tau_eq ht σ
  have hρ := n77_e_hgp2c_norm_tau_pos ht σ
  have hρ1 : ‖n71_tau t σ‖ ≤ 1 := by
    linarith [(n77_e_norm_tau_bounds ht (by linarith) hσ8).2]
  have hB : ‖N48.n48_fB (n71_tau t σ) (Real.arctan σ) (u + π / 2)‖ ≤ CB := by
    rw [hτ]; exact (hc _ _ hL).2.2 _ hρ hρ1
  have hE : ‖cexp (V211.PhiW (u + π / 2) / n71_tau t σ)‖ =
      ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n71_gp_g σ u / ‖n71_tau t σ‖)) := by
    rw [V211.PhiW, add_sub_cancel_right]; exact n71_gp_norm_exp_Phi ht σ u
  have h1 : ‖cexp (-(π / 4 : ℂ) * I)‖ = 1 := by
    rw [show -(π / 4 : ℂ) * I = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [n71_e_model, norm_mul, norm_mul, norm_mul, h1, one_mul, hE]
  have hA := hCA u (n77_e_hgp2c_good_R hg)
  have hX : 0 ≤ ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n71_gp_g σ u / ‖n71_tau t σ‖)) :=
    by positivity
  calc ‖V210.Aamp (u + π / 2)‖ *
        (‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n71_gp_g σ u / ‖n71_tau t σ‖))) *
        ‖N48.n48_fB (n71_tau t σ) (Real.arctan σ) (u + π / 2)‖ ≤
        CA * (‖cexp (V211.A1 / n71_tau t σ)‖ *
          Real.exp (-(n71_gp_g σ u / ‖n71_tau t σ‖))) * CB := by gcongr
    _ = _ := by ring

/-- **The bound of the model on good points**: `|𝔐(u)| ≤ C·|e^{A₁/τ}|·e^{−g(u)/|τ|}` for
`0 < t ≤ 1/21`, `0.35 ≤ σ ≤ 20`. -/
theorem n77_e_hgp2c_model_le : ∃ C : ℝ, ∀ t σ : ℝ, ∀ u : ℂ, 0 < t → t ≤ 1 / 21 → 0.35 ≤ σ →
    σ ≤ 20 → n77_e_good σ u →
    ‖n71_e_model (n71_tau t σ) (Real.arctan σ) u‖ ≤
      C * ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n71_gp_g σ u / ‖n71_tau t σ‖)) := by
  obtain ⟨C, -, h⟩ := n77_e_hgp2c_model_le0
  exact ⟨C, h⟩

/-- `f = n71_fi` has the derivative `−Φ_i′(u)` on the rectangle. -/
lemma n77_e_hgp2c_hasDerivAt_fi {u : ℂ} (hu : u ∈ n77_e_hgp2c_R) :
    HasDerivAt n71_fi (-V189.PhiI' u) u := by
  have h : I * cexp (I * u) ∈ V189.Uslit := by
    change 1 - I * cexp (I * u) ∈ slitPlane
    rw [V211.I_mul_cexp]; exact n77_e_hgp2c_slit hu
  have := (V189.hasDerivAt_PhiIc h).const_sub V211.A1
  exact this

/-- `f` is Lipschitz on the rectangle. -/
lemma n77_e_hgp2c_fi_lip : ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ n77_e_hgp2c_R, ∀ w ∈ n77_e_hgp2c_R,
    ‖n71_fi w - n71_fi u‖ ≤ K * ‖w - u‖ := by
  have hc : ContinuousOn (fun u ↦ -V189.PhiI' u) n77_e_hgp2c_R := by
    refine ContinuousOn.neg ?_
    unfold V189.PhiI'
    refine continuousOn_id.neg.sub (continuousOn_const.mul (ContinuousOn.clog (by fun_prop) ?_))
    intro u hu
    rw [V211.I_mul_cexp]; exact n77_e_hgp2c_slit hu
  obtain ⟨K, hK⟩ := n77_e_hgp2c_R_compact.exists_bound_of_continuousOn hc
  refine ⟨max K 0, le_max_right _ _, fun u hu w hw ↦ ?_⟩
  exact n77_e_hgp2c_R_convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (n77_e_hgp2c_hasDerivAt_fi hx).hasDerivWithinAt)
    (fun x hx ↦ (hK x hx).trans (le_max_left _ _)) hu hw

/-- `g(w) ≥ g(u) − K|w − u|` on the rectangle. -/
lemma n77_e_hgp2c_g_lip : ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, ∀ u ∈ n77_e_hgp2c_R, ∀ w ∈ n77_e_hgp2c_R,
    n71_gp_g σ u - K * ‖w - u‖ ≤ n71_gp_g σ w := by
  obtain ⟨K, hK0, hK⟩ := n77_e_hgp2c_fi_lip
  refine ⟨K, hK0, fun σ u hu w hw ↦ ?_⟩
  have e : n71_gp_g σ w - n71_gp_g σ u =
      (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * (n71_fi w - n71_fi u)).re := by
    rw [n71_gp_g, n71_gp_g, mul_sub, sub_re]
  have hn : ‖cexp (-((Real.arctan σ : ℝ) : ℂ) * I)‖ = 1 := by
    rw [show -((Real.arctan σ : ℝ) : ℂ) * I = ((-Real.arctan σ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h1 := Complex.abs_re_le_norm
    (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * (n71_fi w - n71_fi u))
  rw [norm_mul, hn, one_mul] at h1
  have h2 := hK u hu w hw
  have h3 := neg_abs_le
    (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * (n71_fi w - n71_fi u)).re
  linarith

/-- `|u′(𝗌)| ≤ D` for `|𝗌| ≤ 0.979` (`ρ ≥ 0.482`), and `0.979 < (2ρ)^{1/2}`. -/
lemma n77_e_hgp2c_deriv_le {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) :
    0.979 < √(2 * ρ) ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ s ∈ closedBall (0 : ℂ) 0.979, ‖deriv M.u s‖ ≤ D := by
  have hr : 0.979 < √(2 * ρ) := Real.lt_sqrt (by norm_num) |>.2 (by nlinarith)
  refine ⟨hr, ?_⟩
  have hsub : closedBall (0 : ℂ) 0.979 ⊆ ball 0 (√(2 * ρ)) := closedBall_subset_ball hr
  have hc : ContinuousOn (deriv M.u) (closedBall (0 : ℂ) 0.979) :=
    ((M.diff.analyticOnNhd isOpen_ball).deriv).continuousOn.mono hsub
  obtain ⟨D, hD⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  exact ⟨max D 0, le_max_right _ _, fun s hs ↦ (hD s hs).trans (le_max_left _ _)⟩

end MockTheta.N77
