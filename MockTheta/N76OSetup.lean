module

public import MockTheta.N76NT239a
public import MockTheta.N76ONear
import Mathlib.Tactic

/-!
# v229 Lemmas P296, P297: the contour `ℭ` and the hypotheses taken from Lemma P296

Notation of v229 (`MockTheta.N76NT239a`): `ψ₀ = arctan(5/2)` (`n76_nl_psi`), `ω = e^{iψ₀}`
(`n76_nl_om`), `γ₀ = 0.39`, `v₀ = γ₀ω` (`n76_o_v0`). Further:

* `ε = e^{iψ₀/2}` (`n76_o_eps`), `r₀ = (2γ₀)^{1/2}` (`n76_o_r0`); the two lifts of `[0, v₀]` are
  `y ↦ u(yε)`, `0 ≤ ±y ≤ r₀`, with the inverse `u = n75_c2_U` of Lemma P281 (b) of v222
  (`f(u(𝗌)) = 𝗌²/2`), `n76_o_lift`; `P_± = u(±r₀ε)` (`n76_o_Pp`, `n76_o_Pm`); `Γ₊ = P₊ + ωℝ₊`,
  `Γ₋ = P₋ − ωℝ₊`;
* `d(w) = Re w·sin ψ₀ − Im w·cos ψ₀` (`n76_o_d`): the signed distance of `w` from the line
  `e^{iψ₀}ℝ`, so that `2π sin ψ₀ − d(w)` is the distance from `2π + e^{iψ₀}ℝ`;
* `f = iV/2 − Φ` continued (`n76_o_fc`, `Φ = n76_gp_Phi`, as in Lemma P292 (b) of v228);
* `n76_o_P296h`: the parts of Lemma P296 used in the proof of Lemma P297: the distances of (a)
  on the lifts, the location (b) of `P̂_± = P_± + π/2` (to `10⁻⁶`), and the ray inequality (c);
* `n76_o_line`: `ℓ ≤ d(w) ≤ 2π sin θ − ℓ` gives the line condition `n48_fLine ℓ θ w` and
  `w ∈ S^θ`;
* `n76_o_MG`: the filled-in `𝔐 = n76_Mt τ` is the product of Lemma P292 (b) with `θ = ψ₀` on all
  of `S^{ψ₀}` (identity theorem, as `n76_lp_MG` for `θ = π/12`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189
  MockTheta.N71 MockTheta.N75

/-- `ε = e^{iψ₀/2}`. -/
def n76_o_eps : ℂ := cexp (((n76_nl_psi / 2 : ℝ) : ℂ) * I)

/-- `r₀ = (2γ₀)^{1/2}`, `γ₀ = 0.39`. -/
def n76_o_r0 : ℝ := √(2 * 0.39)

/-- The lifts of `[0, v₀]`: `y ↦ u(yε)`. -/
def n76_o_lift (y : ℝ) : ℂ := n75_c2_U (y * n76_o_eps)

/-- `P₊ = u(r₀ε)`. -/
def n76_o_Pp : ℂ := n76_o_lift n76_o_r0

/-- `P₋ = u(−r₀ε)`. -/
def n76_o_Pm : ℂ := n76_o_lift (-n76_o_r0)

/-- `v₀ = γ₀e^{iψ₀}`. -/
def n76_o_v0 : ℂ := 0.39 * n76_nl_om

/-- The signed distance from the line `e^{iψ₀}ℝ`. -/
def n76_o_d (w : ℂ) : ℝ := w.re * Real.sin n76_nl_psi - w.im * Real.cos n76_nl_psi

/-- `f = iV/2 − Φ`, continued as in Lemma P292 (b) of v228. -/
def n76_o_fc (u : ℂ) : ℂ := V211.A1 - n76_gp_Phi u

/-- The parts of Lemma P296 of v229 used in the proof of Lemma P297: (a) the distances
`≥ 0.004` from `e^{iψ₀}ℝ` and `≥ 0.17` from `2π + e^{iψ₀}ℝ` on the lifts; (b) `P̂_±` to `10⁻⁶`;
(c) `Re[e^{−iφ}(f(u) − v₀)] ≥ 0.01r` on `Γ_±` for `ψ₀ ≤ φ ≤ π/2`. -/
def n76_o_P296h : Prop :=
  (∀ y ∈ Icc (-n76_o_r0) n76_o_r0, 0.004 ≤ n76_o_d (n76_o_lift y + π / 2) ∧
    0.17 ≤ 2 * π * Real.sin n76_nl_psi - n76_o_d (n76_o_lift y + π / 2)) ∧
  (‖n76_o_Pp + π / 2 - (1.929986432176 + 0.374690687491 * I)‖ ≤ 1e-6 ∧
    ‖n76_o_Pm + π / 2 - (0.151106926803 - 0.168042783355 * I)‖ ≤ 1e-6) ∧
  (∀ r : ℝ, 0 ≤ r → ∀ φ ∈ Icc n76_nl_psi (π / 2),
    0.01 * r ≤ (cexp (-(φ * I)) * (n76_o_fc (n76_o_Pp + r * n76_nl_om) - n76_o_v0)).re ∧
    0.01 * r ≤ (cexp (-(φ * I)) * (n76_o_fc (n76_o_Pm - r * n76_nl_om) - n76_o_v0)).re)

/-! ### Elementary facts -/

lemma n76_o_eps_norm : ‖n76_o_eps‖ = 1 := norm_exp_ofReal_mul_I _

lemma n76_o_eps_sq : n76_o_eps ^ 2 = n76_nl_om := by
  rw [n76_o_eps, n76_nl_om, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n76_o_om_half : n76_nl_om ^ (1 / 2 : ℂ) = n76_o_eps := by
  have hpi := Real.pi_pos
  rw [n76_nl_om, n76_o_eps]
  rw [cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp
    (by simpa using (by linarith [n76_nl_psi_pos] : -π < n76_nl_psi))
    (by simpa using (by linarith [n76_nl_psi_lt] : n76_nl_psi ≤ π))]
  congr 1; push_cast; ring

lemma n76_o_om_ne : n76_nl_om ≠ 0 := Complex.exp_ne_zero _

lemma n76_o_r0_sq : n76_o_r0 ^ 2 / 2 = 0.39 := by
  rw [n76_o_r0, Real.sq_sqrt (by norm_num)]; norm_num

lemma n76_o_r0_pos : 0 < n76_o_r0 := Real.sqrt_pos.2 (by norm_num)

lemma n76_o_r0_lt : n76_o_r0 < √(2 * n75_c2_rho) :=
  Real.sqrt_lt_sqrt (by norm_num) (by norm_num [n75_c2_rho])

lemma n76_o_r0_le : n76_o_r0 ≤ 0.9 := by
  rw [n76_o_r0, Real.sqrt_le_left (by norm_num)]; norm_num

lemma n76_o_mem_ball {y : ℝ} (hy : |y| ≤ n76_o_r0) :
    (y : ℂ) * n76_o_eps ∈ ball (0 : ℂ) (√(2 * n75_c2_rho)) := by
  rw [mem_ball_zero_iff, norm_mul, n76_o_eps_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact hy.trans_lt n76_o_r0_lt

lemma n76_o_lift_Gbar {y : ℝ} (hy : |y| ≤ n76_o_r0) : n76_o_lift y ∈ n75_c2_Gbar :=
  n75_c2_G_sub (n75_c2_U_E (n76_o_mem_ball hy)).1

lemma n76_o_lift_W {y : ℝ} (hy : |y| ≤ n76_o_r0) : n76_o_lift y + π / 2 ∈ n76_W := by
  obtain ⟨h1, h2⟩ := n75_c2_hat_bounds (n76_o_lift_Gbar hy)
  have e : n76_o_lift y + ((Real.pi / 2 : ℝ) : ℂ) = n76_o_lift y + π / 2 := by push_cast; ring
  rw [e] at h1 h2
  have h3 := Complex.re_le_norm (n76_o_lift y + π / 2)
  have := Real.pi_gt_three
  simp only [n76_W, mem_ofPred_eq, abs_lt]
  constructor <;> linarith

lemma n76_o_f_lift {y : ℝ} (hy : |y| ≤ n76_o_r0) :
    n71_fi (n76_o_lift y) = ((y ^ 2 / 2 : ℝ) : ℂ) * n76_nl_om := by
  rw [n76_o_lift, n75_c2_f_U (n76_o_mem_ball hy), mul_pow, n76_o_eps_sq]; push_cast; ring

lemma n76_o_fc_eq {u : ℂ} (hu : u + π / 2 ∈ n76_W) : n76_o_fc u = n71_fi u := by
  rw [n76_o_fc, n71_fi, n76_gp_Phi, V189.PhiIc, n76_L_eq_W hu, V211.I_mul_cexp]

lemma n76_o_fc_Pp : n76_o_fc n76_o_Pp = n76_o_v0 := by
  have hy : |n76_o_r0| ≤ n76_o_r0 := (abs_of_pos n76_o_r0_pos).le
  rw [n76_o_Pp, n76_o_fc_eq (n76_o_lift_W hy), n76_o_f_lift hy, n76_o_r0_sq, n76_o_v0]
  push_cast; ring

lemma n76_o_fc_Pm : n76_o_fc n76_o_Pm = n76_o_v0 := by
  have hy : |-n76_o_r0| ≤ n76_o_r0 := by rw [abs_neg, abs_of_pos n76_o_r0_pos]
  rw [n76_o_Pm, n76_o_fc_eq (n76_o_lift_W hy), n76_o_f_lift hy, neg_sq, n76_o_r0_sq, n76_o_v0]
  push_cast; ring

/-! ### Distances and the line condition -/

/-- `ℓ ≤ d_θ(w) ≤ 2π sin θ − ℓ` gives the line condition of Lemma P268 (c). -/
lemma n76_o_line {θ ℓ : ℝ} (hs : 0 < Real.sin θ) (hℓ : 0 ≤ ℓ) {w : ℂ}
    (h1 : ℓ ≤ w.re * Real.sin θ - w.im * Real.cos θ)
    (h2 : ℓ ≤ 2 * π * Real.sin θ - (w.re * Real.sin θ - w.im * Real.cos θ)) :
    n48_fLine ℓ θ w := by
  intro x k
  set z := w + x * cexp (θ * I) - 2 * π * k
  have hre : z.re = w.re + x * Real.cos θ - 2 * π * k := by
    simp [z, n76_gc_eexp, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : z.im = w.im + x * Real.sin θ := by
    simp [z, n76_gc_eexp, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  set q := z.im * Real.cos θ - z.re * Real.sin θ
  have hq : q = 2 * π * k * Real.sin θ - (w.re * Real.sin θ - w.im * Real.cos θ) := by
    simp only [q]; rw [hre, him]; ring
  have hqz : |q| ≤ ‖z‖ := by
    have hsc := Real.sin_sq_add_cos_sq θ
    have h0 : q ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_nonneg (z.im * Real.sin θ + z.re * Real.cos θ)]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg z)]
    exact Real.sqrt_le_sqrt h0
  refine le_trans ?_ hqz
  rw [hq]
  have hpi := Real.pi_pos
  rcases le_or_gt k 0 with hk | hk
  · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    have h3 : 2 * π * k * Real.sin θ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hs.le
    rw [abs_of_nonpos (by linarith)]; linarith
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h4 := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hpi.le) (sub_nonneg.2 hk')) hs.le
    have h3 : 2 * π * Real.sin θ ≤ 2 * π * k * Real.sin θ := by nlinarith
    rw [abs_of_nonneg (by linarith)]; linarith

lemma n76_o_A_eq {θ : ℝ} (hs : 0 < Real.sin θ) (w : ℂ) :
    n52_rot_A θ w = (w.re * Real.sin θ - w.im * Real.cos θ) / Real.sin θ := by
  rw [n52_rot_A]; field_simp

lemma n76_o_mem_S {θ : ℝ} (hs : 0 < Real.sin θ) {w : ℂ}
    (h1 : 0 < w.re * Real.sin θ - w.im * Real.cos θ)
    (h2 : 0 < 2 * π * Real.sin θ - (w.re * Real.sin θ - w.im * Real.cos θ)) :
    w ∈ n76_Sphi θ := by
  refine ⟨?_, ?_⟩ <;> rw [n76_o_A_eq hs]
  · exact div_pos h1 hs
  · rw [div_lt_iff₀ hs]; linarith

lemma n76_o_sin_pos : 0 < Real.sin n76_nl_psi := by linarith [n76_nl_sin_psi]

lemma n76_o_d_add_om (w : ℂ) (r : ℝ) : n76_o_d (w + r * n76_nl_om) = n76_o_d w := by
  simp only [n76_o_d, n76_nl_om, add_re, add_im, re_ofReal_mul, im_ofReal_mul,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  ring

/-! ### `𝔐` on `S^{ψ₀}` -/

/-- The product of Lemma P292 (b) with `θ = ψ₀`. -/
def n76_o_G (τ u : ℂ) : ℂ :=
  cexp (I * u / 2) * n76_sq (u + π / 2) * n48_fB τ n76_nl_psi (u + π / 2) *
    cexp (n76_gp_Phi u / τ)

/-- `n76_Mt τ` is holomorphic on `{A_{ψ₀}(û) < 2π}`. -/
lemma n76_o_Mt_diff {ρ φ : ℝ} (hρ : 0 < ρ) (hφ1 : n76_nl_psi ≤ φ) (hφ2 : φ < π / 2) {u : ℂ}
    (hu : n52_rot_A n76_nl_psi (u + π / 2) < 2 * π) :
    DifferentiableAt ℂ (n76_Mt (ρ * cexp (φ * I))) u := by
  have hpi := Real.pi_pos
  have hp0 := n76_nl_psi_pos
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hτr : 0 < (ρ * cexp (φ * I) : ℂ).re := by rw [n76_gc_tau_re rfl]; positivity
  refine ((n76_P289a hτr).2.2.1 u fun hp ↦ ?_).2.1.differentiableAt
  have := n76_lp_A_ge (θ := n76_nl_psi) hρ hc hs hp0 (by linarith [n76_nl_psi_lt]) hp
  linarith

/-- The identity theorem: `n76_Mt τ` is the product of Lemma P292 (b) (`θ = ψ₀`) on `S^{ψ₀}`. -/
theorem n76_o_MG {ρ φ : ℝ} (hρ : 0 < ρ) (hφ1 : n76_nl_psi ≤ φ) (hφ2 : φ < π / 2) :
    ∀ u : ℂ, u + π / 2 ∈ n76_Sphi n76_nl_psi →
      n76_Mt (ρ * cexp (φ * I)) u = n76_o_G (ρ * cexp (φ * I)) u := by
  have hpi := Real.pi_pos
  have hp0 := n76_nl_psi_pos
  have hs : 0 < Real.sin n76_nl_psi := n76_o_sin_pos
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have h292 := n76_jb_P292b hρ hp0 hφ1 hφ2
  set S : Set ℂ := (fun u : ℂ ↦ u + π / 2) ⁻¹' n76_Sphi n76_nl_psi
  have hSo : IsOpen S := n76_S_open_convex.1.preimage (by fun_prop)
  have hSc : Convex ℝ S := n76_S_open_convex.2.translate_preimage_left _
  have hGd : DifferentiableOn ℂ (n76_o_G (ρ * cexp (φ * I))) S := fun u hu ↦ by
    have hu' : u + π / 2 ∈ n76_Sphi n76_nl_psi := hu
    have hnh := n76_S_open_convex.1.mem_nhds hu'
    have h1 : DifferentiableAt ℂ (fun v : ℂ ↦ n76_sq (v + π / 2)) u :=
      (n76_sq_diff.differentiableAt hnh).comp (f := fun v : ℂ ↦ v + π / 2) u (by fun_prop)
    have h2 : DifferentiableAt ℂ
        (fun v : ℂ ↦ n48_fB (ρ * cexp (φ * I)) n76_nl_psi (v + π / 2)) u :=
      (h292.1.differentiableAt hnh).comp (f := fun v : ℂ ↦ v + π / 2) u (by fun_prop)
    have h3 : DifferentiableAt ℂ n76_gp_Phi u := by
      have hL : DifferentiableAt ℂ (fun v : ℂ ↦ n69_f_L (v + π / 2)) u :=
        (n76_L_diff.differentiableAt hnh).comp (f := fun v : ℂ ↦ v + π / 2) u (by fun_prop)
      unfold n76_gp_Phi
      exact ((by fun_prop : DifferentiableAt ℂ (fun v : ℂ ↦ -v ^ 2 / 2) u).add
        (hL.div_const 2))
    unfold n76_o_G
    exact (((by fun_prop : DifferentiableAt ℂ (fun v : ℂ ↦ cexp (I * v / 2)) u).mul h1).mul
      h2 |>.mul (h3.div_const _).cexp).differentiableWithinAt
  have hFd : DifferentiableOn ℂ (n76_Mt (ρ * cexp (φ * I))) S := fun u hu ↦
    (n76_o_Mt_diff hρ hφ1 hφ2 (show u + π / 2 ∈ n76_Sphi n76_nl_psi from hu).2)
      |>.differentiableWithinAt
  set u₀ : ℂ := (((-(π / 6)) : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * cexp ((n76_nl_psi : ℂ) * I)
  have hu₀ : u₀ + π / 2 = ((π / 3 : ℝ) : ℂ) + (1 : ℝ) * cexp ((n76_nl_psi : ℂ) * I) := by
    simp only [u₀]; push_cast; ring
  have hu₀S : u₀ ∈ S := by
    change u₀ + π / 2 ∈ n76_Sphi n76_nl_psi
    rw [hu₀]
    refine ⟨?_, ?_⟩ <;> rw [n76_gc_A_xy hs] <;> linarith
  have hu₀im : 0 < u₀.im := by
    simp only [u₀]; rw [n76_gc_xy_im]; linarith
  have hev : n76_Mt (ρ * cexp (φ * I)) =ᶠ[𝓝 u₀] n76_o_G (ρ * cexp (φ * I)) := by
    have hU : S ∩ {u : ℂ | 0 < u.im} ∈ 𝓝 u₀ :=
      (hSo.inter (isOpen_lt continuous_const continuous_im)).mem_nhds ⟨hu₀S, hu₀im⟩
    filter_upwards [hU] with u hu
    have hz := n76_gc_zQ_pos hρ hc rfl hu.2
    rw [n76_lp_Mt_eq hρ hc hz]
    exact h292.2.2.2.2.2.2 u hu.1 hz
  have := (hFd.analyticOnNhd hSo).eqOn_of_preconnected_of_eventuallyEq
    (hGd.analyticOnNhd hSo) hSc.isPreconnected hu₀S hev
  exact fun u hu ↦ this hu

/-- `Re(1/T) = 𝗄` for `T = τ/ω`. -/
lemma n76_o_T_re {ρ φ : ℝ} (hρ : 0 < ρ) :
    (1 / ((ρ : ℂ) * cexp (φ * I) / n76_nl_om)).re = n76_nl_k ρ φ := by
  rw [n76_nl_tau_eq ρ φ, mul_div_cancel_right₀ _ n76_o_om_ne, n76_nl_tp_inv_re hρ]

/-- `𝗄 ≥ 1.857` and `1/(𝗄 − 1) ≤ 2.4ρ`. -/
lemma n76_o_k_bounds {ρ φ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hφ1 : n76_nl_psi ≤ φ)
    (hφ2 : φ ≤ π / 2) : 1.85 ≤ n76_nl_k ρ φ ∧ 1 / (n76_nl_k ρ φ - 1) ≤ 2.4 * ρ := by
  have hc := n76_nl_cos_ge hφ1 hφ2
  have hk := n76_nl_rk (φ := φ) hρ
  have hk0 : 0 < n76_nl_k ρ φ := n76_nl_k_pos hρ hφ1 hφ2
  have h1 : 1.85 ≤ n76_nl_k ρ φ := by nlinarith
  refine ⟨h1, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end MockTheta.N76
