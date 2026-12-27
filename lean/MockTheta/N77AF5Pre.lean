module

public import MockTheta.N77AF5Amp
public import MockTheta.N77AF5Sad
public import MockTheta.N77AF2P412c
public import QSeries.Analytic.GevreyMorseRadius
public import QSeries.Analytic.Faddeev
import Mathlib.Tactic

/-!
# v290 Lemma P413: preliminaries for the uniform Gevrey-1 Laplace lemma on a patch

* polar points: `ρe^{iφ}` with `−π/2 < φ < 3π/2` lies in the cut plane, `φ = n77_af2_phi`
  (`n77_af5_polar`); `τ^{1/2}` (`n77_af2_rt`) scales as `ρ^{1/2}` (`n77_af5_rt_scale`);
* the constant factor: for `Re(e^{−iφ}ω²G₀) > 0` on `[φ₁, φ₂]`,
  `τ^{−1/2}ω(πτ/(G₀ω²))^{1/2}` is one constant on `{ρe^{iφ}}` (`n77_af5_Qconst`);
* the phase `𝔣(z) = E(x₀) − E(x₀ + z)` (`n77_af5_g`) at a critical point: `𝔣 = z²G(z)` with
  `G = dslope (dslope 𝔣 0) 0` holomorphic on `|z| < 1/2` (`n77_af5_gG`); a lower bound
  `κλ² ≤ Re(e^{−iφ}𝔣(λω))` for small `λ > 0` gives `κ ≤ Re(e^{−iφ}ω²G(0))` (`n77_af5_G0_re`);
* the amplitudes `a_k(z) = e^{iu/2}(1 − e^{iû})^{−1/2}Ẽ_k(û)`, `û = x₀ + z`, `Ẽ₀ = 1`,
  `Ẽ_{k+1} = E_k` (`n77_af5_a`), holomorphic with one bound on `|z| < 1/2` (`n77_af5_a_diff`,
  `n77_af5_a_le`);
* the triangular rearrangement `Σ_{k≤K}Σ_{n<K−k} = Σ_{j<K}Σ_{k≤j}` (`n77_af5_tri`) and
  `(k − 1)!(K − k)! ≤ K!` (`n77_af5_fact`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.N76

/-! ### Polar points and the root -/

lemma n77_af5_negI_exp (φ : ℝ) : -I * cexp (φ * I) = cexp (((φ - π / 2 : ℝ) : ℂ) * I) := by
  rw [show (((φ - π / 2 : ℝ) : ℂ) * I) = φ * I + -(π / 2 * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
  ring

lemma n77_af5_arg_exp {α : ℝ} (h0 : -π < α) (h1 : α ≤ π) : arg (cexp (α * I)) = α := by
  rw [Complex.exp_mul_I]; exact arg_cos_add_sin_mul_I ⟨h0, h1⟩

lemma n77_af5_polar {ρ φ : ℝ} (hρ : 0 < ρ) (h0 : -(π / 2) < φ) (h1 : φ < 3 * π / 2) :
    (ρ * cexp (φ * I) : ℂ) ∈ n77_af2_CP ∧ n77_af2_phi (ρ * cexp (φ * I)) = φ ∧
      ‖(ρ * cexp (φ * I) : ℂ)‖ = ρ := by
  have hpi := Real.pi_pos
  have e : -I * (ρ * cexp (φ * I)) = ρ * cexp (((φ - π / 2 : ℝ) : ℂ) * I) := by
    rw [← n77_af5_negI_exp]; ring
  have ha : arg (-I * (ρ * cexp (φ * I))) = φ - π / 2 := by
    rw [e, arg_real_mul _ hρ, n77_af5_arg_exp (by linarith) (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · show -I * (ρ * cexp (φ * I)) ∈ slitPlane
    rw [mem_slitPlane_iff_arg, ha]
    refine ⟨by linarith, ?_⟩
    rw [e]; exact mul_ne_zero (ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _)
  · rw [n77_af2_phi, ha]; ring
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]

lemma n77_af5_sqrt_exp {ρ : ℝ} (hρ : 0 < ρ) : cexp ((Real.log ρ : ℂ) / 2) = ((√ρ : ℝ) : ℂ) := by
  rw [show ((Real.log ρ : ℂ) / 2) = ((Real.log ρ / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos hρ]
  congr 2; ring

/-- `τ^{1/2}` of `ρτ` is `ρ^{1/2}τ^{1/2}`. -/
lemma n77_af5_rt_scale {ρ : ℝ} (hρ : 0 < ρ) {e : ℂ} (he : e ≠ 0) :
    n77_af2_rt (ρ * e) = ((√ρ : ℝ) : ℂ) * n77_af2_rt e := by
  have hy : -I * e ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) he
  rw [n77_af2_rt, n77_af2_rt, show -I * ((ρ : ℂ) * e) = (ρ : ℂ) * (-I * e) by ring,
    log_ofReal_mul hρ hy, ← n77_af5_sqrt_exp hρ, ← Complex.exp_add]
  congr 1; ring

lemma n77_af5_rt_norm {τ : ℂ} (hτ : τ ≠ 0) : ‖n77_af2_rt τ‖ = √‖τ‖ := by
  have h := n77_af2_rt_sq hτ
  have h2 : ‖n77_af2_rt τ‖ ^ 2 = ‖τ‖ := by rw [← norm_pow, h]
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]

lemma n77_af5_rt_ne (τ : ℂ) : n77_af2_rt τ ≠ 0 := Complex.exp_ne_zero _

/-! ### The constant factor -/

/-- `τ^{−1/2}ω(πτ/(G₀ω²))^{1/2}` on the polar rectangle is constant. -/
lemma n77_af5_Qconst {G0 ω : ℂ} (hω : ω ≠ 0) {φ₁ φ₂ : ℝ} (h12 : φ₁ ≤ φ₂)
    (hr1 : -(π / 2) < φ₁) (hr2 : φ₂ < 3 * π / 2)
    (hpos : ∀ φ ∈ Icc φ₁ φ₂, 0 < (cexp (-(φ * I)) * ω ^ 2 * G0).re) {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ : φ ∈ Icc φ₁ φ₂) :
    (n77_af2_rt (ρ * cexp (φ * I)))⁻¹ * ω * (π * (ρ * cexp (φ * I)) / (G0 * ω ^ 2)) ^ (1 / 2 : ℂ) =
      (n77_af2_rt (cexp (φ₁ * I)))⁻¹ * ω * (π * cexp (φ₁ * I) / (G0 * ω ^ 2)) ^ (1 / 2 : ℂ) := by
  have hpi := Real.pi_pos
  have hG0 : G0 ≠ 0 := by
    intro h; have := hpos φ₁ ⟨le_rfl, h12⟩
    rw [h, mul_zero, zero_re] at this; exact lt_irrefl _ this
  have hw2 : G0 * ω ^ 2 ≠ 0 := mul_ne_zero hG0 (pow_ne_zero _ hω)
  set Q : ℝ → ℂ := fun φ ↦
    (n77_af2_rt (cexp (φ * I)))⁻¹ * ω * (π * cexp (φ * I) / (G0 * ω ^ 2)) ^ (1 / 2 : ℂ) with hQ
  -- scaling
  have hscale : (n77_af2_rt (ρ * cexp (φ * I)))⁻¹ * ω *
      (π * (ρ * cexp (φ * I)) / (G0 * ω ^ 2)) ^ (1 / 2 : ℂ) = Q φ := by
    have hs : 0 < √ρ := Real.sqrt_pos.2 hρ
    have hwne : (π : ℂ) * cexp (φ * I) / (G0 * ω ^ 2) ≠ 0 :=
      div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hpi.ne') (Complex.exp_ne_zero _)) hw2
    have e1 : (π : ℂ) * (ρ * cexp (φ * I)) / (G0 * ω ^ 2) =
        (((√ρ)⁻¹⁻¹ ^ 2 : ℝ) : ℂ) * (π * cexp (φ * I) / (G0 * ω ^ 2)) := by
      rw [inv_inv, Real.sq_sqrt hρ.le]; ring
    rw [e1, QSeries.Analytic.gm_sqrt_scale (inv_pos.2 hs) hwne, ofReal_inv, inv_inv,
      n77_af5_rt_scale hρ (Complex.exp_ne_zero _), mul_inv, hQ]
    have : ((√ρ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    field_simp
  rw [hscale]
  -- continuity and the constant square
  have hslit : ∀ φ ∈ Icc φ₁ φ₂, (π : ℂ) * cexp (φ * I) / (G0 * ω ^ 2) ∈ slitPlane := by
    intro φ hφ
    have h := QSeries.Analytic.gm_slit_of_re (hpos φ hφ)
    have e : (π : ℂ) / (cexp (-(φ * I)) * ω ^ 2 * G0) = π * cexp (φ * I) / (G0 * ω ^ 2) := by
      rw [Complex.exp_neg]; field_simp
    rwa [e] at h
  have hcp : ∀ φ ∈ Icc φ₁ φ₂, -I * cexp (φ * I) ∈ slitPlane := by
    intro φ hφ
    have h := (n77_af5_polar (ρ := 1) (φ := φ) one_pos (by linarith [hφ.1])
      (by linarith [hφ.2])).1
    have h' : -I * (((1 : ℝ) : ℂ) * cexp (φ * I)) ∈ slitPlane := h
    rwa [ofReal_one, one_mul] at h'
  have hQc : ContinuousOn Q (Icc φ₁ φ₂) := by
    intro φ hφ
    have he : ContinuousAt (fun φ : ℝ ↦ cexp (φ * I)) φ := by fun_prop
    have hrt : ContinuousAt (fun φ : ℝ ↦ n77_af2_rt (cexp (φ * I))) φ := by
      have hm : ContinuousAt (fun φ : ℝ ↦ -I * cexp (φ * I)) φ := by fun_prop
      have hl : ContinuousAt (fun φ : ℝ ↦ Complex.log (-I * cexp (φ * I))) φ :=
        hm.clog (hcp φ hφ)
      exact ((hl.add continuousAt_const).div_const 2).cexp
    have hc : ContinuousAt (fun φ : ℝ ↦ (π : ℂ) * cexp (φ * I) / (G0 * ω ^ 2)) φ := by
      fun_prop
    exact (((hrt.inv₀ (n77_af5_rt_ne _)).mul continuousAt_const).mul
      (hc.cpow continuousAt_const (hslit φ hφ))).continuousWithinAt
  have hsq : ∀ φ ∈ Icc φ₁ φ₂, Q φ ^ 2 = π / G0 := by
    intro φ _
    simp only [hQ, mul_pow, inv_pow, QSeries.Analytic.gm_half_sq,
      n77_af2_rt_sq (Complex.exp_ne_zero _)]
    field_simp
  have hA : (π : ℂ) / G0 ≠ 0 := div_ne_zero (ofReal_ne_zero.2 hpi.ne') hG0
  exact QSeries.Analytic.gm_const_of_sq h12 hQc hA hsq hφ

/-! ### The phase at the saddle -/

/-- `𝔣(z) = E(x₀) − E(x₀ + z)`. -/
def n77_af5_g (E : ℂ → ℂ) (x₀ : ℝ) (z : ℂ) : ℂ := E x₀ - E (x₀ + z)

/-- `G = dslope (dslope 𝔣 0) 0`, so that `𝔣 = z²G`. -/
def n77_af5_G (E : ℂ → ℂ) (x₀ : ℝ) : ℂ → ℂ := dslope (dslope (n77_af5_g E x₀) 0) 0

lemma n77_af5_ball_W {x₀ : ℝ} (h0 : π / 3 ≤ x₀) (h1 : x₀ ≤ 5 * π / 3) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (1 / 2)) : (x₀ : ℂ) + z ∈ n76_Sphi (π / 2) := by
  have hpi := Real.pi_gt_three
  rw [mem_ball, dist_zero_right] at hz
  have hre : |z.re| < 1 / 2 := (abs_re_le_norm z).trans_lt hz
  rw [abs_lt] at hre
  simp only [n76_Sphi, n52_rot_A, Real.cos_pi_div_two, Real.sin_pi_div_two, add_re, add_im,
    ofReal_re, ofReal_im, mul_zero, zero_div, sub_zero, mem_setOf_eq]
  constructor <;> linarith

lemma n77_af5_x_range {x₀ : ℝ} (hx : ∀ k : ℤ, π / 3 ≤ |x₀ - 2 * π * k|) (h0 : 0 < x₀)
    (h1 : x₀ < 2 * π) : π / 3 ≤ x₀ ∧ x₀ ≤ 5 * π / 3 := by
  have a := hx 0
  have b := hx 1
  simp only [Int.cast_zero, mul_zero, sub_zero, Int.cast_one, mul_one] at a b
  rw [abs_of_pos h0] at a
  rw [abs_of_neg (by linarith)] at b
  constructor <;> linarith

lemma n77_af5_gG {E : ℂ → ℂ} (hEd : DifferentiableOn ℂ E (n76_Sphi (π / 2))) {x₀ : ℝ}
    (h0 : π / 3 ≤ x₀) (h1 : x₀ ≤ 5 * π / 3) (hd : HasDerivAt E 0 (x₀ : ℂ)) :
    DifferentiableOn ℂ (n77_af5_G E x₀) (ball 0 (1 / 2)) ∧
      ∀ z ∈ ball (0 : ℂ) (1 / 2), n77_af5_g E x₀ z = z ^ 2 * n77_af5_G E x₀ z := by
  have hU : ball (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (by norm_num)
  have hgd : DifferentiableOn ℂ (n77_af5_g E x₀) (ball 0 (1 / 2)) := by
    intro z hz
    have h := (hEd.differentiableAt ((n76_S_open_convex.1).mem_nhds
      (n77_af5_ball_W h0 h1 hz)))
    have : DifferentiableAt ℂ (fun z ↦ E ((x₀ : ℂ) + z)) z :=
      h.comp z ((differentiableAt_const _).add differentiableAt_id)
    exact ((differentiableAt_const _).sub this).differentiableWithinAt
  refine ⟨(differentiableOn_dslope hU).2 ((differentiableOn_dslope hU).2 hgd), fun z hz ↦ ?_⟩
  have hg0 : n77_af5_g E x₀ 0 = 0 := by simp [n77_af5_g]
  have hder : HasDerivAt (n77_af5_g E x₀) 0 0 := by
    have h2 : HasDerivAt E 0 ((x₀ : ℂ) + 0) := by rwa [add_zero]
    have h3 := (HasDerivAt.comp_const_add (x₀ : ℂ) 0 h2).const_sub (E x₀)
    rw [neg_zero] at h3
    exact h3
  have hd0 : dslope (n77_af5_g E x₀) 0 0 = 0 := by rw [dslope_same, hder.deriv]
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [hg0]; ring
  · rw [n77_af5_G, dslope_of_ne _ hz0, slope_def_field, hd0, dslope_of_ne _ hz0,
      slope_def_field, hg0]
    simp only [sub_zero]
    field_simp

/-- A quadratic lower bound of `Re(e^{−iφ}𝔣(λω))` near `0` bounds `Re(e^{−iφ}ω²G(0))`. -/
lemma n77_af5_G0_re {g G : ℂ → ℂ} (hG : ContinuousAt G 0)
    (hgG : ∀ z ∈ ball (0 : ℂ) (1 / 2), g z = z ^ 2 * G z) {ω : ℂ} (hω : ‖ω‖ = 1) {φ κ : ℝ}
    (h : ∀ l : ℝ, 0 < l → l < 1 / 2 → κ * l ^ 2 ≤ (cexp (-(φ * I)) * g (l * ω)).re) :
    κ ≤ (cexp (-(φ * I)) * ω ^ 2 * G 0).re := by
  have hb : ∀ l : ℝ, 0 < l → l < 1 / 2 → κ ≤ (cexp (-(φ * I)) * ω ^ 2 * G (l * ω)).re := by
    intro l hl0 hl1
    have hz : (l : ℂ) * ω ∈ ball (0 : ℂ) (1 / 2) := by
      rw [mem_ball, dist_zero_right, norm_mul, hω, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hl0.le]; exact hl1
    have h1 := h l hl0 hl1
    rw [hgG _ hz, show cexp (-(φ * I)) * (((l : ℂ) * ω) ^ 2 * G (l * ω)) =
      ((l ^ 2 : ℝ) : ℂ) * (cexp (-(φ * I)) * ω ^ 2 * G (l * ω)) by push_cast; ring,
      re_ofReal_mul] at h1
    have hl2 : 0 < l ^ 2 := by positivity
    nlinarith
  have hc : ContinuousAt (fun l : ℝ ↦ (cexp (-(φ * I)) * ω ^ 2 * G (l * ω)).re) 0 := by
    have hA : ContinuousAt G (((0 : ℝ) : ℂ) * ω) := by rw [ofReal_zero, zero_mul]; exact hG
    exact Complex.continuous_re.continuousAt.comp (continuousAt_const.mul
      (hA.comp (f := fun l : ℝ ↦ (l : ℂ) * ω) (by fun_prop)))
  have ht := (hc.tendsto).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [ofReal_zero, zero_mul] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with l hl
  exact hb l hl.1 hl.2

/-! ### The amplitudes -/

/-- `e^{iu/2}(1 − e^{iû})^{−1/2}`, `u = û − π/2`. -/
def n77_af5_amp (w : ℂ) : ℂ := cexp (I * (w - π / 2) / 2) * n76_sq w

/-- `Ẽ₀ = 1`, `Ẽ_{k+1} = E_k`. -/
def n77_af5_Et (k : ℕ) (w : ℂ) : ℂ := if k = 0 then 1 else n76_jd_Ek (k - 1) w

/-- `a_k(z) = e^{iu/2}(1 − e^{iû})^{−1/2}Ẽ_k(û)`, `û = x₀ + z`. -/
def n77_af5_a (x₀ : ℝ) (k : ℕ) (z : ℂ) : ℂ := n77_af5_amp (x₀ + z) * n77_af5_Et k (x₀ + z)

/-- `w₀ = 1`, `w_k = (k − 1)!`. -/
def n77_af5_wt (k : ℕ) : ℂ := if k = 0 then 1 else ((k - 1).factorial : ℂ)

lemma n77_af5_amp_diff : DifferentiableOn ℂ n77_af5_amp (n76_Sphi (π / 2)) := by
  intro w hw
  exact (((by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (I * (w - π / 2) / 2)) w)).mul
    (n76_sq_diff.differentiableAt (n76_S_open_convex.1.mem_nhds hw))).differentiableWithinAt

section amp

variable {x₀ : ℝ} (hx : ∀ k : ℤ, π / 3 ≤ |x₀ - 2 * π * k|) (h0 : π / 3 ≤ x₀) (h1 : x₀ ≤ 5 * π / 3)
include hx h0 h1

lemma n77_af5_a_diff (k : ℕ) : DifferentiableOn ℂ (n77_af5_a x₀ k) (ball 0 (1 / 2)) := by
  intro z hz
  have hW := n77_af5_ball_W h0 h1 hz
  have hamp : DifferentiableAt ℂ (fun z ↦ n77_af5_amp ((x₀ : ℂ) + z)) z :=
    (n77_af5_amp_diff.differentiableAt (n76_S_open_convex.1.mem_nhds hW)).comp z
      ((differentiableAt_const _).add differentiableAt_id)
  have hE : DifferentiableAt ℂ (fun z ↦ n77_af5_Et k ((x₀ : ℂ) + z)) z := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [n77_af5_Et, ↓reduceIte]; exact differentiableAt_const _
    · simp only [n77_af5_Et, (Nat.pos_iff_ne_zero.1 hk), ↓reduceIte]
      have hb : (x₀ : ℂ) + z ∈ ball (x₀ : ℂ) 0.54 := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        rw [mem_ball, dist_zero_right] at hz; linarith
      exact ((n77_af5_Ek_diff hx (k - 1)).differentiableAt (isOpen_ball.mem_nhds hb)).comp z
        ((differentiableAt_const _).add differentiableAt_id)
  exact (hamp.mul hE).differentiableWithinAt

lemma n77_af5_amp_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖n77_af5_amp ((x₀ : ℂ) + z)‖ ≤ n48_fm (π / 3 - 1 / 2) ^ (-1 / 2 : ℝ) := by
  have hpi := Real.pi_gt_three
  refine n76_amp_le (by linarith) fun k ↦ ?_
  have h2 : ‖(x₀ : ℂ) - 2 * π * k‖ = |x₀ - 2 * π * k| := by
    rw [show (x₀ : ℂ) - 2 * π * k = ((x₀ - 2 * π * k : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  have h3 := norm_sub_norm_le ((x₀ : ℂ) - 2 * π * k) (-z)
  rw [h2, norm_neg, show (x₀ : ℂ) - 2 * π * k - -z = x₀ + z - 2 * π * k by ring] at h3
  linarith [hx k]

lemma n77_af5_a_le {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ w ∈ closedBall (x₀ : ℂ) 0.54,
    ∀ s ∈ closedBall (0 : ℂ) (3 / 2), ‖Econv (w, s)‖ ≤ M) (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖n77_af5_a x₀ k z‖ ≤ n48_fm (π / 3 - 1 / 2) ^ (-1 / 2 : ℝ) * (M + 1) := by
  rw [n77_af5_a, norm_mul]
  have hE : ‖n77_af5_Et k ((x₀ : ℂ) + z)‖ ≤ M + 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [n77_af5_Et, ↓reduceIte, norm_one]; linarith
    · simp only [n77_af5_Et, (Nat.pos_iff_ne_zero.1 hk), ↓reduceIte]
      have hb : (x₀ : ℂ) + z ∈ closedBall (x₀ : ℂ) 0.54 := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith
      have := n77_af5_coef hx hM hb (k - 1)
      have h2 : M * (2 / 3) ^ (k - 1) ≤ M :=
        mul_le_of_le_one_right hM0 (pow_le_one₀ (by norm_num) (by norm_num))
      linarith
  exact mul_le_mul (n77_af5_amp_le hx h0 h1 hz) hE (norm_nonneg _)
    (Real.rpow_nonneg (n48_fm_pos (by linarith [Real.pi_gt_three])).le _)

end amp

/-- `1 + Σ_{k<K} k!E_k(û)τ^{k+1} = Σ_{k≤K} w_kẼ_k(û)τ^k`. -/
lemma n77_af5_Bsum (K : ℕ) (w τ : ℂ) :
    1 + ∑ k ∈ Finset.range K, (k.factorial : ℂ) * n76_jd_Ek k w * τ ^ (k + 1) =
      ∑ k ∈ Finset.range (K + 1), n77_af5_wt k * n77_af5_Et k w * τ ^ k := by
  rw [Finset.sum_range_succ']
  simp only [n77_af5_wt, n77_af5_Et, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    pow_zero, mul_one]
  ring

/-! ### Combinatorics -/

/-- The triangular rearrangement. -/
lemma n77_af5_tri (f : ℕ → ℕ → ℂ) (t : ℂ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ∑ n ∈ Finset.range (K - k), f k n * t ^ (k + n) =
      ∑ j ∈ Finset.range K, (∑ k ∈ Finset.range (j + 1), f k (j - k)) * t ^ j := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e : ∀ k ∈ Finset.range (K + 1), ∑ n ∈ Finset.range (K + 1 - k), f k n * t ^ (k + n) =
        ∑ n ∈ Finset.range (K - k), f k n * t ^ (k + n) + f k (K - k) * t ^ K := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      rw [show K + 1 - k = K - k + 1 by omega, Finset.sum_range_succ,
        show k + (K - k) = K by omega]
    calc ∑ k ∈ Finset.range (K + 1 + 1), ∑ n ∈ Finset.range (K + 1 - k), f k n * t ^ (k + n)
        = ∑ k ∈ Finset.range (K + 1), ∑ n ∈ Finset.range (K + 1 - k), f k n * t ^ (k + n) := by
          rw [Finset.sum_range_succ, Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero]
      _ = ∑ k ∈ Finset.range (K + 1), (∑ n ∈ Finset.range (K - k), f k n * t ^ (k + n) +
            f k (K - k) * t ^ K) := Finset.sum_congr rfl e
      _ = _ := by
          rw [Finset.sum_add_distrib, ih, ← Finset.sum_mul,
            Finset.sum_range_succ (fun j ↦ (∑ k ∈ Finset.range (j + 1), f k (j - k)) * t ^ j)]

lemma n77_af5_fact {k K : ℕ} (hk : 1 ≤ k) (hkK : k ≤ K) :
    (k - 1).factorial * (K - k).factorial ≤ K.factorial := by
  have h := Nat.factorial_mul_factorial_dvd_factorial_add (k - 1) (K - k)
  rw [show k - 1 + (K - k) = K - 1 by omega] at h
  exact (Nat.le_of_dvd (Nat.factorial_pos _) h).trans (Nat.factorial_le (Nat.sub_le K 1))

lemma n77_af5_wt_le {k K : ℕ} (hkK : k ≤ K) :
    ‖n77_af5_wt k‖ * (K - k).factorial ≤ K.factorial := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [n77_af5_wt]
  · simp only [n77_af5_wt, (Nat.pos_iff_ne_zero.1 hk), ↓reduceIte, Complex.norm_natCast]
    exact_mod_cast n77_af5_fact hk hkK

end MockTheta.N77
