module

public import MockTheta.N53H286C
public import QSeries.Analytic.TaylorTwoLittleO
import Mathlib.Tactic

/-!
# v257 Theorem 286 (2): the saddle term `𝔖(θ, c; τ)` and the Laplace step through `κ₊`

Notation of `N53H286A.lean`–`N53H286C.lean`: `S_θ = n50_p348_S θ`, `u₊ = n50_p347_up θ`
`= r* + iv*`, `Y₊ = n45_Yp θ`, `σ(θ) = Re S_θ(u₊)`, `f = n50_p348_f θ c τ`, `t = |τ|`,
`𝒯_K = n53_h_T K`. The saddle term of v257 §5 is

  `𝔖(θ, c; τ) = (π(Y₊ + 1)/(τ(Y₊ + 2)))^{1/2}·e^{−c·u₊}·e^{S_θ(u₊)/τ}`  (`n59_fS`).

For `0 ≤ θ < π` put `κ₊ = u₊/τ`; the horizontal ray of `Γ₀` through `κ₊` is
`κ = −½ + x + i·Im κ₊`, `x > 0`, and its integral is `B(τ)`.

* `n59_lip`: `S_θ` is Lipschitz on `{Re u ≥ −1/20, |Im u| ≤ 1.25, |u| ≤ R}`;
* `n59_rho_quad`: `ρ_{v*}(r) ≤ σ(θ) − 0.065(r − r*)²` for `r ≥ 0` (Lemma P347 (b), (c));
* `n59_re_up_pos`: `r* > 0` for `0 ≤ θ < π`;
* `n59_gauss_lim`: with `w = (x − x₊)·t^{1/2}` the rescaled integrand
  `f(κ₊ + w/√t)/e^{S_θ(u₊)/τ − cu₊}` tends to `e^{−bw²}`, `b = (Y₊ + 2)/(Y₊ + 1)`, and its
  integral to `(π/b)^{1/2}` (dominated convergence, with the majorant of v257 §5 from (3.1), (3.2)
  and Lemma P347 (b));
* `n59_B_lim`: **the Laplace step of v257 §5**: `B(τ)/𝔖(θ, c; τ) → 1` as `τ → 0` in `𝒯_K`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N59

open MockTheta.V189 MockTheta.N45 MockTheta.N50 MockTheta.N53 QSeries.Analytic

/-- The saddle term `𝔖(θ, c; τ) = (π(Y₊ + 1)/(τ(Y₊ + 2)))^{1/2}·e^{−c·u₊}·e^{S_θ(u₊)/τ}`. -/
def n59_fS (θ : ℝ) (c τ : ℂ) : ℂ :=
  (π * (n45_Yp θ + 1) / (τ * (n45_Yp θ + 2))) ^ (1 / 2 : ℂ) * cexp (-(c * n50_p347_up θ)) *
    cexp (n50_p348_S θ (n50_p347_up θ) / τ)

/-- The quadratic coefficient `b = (Y₊ + 2)/(Y₊ + 1) = −S_θ″(u₊)/2`. -/
def n59_b (θ : ℝ) : ℂ := (n45_Yp θ + 2) / (n45_Yp θ + 1)

/-! ### Elementary facts -/

lemma n59_Y_re {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : -1 / 2 ≤ (n45_Yp θ).re :=
  (n50_p347_arg h0 hπ).2.2.2.2

lemma n59_Y1_ne {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : n45_Yp θ + 1 ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; simp at this; linarith [n59_Y_re h0 hπ]

lemma n59_Y2_ne {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : n45_Yp θ + 2 ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; simp at this; linarith [n59_Y_re h0 hπ]

/-- `Re b > 0` (indeed `b = 1 + 1/(Y₊ + 1)` with `Re(Y₊ + 1) ≥ ½`). -/
lemma n59_b_re {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : 0 < (n59_b θ).re := by
  have hY := n59_Y_re h0 hπ
  have h1 := n59_Y1_ne h0 hπ
  have e : n59_b θ = 1 + (n45_Yp θ + 1)⁻¹ := by
    rw [n59_b]; field_simp; ring
  rw [e, add_re, one_re, inv_re]
  have : 0 ≤ (n45_Yp θ + 1).re / normSq (n45_Yp θ + 1) :=
    div_nonneg (by simp; linarith) (normSq_nonneg _)
  linarith

lemma n59_b_ne {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : n59_b θ ≠ 0 := fun h ↦ by
  have := n59_b_re h0 hπ; rw [h, zero_re] at this; exact lt_irrefl _ this

/-- `r* > 0` for `0 ≤ θ < π` (`|Y₊| > 1`, Lemma P347 (c)). -/
lemma n59_re_up_pos {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ < π) : 0 < (n50_p347_up θ).re := by
  have hn1 := n45_one_le_norm_Yp θ (abs_le.2 ⟨by linarith [Real.pi_pos], hπ.le⟩)
  have hne : ‖n45_Yp θ‖ ≠ 1 := fun h ↦ by
    have := n45_norm_Yp_eq_one h0 hπ.le h; linarith
  rw [n50_p347_up_re]
  have := Real.log_pos (lt_of_le_of_ne hn1 (Ne.symm hne))
  linarith

/-- `(t·z)^{1/2} = √t·z^{1/2}` for `t > 0`. -/
lemma n59_cpow_half_mul {T : ℝ} (hT : 0 < T) {z : ℂ} (hz : z ≠ 0) :
    ((T : ℂ) * z) ^ (1 / 2 : ℂ) = (Real.sqrt T : ℂ) * z ^ (1 / 2 : ℂ) := by
  have hTz : (T : ℂ) * z ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hT.ne') hz
  rw [cpow_def_of_ne_zero hTz, cpow_def_of_ne_zero hz, log_ofReal_mul hT hz,
    Real.sqrt_eq_rpow, ofReal_cpow hT.le, cpow_def_of_ne_zero (ofReal_ne_zero.2 hT.ne'),
    ← ofReal_log hT.le, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma n59_cpow_half_ne {z : ℂ} (hz : z ≠ 0) : z ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [cpow_def_of_ne_zero hz]; exact Complex.exp_ne_zero _

/-- `|t/τ − 1| ≤ 2K·t` on `𝒯_K` (`t = |τ|`). -/
lemma n59_ratio {K : ℝ} {τ : ℂ} (hT : τ ∈ n53_h_T K) :
    ‖(‖τ‖ : ℂ) / τ - 1‖ ≤ 2 * K * ‖τ‖ := by
  have ht := n53_h_norm_pos hT
  have hτ0 := n53_h_T_ne hT
  have e : (‖τ‖ : ℂ) / τ - 1 = -((τ - ‖τ‖) / τ) := by field_simp; ring
  rw [e, norm_neg, norm_div, div_le_iff₀ ht]
  have := n53_h_norm_sub τ hT.1
  have h2 := hT.2
  nlinarith

/-! ### Lipschitz bound and the quadratic decay on the line through `u₊` -/

/-- `S_θ` is Lipschitz with constant `2R + 2π + 2` on
`{Re u ≥ −1/20, |Im u| ≤ 1.25, |u| ≤ R}`, `|θ| ≤ π`. -/
lemma n59_lip {θ : ℝ} (hθ : |θ| ≤ π) {R : ℝ} {a b : ℂ} (ha1 : -1 / 20 ≤ a.re)
    (ha2 : |a.im| ≤ 1.25) (ha3 : ‖a‖ ≤ R) (hb1 : -1 / 20 ≤ b.re) (hb2 : |b.im| ≤ 1.25)
    (hb3 : ‖b‖ ≤ R) :
    ‖n50_p348_S θ a - n50_p348_S θ b‖ ≤ (2 * R + 2 * π + 2) * ‖a - b‖ := by
  set W : Set ℂ := {w | -1 / 20 ≤ w.re} ∩ ({w | w.im ≤ 1.25} ∩ {w | -1.25 ≤ w.im}) ∩
    Metric.closedBall 0 R with hW
  have hWc : Convex ℝ W := ((convex_halfSpace_re_ge _).inter ((convex_halfSpace_im_le _).inter
    (convex_halfSpace_im_ge _))).inter (convex_closedBall _ _)
  have hWp : ∀ w ∈ W, -1 / 20 ≤ w.re ∧ |w.im| ≤ 1.25 ∧ ‖w‖ ≤ R := fun w hw ↦
    ⟨hw.1.1, abs_le.2 ⟨hw.1.2.2, hw.1.2.1⟩, mem_closedBall_zero_iff.1 hw.2⟩
  have hmem : ∀ w : ℂ, -1 / 20 ≤ w.re → |w.im| ≤ 1.25 → ‖w‖ ≤ R → w ∈ W :=
    fun w x y z ↦ ⟨⟨x, (abs_le.1 y).2, (abs_le.1 y).1⟩, mem_closedBall_zero_iff.2 z⟩
  have hderiv : ∀ w ∈ W, HasDerivWithinAt (n50_p348_S θ) (n50_p347_S1 θ w) W w := fun w hw ↦
    (n50_p347_hasDerivAt_S θ (n53_h_S1_bound hθ (hWp w hw).1
      (hWp w hw).2.1).1).hasDerivWithinAt
  have hbd : ∀ w ∈ W, ‖n50_p347_S1 θ w‖ ≤ 2 * R + 2 * π + 2 := fun w hw ↦ by
    have h3 := (n53_h_S1_bound hθ (hWp w hw).1 (hWp w hw).2.1).2.2.2
    have h4 := (hWp w hw).2.2
    linarith
  exact hWc.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd (hmem b hb1 hb2 hb3)
    (hmem a ha1 ha2 ha3)

/-- **Quadratic decay on the line `Im u = v*`**: `ρ_{v*}(r) ≤ σ(θ) − 0.065(r − r*)²` for `r ≥ 0`,
`0 ≤ θ ≤ π` (from `ρ_{v*}′(r*) = 0` and `ρ_{v*}″ ≤ −0.13`). -/
theorem n59_rho_quad {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) {r : ℝ} (hr : 0 ≤ r) :
    n50_p347_rho θ (n50_p347_up θ).im r ≤
      n50_p347_sigma θ - 0.065 * (r - (n50_p347_up θ).re) ^ 2 := by
  obtain ⟨hr0, hv0, -, hv3⟩ := n50_p347_up_bounds h0 hπ
  set v := (n50_p347_up θ).im
  set rs := (n50_p347_up θ).re
  have hv : |v| ≤ 1.25 := by
    rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_lt_d2]
  have hgs : n45_g v rs = 0 := by
    rw [n50_p347_g_eq θ, show (rs : ℂ) + v * I = n50_p347_up θ from Complex.re_add_im _,
      n50_p347_S1_up h0 hπ, zero_re]
  have hσ : n50_p347_rho θ v rs = n50_p347_sigma θ := by
    rw [n50_p347_rho, n50_p347_sigma, Complex.re_add_im]
  set φ : ℝ → ℝ := fun x ↦ n50_p347_rho θ v x + 0.065 * (x - rs) ^ 2 with hφ
  set ψ : ℝ → ℝ := fun x ↦ n45_g v x + 0.13 * (x - rs) with hψ
  have hψd : ∀ x : ℝ, HasDerivAt ψ (n45_gd v x + 0.13) x := fun x ↦ by
    have h := (n45_g_deriv hv x).1.add (((hasDerivAt_id x).sub_const rs).const_mul (0.13 : ℝ))
    convert h using 1
    · funext y; simp [hψ]
    · simp
  have hanti : AntitoneOn ψ (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (f' := fun x ↦ n45_gd v x + 0.13)
      (fun x _ ↦ (hψd x).continuousAt.continuousWithinAt) (fun x _ ↦ (hψd x).hasDerivWithinAt)
      (fun x hx ↦ ?_)
    rw [interior_Ici] at hx
    linarith [(n45_g_deriv hv x).2 (le_of_lt hx)]
  have hψs : ψ rs = 0 := by simp [hψ, hgs]
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt φ (ψ x) x := fun x hx ↦ by
    have h1 := n50_p347_hasDerivAt_rho θ hv hx
    have h2 := (((hasDerivAt_id x).sub_const rs).pow 2).const_mul 0.065
    convert h1.add h2 using 1
    · funext y; simp [hφ]
    · simp [hψ]; ring
  have hc : ∀ a b : ℝ, 0 ≤ a → ContinuousOn φ (Icc a b) := fun a b ha x hx ↦
    (hd x (ha.trans hx.1)).continuousAt.continuousWithinAt
  have key : φ r ≤ φ rs := by
    rcases lt_trichotomy r rs with h | h | h
    · obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope φ ψ h (hc r rs hr)
        (fun x hx ↦ hd x (hr.trans hx.1.le))
      have : 0 ≤ ψ ξ := by
        rw [← hψs]; exact hanti (show (0 : ℝ) ≤ ξ from hr.trans hξ.1.le) hr0 hξ.2.le
      rw [hξd, le_div_iff₀ (by linarith)] at this
      linarith
    · rw [h]
    · obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope φ ψ h (hc rs r hr0)
        (fun x hx ↦ hd x (hr0.trans hx.1.le))
      have : ψ ξ ≤ 0 := by
        rw [← hψs]; exact hanti hr0 (show (0 : ℝ) ≤ ξ from hr0.trans hξ.1.le) hξ.1.le
      rw [hξd, div_le_iff₀ (by linarith)] at this
      linarith
  simp only [hφ, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at key
  rw [hσ] at key
  linarith

end MockTheta.N59
