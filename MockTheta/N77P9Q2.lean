module

public import MockTheta.N77P9Q1
public import MockTheta.N76DP364
public import MockTheta.N62GHeight
import Mathlib.Tactic

/-!
# v279 Lemma P383, part 2: the five pieces

Bounds for `D(w) = V(w) − V(w₀)` (`V = n53_V a`) on the pieces of the contour `C_{a,ε}`:

* `n77_p9_C4`: on the saddle line `w = w₀ + sd` (`s ∈ [−2η₀, 2(π − η₀)]`),
  `Im D ≥ s²/4`, `Re D ≤ −s²/4` (comparison of second derivatives with `Ṽ″ = V″`);
* `n77_p9_C3`: on the top edge `r + iπ`, `0 ≤ r ≤ r_top`: `Im D ≥ (π − η₀)²`,
  `Re D ≤ −(π − η₀)²` (monotonicity of `Im V` and `Re V` along the edge);
* `n77_p9_C2`: on the ray of zeros `iπ + iue^{iε}`, `uc ≤ π`:
  `Im(e^{−iε}(V(w) − V(iπ))) ≥ ½u² sin ε` (`Im Li₂ ≥ 0`, `Re Li₂ ≤ π²/6` on the unit disc);
* `n77_p9_C1`: on the left ray `r + 2πi`, `r ≤ r_U = −π tan ε`:
  `Im(e^{−iε}(V(w) − V(U))) ≥ 2πa·cos ε·t + sin ε·(t²/2 − π²/3)`, `t = r_U − r`;
* `n77_p9_C5`: on the real axis `r ≥ r_bot ≥ 5`, for `a ≤ 0.14`:
  `Im(e^{−iε}(V(r) − V(r_bot))) ≥ 5(r − r_bot)`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N46 MockTheta.N49 MockTheta.N53 MockTheta.N62 MockTheta.N76

/-- The point `w₀ + sd` of the saddle line. -/
def n77_p9_lp (a s : ℝ) : ℂ := n53_w0 a + (s : ℂ) * n77_p9_dd

lemma n77_p9_lp_re (a s : ℝ) : (n77_p9_lp a s).re = n46_r0 a - Real.sqrt 3 / 2 * s := by
  simp [n77_p9_lp, n77_p9_dd, n53_vv_w0_re]; ring

lemma n77_p9_lp_im (a s : ℝ) : (n77_p9_lp a s).im = n46_eta0 a + s / 2 := by
  simp [n77_p9_lp, n77_p9_dd, n53_vv_w0_im]; ring

lemma n77_p9_dd_norm : ‖n77_p9_dd‖ = 1 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have : ‖n77_p9_dd‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, normSq_apply]; simp [n77_p9_dd]; nlinarith
  nlinarith [norm_nonneg n77_p9_dd]

lemma n77_p9_lp_dist (a s : ℝ) : ‖n77_p9_lp a s - n53_w0 a‖ = |s| := by
  simp [n77_p9_lp, n77_p9_dd_norm]

lemma n77_p9_lp_zero (a : ℝ) : n77_p9_lp a 0 = n53_w0 a := by simp [n77_p9_lp]

lemma n77_p9_Vtp_w0 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (hr : 0 < n46_r0 a) :
    n77_p9_Vtp a (n53_w0 a) = 0 := by
  have hη0 := n53_vv_eta0_pos h0 h1
  have hηπ := n53_vv_eta0_lt h0 h1
  set U : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ z.im < π}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))
  have hw0 : n53_w0 a ∈ U := ⟨by rw [n53_vv_w0_re]; exact hr, by rw [n53_vv_w0_im]; exact hη0,
    by rw [n53_vv_w0_im]; exact hηπ⟩
  have heq : n53_V a =ᶠ[𝓝 (n53_w0 a)] n77_p9_Vt a := by
    filter_upwards [hU.mem_nhds hw0] with z hz
    exact n77_p9_V_eq_Vt a hz.1.le hz.2.1.le hz.2.2.le
  have hs : 1 + cexp (n53_w0 a) ∈ slitPlane := by
    rw [n53_exp_w0 h0 h1, mem_slitPlane_iff]; right
    simp only [add_im, one_im, zero_add]; exact (n46_W_im_pos h0 h1).ne'
  have hV := n53_vl_hasDerivAt_V a hs
  have hVt := n77_p9_Vt_deriv a (show 0 < (n53_w0 a).re by rw [n53_vv_w0_re]; exact hr)
  have hu := hVt.unique (hV.congr_of_eventuallyEq heq.symm)
  rw [hu]; exact n53_vc_Vp_w0 h0 h1

/-! ### `C₄` -/

theorem n77_p9_C4 {a : ℝ} (h0 : 0 < a) (h1 : a < 1)
    (htop : 0 < n46_r0 a - Real.sqrt 3 * (π - n46_eta0 a)) {s : ℝ}
    (hs1 : -(2 * n46_eta0 a) ≤ s) (hs2 : s ≤ 2 * (π - n46_eta0 a)) :
    s ^ 2 / 4 ≤ (n53_V a (n77_p9_lp a s) - n53_V a (n53_w0 a)).im ∧
      (n53_V a (n77_p9_lp a s) - n53_V a (n53_w0 a)).re ≤ -(s ^ 2 / 4) := by
  have hη0 := n53_vv_eta0_pos h0 h1
  have hηπ := n53_vv_eta0_lt h0 h1
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hr0 : 0 < n46_r0 a := by
    nlinarith [mul_nonneg hs3 (show 0 ≤ π - n46_eta0 a by linarith)]
  have hpt : ∀ σ, -(2 * n46_eta0 a) ≤ σ → σ ≤ 2 * (π - n46_eta0 a) →
      0 ≤ (n77_p9_lp a σ).im ∧ (n77_p9_lp a σ).im ≤ π ∧
      Real.sqrt 3 * (π - (n77_p9_lp a σ).im) ≤ (n77_p9_lp a σ).re ∧
      0 < (n77_p9_lp a σ).re := by
    intro σ hσ1 hσ2
    rw [n77_p9_lp_re, n77_p9_lp_im]
    have hm : 0 ≤ Real.sqrt 3 * (π - (n46_eta0 a + σ / 2)) :=
      mul_nonneg hs3 (by linarith)
    refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩
  have hpt' : ∀ σ ∈ uIcc 0 s, 0 ≤ (n77_p9_lp a σ).im ∧ (n77_p9_lp a σ).im ≤ π ∧
      Real.sqrt 3 * (π - (n77_p9_lp a σ).im) ≤ (n77_p9_lp a σ).re ∧
      0 < (n77_p9_lp a σ).re := by
    intro σ hσ
    have h' : σ ∈ Icc (-(2 * n46_eta0 a)) (2 * (π - n46_eta0 a)) := by
      have hsub : uIcc 0 s ⊆ Icc (-(2 * n46_eta0 a)) (2 * (π - n46_eta0 a)) :=
        uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨hs1, hs2⟩
      exact hsub hσ
    exact hpt σ h'.1 h'.2
  have hlin : ∀ σ : ℝ, HasDerivAt (fun σ : ℝ ↦ n77_p9_lp a σ) n77_p9_dd σ := by
    intro σ
    have := ((hasDerivAt_id σ).ofReal_comp.mul_const n77_p9_dd).const_add (n53_w0 a)
    simpa [n77_p9_lp] using this
  have hF : ∀ σ ∈ uIcc 0 s, HasDerivAt (fun σ : ℝ ↦ n77_p9_Vt a (n77_p9_lp a σ))
      (n77_p9_Vtp a (n77_p9_lp a σ) * n77_p9_dd) σ :=
    fun σ hσ ↦ (n77_p9_Vt_deriv a (hpt' σ hσ).2.2.2).comp σ (hlin σ)
  have hF1 : ∀ σ ∈ uIcc 0 s, HasDerivAt (fun σ : ℝ ↦ n77_p9_Vtp a (n77_p9_lp a σ) * n77_p9_dd)
      (n77_p9_Vt2 (n77_p9_lp a σ) * n77_p9_dd ^ 2) σ := by
    intro σ hσ
    have := ((n77_p9_Vtp_deriv a (hpt' σ hσ).2.2.2).comp σ (hlin σ)).mul_const n77_p9_dd
    exact this.congr_deriv (by ring)
  have hq : ∀ σ ∈ uIcc 0 s, HasDerivAt (fun σ : ℝ ↦ σ ^ 2 / 4) (σ / 2) σ := by
    intro σ _
    have := (hasDerivAt_pow 2 σ).div_const 4
    convert this using 1; push_cast; ring
  have hq1 : ∀ σ ∈ uIcc 0 s, HasDerivAt (fun σ : ℝ ↦ σ / 2) (1 / 2) σ :=
    fun σ _ ↦ (hasDerivAt_id σ).div_const 2
  have hV0 := n77_p9_Vtp_w0 h0 h1 hr0
  have hIm := n53_vc_compare
    (f := fun σ ↦ (n77_p9_Vt a (n77_p9_lp a σ)).im - (n77_p9_Vt a (n53_w0 a)).im)
    (f1 := fun σ ↦ (n77_p9_Vtp a (n77_p9_lp a σ) * n77_p9_dd).im)
    (f2 := fun σ ↦ (n77_p9_Vt2 (n77_p9_lp a σ) * n77_p9_dd ^ 2).im)
    (q := fun σ ↦ σ ^ 2 / 4) (q1 := fun σ ↦ σ / 2) (q2 := fun _ ↦ 1 / 2) (x₀ := 0) (x := s)
    (fun σ hσ ↦ (n46_hasDerivAt_im (hF σ hσ)).sub_const _)
    (fun σ hσ ↦ n46_hasDerivAt_im (hF1 σ hσ)) hq hq1
    (by simp [n77_p9_lp_zero]) (by simp [n77_p9_lp_zero, hV0])
    (fun σ hσ ↦ (n77_p9_C4_V2 (hpt' σ hσ).1 (hpt' σ hσ).2.1 (hpt' σ hσ).2.2.1
      (hpt' σ hσ).2.2.2).1)
  have hRe := n53_vc_compare
    (f := fun σ ↦ -((n77_p9_Vt a (n77_p9_lp a σ)).re - (n77_p9_Vt a (n53_w0 a)).re))
    (f1 := fun σ ↦ -(n77_p9_Vtp a (n77_p9_lp a σ) * n77_p9_dd).re)
    (f2 := fun σ ↦ -(n77_p9_Vt2 (n77_p9_lp a σ) * n77_p9_dd ^ 2).re)
    (q := fun σ ↦ σ ^ 2 / 4) (q1 := fun σ ↦ σ / 2) (q2 := fun _ ↦ 1 / 2) (x₀ := 0) (x := s)
    (fun σ hσ ↦ ((n46_hasDerivAt_re (hF σ hσ)).sub_const _).neg)
    (fun σ hσ ↦ (n46_hasDerivAt_re (hF1 σ hσ)).neg) hq hq1
    (by simp [n77_p9_lp_zero]) (by simp [n77_p9_lp_zero, hV0])
    (fun σ hσ ↦ by
      have := (n77_p9_C4_V2 (hpt' σ hσ).1 (hpt' σ hσ).2.1 (hpt' σ hσ).2.2.1
        (hpt' σ hσ).2.2.2).2
      linarith)
  have hs := hpt s hs1 hs2
  have h00 := hpt 0 (by linarith) (by linarith)
  rw [n77_p9_lp_zero] at h00
  rw [n77_p9_V_eq_Vt a hs.2.2.2.le hs.1 hs.2.1, n77_p9_V_eq_Vt a h00.2.2.2.le h00.1 h00.2.1]
  rw [sub_im, sub_re]
  constructor <;> linarith

/-! ### `C₃` -/

theorem n77_p9_C3 {a : ℝ} (h0 : 0 < a) (h1 : a < 1)
    (htop : 0 < n46_r0 a - Real.sqrt 3 * (π - n46_eta0 a)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ n46_r0 a - Real.sqrt 3 * (π - n46_eta0 a)) :
    (π - n46_eta0 a) ^ 2 ≤ (n53_V a (n53_vc_vt r π) - n53_V a (n53_w0 a)).im ∧
      (n53_V a (n53_vc_vt r π) - n53_V a (n53_w0 a)).re ≤ -(π - n46_eta0 a) ^ 2 := by
  have F := n53_vc_facts h0 h1
  have hηπ := n53_vv_eta0_lt h0 h1
  set rt := n46_r0 a - Real.sqrt 3 * (π - n46_eta0 a) with hrt
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hrt0 : rt ≤ n46_r0 a := by
    have := mul_nonneg hs3 (show 0 ≤ π - n46_eta0 a by linarith); linarith
  have hwt : n77_p9_lp a (2 * (π - n46_eta0 a)) = n53_vc_vt rt π := by
    apply Complex.ext
    · rw [n77_p9_lp_re, n53_vc_vt_re]; ring
    · rw [n77_p9_lp_im, n53_vc_vt_im]; ring
  have h4 := n77_p9_C4 h0 h1 htop (s := 2 * (π - n46_eta0 a)) (by linarith [F.e0]) le_rfl
  rw [hwt] at h4
  have hsq : (2 * (π - n46_eta0 a)) ^ 2 / 4 = (π - n46_eta0 a) ^ 2 := by ring
  rw [hsq] at h4
  have him : (n53_V a (n53_vc_vt rt π)).im ≤ (n53_V a (n53_vc_vt r π)).im := by
    rw [n53_vc_C3_im_pos a hr0, n53_vc_C3_im_pos a htop.le]
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le h0.le) (sub_nonneg.2 hr1)]
  have hre : (n53_V a (n53_vc_vt r π)).re ≤ (n53_V a (n53_vc_vt rt π)).re := by
    have hm := n53_vc_G_mono F (show r ∈ Icc 0 (max (n46_r0 a) 0) from
      ⟨hr0, hr1.trans (hrt0.trans (le_max_left _ _))⟩)
      (show rt ∈ Icc 0 (max (n46_r0 a) 0) from ⟨htop.le, hrt0.trans (le_max_left _ _)⟩) hr1
    rw [n53_vc_C3_re_pos a hr0, n53_vc_C3_re_pos a htop.le]; exact hm
  rw [sub_im, sub_re] at h4 ⊢
  constructor <;> linarith [h4.1, h4.2]

/-! ### `C₂` -/

/-- The point `iπ + iue^{iε} = −u sin ε + i(π + u cos ε)` of the ray of zeros. -/
lemma n77_p9_ray_eq (u ε : ℝ) :
    I * π + u * I * cexp (ε * I) = n53_vc_vt (-(u * Real.sin ε)) (π + u * Real.cos ε) := by
  rw [Complex.exp_mul_I, n53_vc_vt]
  push_cast
  linear_combination ((u : ℂ) * Complex.sin ε) * I_sq

theorem n77_p9_C2 (a : ℝ) {ε u : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ π / 2) (hu : 0 ≤ u)
    (huc : u * Real.cos ε ≤ π) :
    u ^ 2 * Real.sin ε / 2 ≤ (cexp (-((ε : ℂ) * I)) *
      (n53_V a (n53_vc_vt (-(u * Real.sin ε)) (π + u * Real.cos ε)) -
        n53_V a (n53_vc_vt 0 π))).im := by
  have hpi := Real.pi_pos
  have hc : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hε1⟩
  have hs : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε0 (by linarith)
  set c := Real.cos ε
  set s := Real.sin ε
  have hcs : c ^ 2 + s ^ 2 = 1 := by simp only [c, s]; rw [Real.cos_sq_add_sin_sq]
  -- the dilogarithm at the two points
  have h0 : -cexp (n53_vc_vt 0 π) = 1 := by
    rw [n53_vc_vt]; simp
  set z := -cexp (n53_vc_vt (-(u * s)) (π + u * c)) with hz
  have hz' : z = ((Real.exp (-(u * s)) : ℝ) : ℂ) * cexp (((u * c : ℝ) : ℂ) * I) := by
    rw [hz, n53_vc_vt, n53_vl_neg_exp_vert]
    congr 2; push_cast; ring
  have hzn : ‖z‖ ≤ 1 := by
    rw [hz', norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  have hzi : 0 ≤ z.im := by
    rw [hz', Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [mul_im, ofReal_re, ofReal_im, add_im, mul_re, I_re, I_im, add_re]
    have : 0 ≤ Real.sin (u * c) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hu hc) huc
    nlinarith [Real.exp_pos (-(u * s))]
  have hLi := n62_g_Li2c_im_nonneg hzn hzi
  have hLr : (Li2c z).re ≤ π ^ 2 / 6 := (Complex.re_le_norm _).trans (n53_vl_norm_le hzn)
  rw [n76_im_rot, sub_im, sub_re, n53_vv_im_V, n53_vv_im_V, n53_vv_re_V, n53_vv_re_V, h0,
    n53_vl_one, ← hz]
  simp only [n53_vc_vt_re, n53_vc_vt_im, ofReal_re, ofReal_im]
  have h' : u ^ 2 * s * c ^ 2 + u ^ 2 * s * s ^ 2 = u ^ 2 * s := by
    rw [← mul_add, hcs, mul_one]
  nlinarith [mul_nonneg hc hLi, mul_nonneg hs (show 0 ≤ π ^ 2 / 6 - (Li2c z).re by linarith)]

/-! ### `C₁` -/

theorem n77_p9_C1 {a ε r : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < π / 2)
    (hr : r ≤ -(π * Real.tan ε)) :
    2 * π * a * Real.cos ε * (-(π * Real.tan ε) - r) +
        Real.sin ε * ((-(π * Real.tan ε) - r) ^ 2 / 2 - π ^ 2 / 3) ≤
      (cexp (-((ε : ℂ) * I)) * (n53_V a (n53_vc_vt r (2 * π)) -
        n53_V a (n53_vc_vt (-(π * Real.tan ε)) (2 * π)))).im := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
  have hs : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε0 (by linarith)
  have htan : 0 ≤ Real.tan ε := by rw [Real.tan_eq_sin_div_cos]; positivity
  set rU := -(π * Real.tan ε) with hrU
  have hrU0 : rU ≤ 0 := by have := mul_nonneg hpi.le htan; linarith
  have hL : ∀ ρ : ℝ, ρ ≤ 0 → |(Li2c (-cexp (n53_vc_vt ρ (2 * π)))).re| ≤ π ^ 2 / 6 := by
    intro ρ hρ
    refine (abs_re_le_norm _).trans (n53_vl_norm_le ?_)
    rw [n53_vc_exp_2pi, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (Real.exp_pos ρ)]
    exact Real.exp_le_one_iff.2 hρ
  have h1 := abs_le.1 (hL r (hr.trans hrU0))
  have h2 := abs_le.1 (hL rU hrU0)
  rw [n76_im_rot, sub_im, sub_re, n53_vc_C1_im, n53_vc_C1_im, n53_vv_re_V, n53_vv_re_V]
  simp only [n53_vc_vt_re, n53_vc_vt_im]
  have ht : 0 ≤ rU - r := by linarith
  nlinarith [mul_nonneg hs (mul_nonneg ht (show 0 ≤ -rU by linarith)),
    mul_nonneg hs (show 0 ≤ π ^ 2 / 3 - ((Li2c (-cexp (n53_vc_vt r (2 * π)))).re -
      (Li2c (-cexp (n53_vc_vt rU (2 * π)))).re) by linarith)]

/-! ### `C₅` -/

theorem n77_p9_C5 {a ε r rb : ℝ} (ha : a ≤ 7 / 50) (hε0 : 0 ≤ ε) (hε1 : ε ≤ π / 2)
    (hrb : 5 ≤ rb) (hr : rb ≤ r) :
    5 * (r - rb) ≤ (cexp (-((ε : ℂ) * I)) * (n53_V a (r : ℂ) - n53_V a (rb : ℂ))).im := by
  have hpi := Real.pi_gt_three
  have hc : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hε1⟩
  have hs : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε0 (by linarith)
  have hcs : 1 ≤ Real.cos ε + Real.sin ε := by
    have h := Real.cos_sq_add_sin_sq ε
    have : Real.cos ε ≤ 1 := Real.cos_le_one ε
    have : Real.sin ε ≤ 1 := Real.sin_le_one ε
    nlinarith
  -- `Re V(r) + 5r` is antitone on `[rb, ∞)`
  have hanti : (n53_V a (r : ℂ)).re + 5 * r ≤ (n53_V a (rb : ℂ)).re + 5 * rb := by
    have hd : ∀ y, HasDerivAt (fun y : ℝ ↦ (n53_V a (y : ℂ)).re + 5 * y)
        (-y - Real.log (1 + Real.exp y) + 5) y := fun y ↦
      (n53_vc_hasDerivAt_reV_real a y).add (by simpa using (hasDerivAt_id y).const_mul 5)
    have hA : AntitoneOn (fun y : ℝ ↦ (n53_V a (y : ℂ)).re + 5 * y) (Icc rb r) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (continuous_iff_continuousAt.2 fun y ↦ (hd y).continuousAt).continuousOn
        (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
      rw [interior_Icc] at hy
      rw [(hd y).deriv]
      have : 0 ≤ Real.log (1 + Real.exp y) :=
        Real.log_nonneg (by linarith [Real.exp_pos y])
      linarith [hy.1]
    exact hA ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
  rw [n76_im_rot, sub_im, sub_re, n53_vc_C5_im, n53_vc_C5_im]
  have ht : 0 ≤ r - rb := by linarith
  have h5 : 5 ≤ 2 * π * (1 - a) := by nlinarith
  nlinarith [mul_nonneg hc ht, mul_nonneg hs ht, mul_nonneg (mul_nonneg hc ht)
    (show 0 ≤ 2 * π * (1 - a) - 5 by linarith)]

end MockTheta.N77
