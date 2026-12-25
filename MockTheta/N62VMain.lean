module

public import MockTheta.N62VContour
import Mathlib.Tactic

/-!
# v22 Theorem 13 (b): the growing state integral `I((a−1)/b)` for `0 ≤ arg x ≤ ε(a)`

Assembly of v22 §3 (Laplace's method on the tilted contour `C′` at complex `x`):

* `n62_v_core`: for `Im x > 0`, `arg x ≤ 60°` and `Im x ≤ (Vol(a)/1800)·Re x`:
  `I((a−1)/b) = M(x)·(1 + O(x))`, from the contour identity (`n62_v_contour`), (L1)
  (`n62_v_L1`), (L2) (`n62_v_bound`, `n62_v_near`), Taylor (`N51.n51_g_taylor`) and Lemma L
  (`QSeries.Analytic.laplace_method_rel`);
* `n62_v_arg`: `0 ≤ arg x ≤ arctan u` (`0 ≤ u ≤ 1`) gives `arg x ≤ π/4` and `Im x ≤ u·Re x`;
* `n62_v_thm13b_explicit`: v22 Theorem 13 (b) with `ε(a) = arctan(Vol(a)/1800)` (the value of
  v252 Theorem 280 (3));
* `n62_v_thm13b`: v22 Theorem 13 (b).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N51
  MockTheta.N53 MockTheta.N54 QSeries.Analytic

section W

variable {a : ℝ} {W : ℂ}

/-- **Laplace's method on `C′` at complex `x`** (v22 §3): for `Im x > 0`, `arg x ≤ 60°` and
`Im x ≤ (Vol(a)/1800)·Re x`, `I((a−1)/b) = M(x)·(1 + O(x))`,
`M(x) = (1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}`. -/
theorem n62_v_core {δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) (hδ : 0 < δ)
    (hδ2 : δ < π / 2 - π / 6) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 < x.im →
      x.im ≤ n53_Vol a / 1800 * x.re → arg x ≤ π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - 1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV a (Complex.log W) / (-2 * π * I * x))‖ ≤
        C * ‖x‖ * ‖1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV a (Complex.log W) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  have FA := n53_vc_facts ha0 ha1
  have he0 := FA.e0
  have he1 := FA.e1
  set r₀ := n46_r0 a with hr₀
  set η₀ := n46_eta0 a with hη₀
  set T := n53_vc_T a with hTdef
  have hT0 := FA.T0
  have hT1 : T ≤ 1 := by nlinarith [FA.T1, FA.pi0]
  have hVT : n53_Vol a / 1800 ≤ T := by
    rw [hTdef, n53_vc_T]
    exact div_le_div_of_nonneg_left FA.V0.le (by positivity) (by nlinarith [FA.pi1])
  have hlogW := n62_v_W_eq ha0 ha1 hW hWi
  set w₀ := Complex.log W with hw₀
  have hw₀' : w₀ = (r₀ : ℂ) + (η₀ : ℂ) * I := by rw [hlogW, ← n53_vc_vt_w0]; rfl
  obtain ⟨c, hc, hL1⟩ := n62_v_L1 ha0 ha1
  obtain ⟨r, hr, C₄, hC₄, A3, hTay⟩ := n51_g_taylor ha0 ha1 hW hWi
  obtain ⟨Cn, hCn, hnear⟩ := n62_v_near ha0 ha1
  set ρ := min η₀ (π - η₀) / 2 with hρ
  have hρ0 : 0 < ρ := by
    have : 0 < min η₀ (π - η₀) := lt_min he0 (by linarith)
    positivity
  set r' := min (min r ρ) 1
  have hr' : 0 < r' := lt_min (lt_min hr hρ0) one_pos
  have hr'r : r' ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hr'ρ : r' ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  set A2 : ℂ := (1 + 2 * W) / (1 + W)
  have hA2 : A2 ≠ 0 := by
    have h1 : 1 + 2 * W ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    exact div_ne_zero h1 (n51_gW_one_ne hWi)
  have hA : 0 < ‖A2‖ := norm_pos_iff.2 hA2
  set D := 1 + |r₀| + |T| with hD
  have hD1 : 1 ≤ D := by have := abs_nonneg r₀; have := abs_nonneg T; linarith
  set E := 2 * Real.exp (63 * π)
  have hE0 : 0 < E := by positivity
  set C2 := E * D + Cn + 2 with hC2
  have hED : 0 ≤ E * D := by positivity
  have hC2p : 0 ≤ C2 := by positivity
  have hC2E : E * D ≤ C2 := by linarith
  have hC2n : Cn ≤ C2 := by linarith
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_method_rel hc hr' hC₄ (norm_nonneg A3) hC2p hA
  refine ⟨2 * π * |K|, min (1 / 4) (T₀ / (2 * π)), lt_min (by norm_num) (by positivity),
    fun x hx0 hx1 hxi hτ harg1 ↦ ?_⟩
  have hx4 : ‖x‖ ≤ 1 / 4 := hx1.trans (min_le_left _ _)
  have hxT : ‖x‖ ≤ T₀ / (2 * π) := hx1.trans (min_le_right _ _)
  have harg0 : 0 ≤ arg x := arg_nonneg_iff.2 hxi.le
  have harg : |arg x| ≤ π / 3 := by rw [abs_of_nonneg harg0]; exact harg1
  have hcone := n54_s_cone hx0 harg0 harg1
  have hxr := n49_re_pos hx0 hcone
  have hxT' : x.im ≤ T * x.re := hτ.trans (mul_le_mul_of_nonneg_right hVT hxr.le)
  have h5 : 5 * x.im ≤ x.re := by
    nlinarith [mul_le_mul_of_nonneg_right (show n53_Vol a / 1800 ≤ 1 / 5 by linarith [FA.V1])
      hxr.le]
  have hδ' : δ < π / 2 - |arg (z9_b x)| := by
    rw [n54_s_arg_b hx0, abs_div, abs_two]; linarith
  set t : ℂ := -2 * π * I * x with ht_def
  have ht : t ≠ 0 := by
    simp only [t]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hpi.ne'))
      I_ne_zero) hx0
  have htn : ‖t‖ = 2 * π * ‖x‖ := n54_s_norm_t x
  have htT : ‖t‖ ≤ T₀ := by
    rw [htn]; rw [le_div_iff₀ (by positivity)] at hxT; linarith
  set F := n54_s_F x (((a : ℂ) - 1) / z9_b x) with hF
  set f : ℝ → ℂ := fun s ↦ F (n62_v_ga a s) * n62_v_dga a s * I with hf
  set V : ℝ → ℂ := fun s ↦ n51_gV a (n62_v_ga a s) with hV
  set V0 := n51_gV a w₀
  have hFc : Continuous (fun s ↦ F (n62_v_ga a s)) := by
    rw [continuous_iff_continuousAt]
    intro s
    have him := n62_v_gam_im_nonneg (r₀ := r₀) (T := T) he0 he1 s
    exact ((n62_g_F_diff hxr _ (by unfold n62_v_ga; linarith)).continuousAt).comp
      (n62_v_gam_cont r₀ η₀ T).continuousAt
  have hfm : AEStronglyMeasurable f :=
    ((hFc.aestronglyMeasurable).mul (n62_v_dgam_meas r₀ η₀ T).aestronglyMeasurable).mul
      aestronglyMeasurable_const
  have hVm : Measurable V := (n51_gm_meas_V a).comp (n62_v_gam_cont r₀ η₀ T).measurable
  have hnr : ∀ s : ℝ, |s| ≤ r' → n62_v_ga a s = w₀ - I * s ∧ n62_v_dga a s = -I := by
    intro s hs
    have hs1 : |s| ≤ η₀ := by
      have := min_le_left η₀ (π - η₀); linarith
    have hs2 : |s| < π - η₀ := by
      have := min_le_right η₀ (π - η₀); linarith
    obtain ⟨e1, e2⟩ := n62_v_gam_near (r₀ := r₀) (T := T) hs1 hs2
    exact ⟨by rw [hw₀']; exact e1, e2⟩
  have hTay' : ∀ s : ℝ, |s| ≤ r' → ‖V s - V0 - A2 / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4 := by
    intro s hs
    simp only [hV, (hnr s hs).1]
    exact hTay s (hs.trans hr'r)
  have hL1' : ∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|) := by
    intro s
    have := hL1 x hx0 hxi.le hτ s
    rw [← hlogW] at this
    exact this
  have hfb : ∀ s : ℝ, ‖f s‖ ≤ C2 * Real.exp (C2 * |s|) * ‖cexp (V s / t)‖ := by
    intro s
    simp only [hf, norm_mul, Complex.norm_I, mul_one]
    have h1 := n62_v_bound ha0 ha1 hx0 hx4 harg0 harg1 hxT' s
    have h2 : ‖n62_v_dga a s‖ ≤ D := n62_v_dgam_norm r₀ η₀ T s
    have hN := norm_nonneg (cexp (V s / t))
    have h3 : 1 ≤ Real.exp (C2 * |s|) := Real.one_le_exp (by positivity)
    calc ‖F (n62_v_ga a s)‖ * ‖n62_v_dga a s‖ ≤ (E * ‖cexp (V s / t)‖) * D :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (E * D) * 1 * ‖cexp (V s / t)‖ := by ring
      _ ≤ C2 * Real.exp (C2 * |s|) * ‖cexp (V s / t)‖ := by gcongr
  have hfl : ∀ s : ℝ, |s| ≤ r' →
      ‖f s - cexp (V s / t)‖ ≤ C2 * ‖t‖ * ‖cexp (V s / t)‖ := fun s hs ↦ by
    obtain ⟨-, e2⟩ := hnr s hs
    have hfs : f s = F (n62_v_ga a s) := by
      simp only [hf, e2]; rw [mul_assoc, neg_mul, I_mul_I, neg_neg, mul_one]
    rw [hfs]
    refine (hnear x hx0 hx4 hcone s (hs.trans hr'ρ)).trans ?_
    have := norm_nonneg (cexp (V s / t))
    have := norm_nonneg t
    gcongr
  obtain ⟨hfi, hb⟩ := hK t ht htT V0 A2 A3 V f hA2 le_rfl le_rfl hVm hfm hTay' hL1' hfb hfl
  -- the contour identity
  have hR : IntegrableOn (fun r : ℝ ↦ F (r₀ + r * 1) * 1) (Ioi 0) := by
    have hi : Integrable (fun r : ℝ ↦ f (r + η₀) * (-I)) := (hfi.comp_add_right η₀).mul_const _
    refine hi.integrableOn.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hr0 : (0 : ℝ) < r := hr
    obtain ⟨e1, e2⟩ := n62_v_gam_C5 (r₀ := r₀) (η₀ := η₀) (T := T) (s := r + η₀) (by linarith)
    have e1' : n62_v_ga a (r + η₀) = (r₀ : ℂ) + ((r + η₀ - η₀ : ℝ) : ℂ) := e1
    have e2' : n62_v_dga a (r + η₀) = 1 := e2
    simp only [hf, e1', e2']
    rw [show r + η₀ - η₀ = r by ring]
    ring_nf; rw [I_sq]; ring
  have hI : n29_FI δ x (((a : ℂ) - 1) / z9_b x) = 1 / (2 * π * z9_b x) * (-I) * ∫ s, f s := by
    rw [n62_v_contour hx0 hx4 harg hxi h5 _ hδ hδ' he0 he1 hT0.le hT1 hR]
    have : (fun s ↦ n54_s_F x (((a : ℂ) - 1) / z9_b x) (n62_v_gam r₀ η₀ T s) *
        n62_v_dgam r₀ η₀ T s) = fun s ↦ (-I) * f s := by
      funext s; simp only [hf, hF, n62_v_ga, n62_v_dga]; ring_nf; rw [I_sq]; ring
    rw [this, integral_const_mul]; ring
  set M0 := (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)
  have hM : (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
      cexp (n51_gV a w₀ / (-2 * π * I * x)) = M0 := by
    simp only [M0, A2, t, V0, neg_div]
  have e : ∀ X Y : ℂ, 1 / (2 * π * z9_b x) * (-I) * X * Y =
      (1 / (2 * π * z9_b x) * (-I)) * (X * Y) := fun X Y ↦ by ring
  rw [hI, e, hM, ← mul_sub, norm_mul, norm_mul (1 / (2 * π * z9_b x) * (-I))]
  set N := ‖1 / (2 * π * z9_b x) * (-I)‖
  have hN : 0 ≤ N := norm_nonneg _
  rw [htn] at hb
  have hK' : K * (2 * π * ‖x‖) * ‖M0‖ ≤ 2 * π * |K| * ‖x‖ * ‖M0‖ := by
    have : 0 ≤ ‖M0‖ := norm_nonneg _
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * ‖x‖) this)
      (sub_nonneg.2 (le_abs_self K))]
  calc N * ‖(∫ s, f s) - M0‖ ≤ N * (2 * π * |K| * ‖x‖ * ‖M0‖) :=
        mul_le_mul_of_nonneg_left (hb.trans hK') hN
    _ = _ := by ring

end W

/-- `0 ≤ arg x ≤ arctan u` with `0 ≤ u ≤ 1` gives `arg x ≤ π/4`, `Re x > 0` and
`Im x ≤ u·Re x`. -/
lemma n62_v_arg {x : ℂ} (hx : x ≠ 0) {u : ℝ} (hu1 : u ≤ 1) (h0 : 0 ≤ arg x)
    (h1 : arg x ≤ Real.arctan u) : arg x ≤ π / 4 ∧ 0 < x.re ∧ x.im ≤ u * x.re := by
  have hpi := Real.pi_pos
  have h4 : arg x ≤ π / 4 := by
    rw [← Real.arctan_one]; exact h1.trans (Real.arctan_mono hu1)
  have hcone := n54_s_cone hx h0 (by linarith)
  have hxr := n49_re_pos hx hcone
  refine ⟨h4, hxr, ?_⟩
  have ht : Real.tan (arg x) ≤ u := by
    rw [← Real.arctan_le_arctan_iff, Real.arctan_tan (by linarith) (by linarith)]
    exact h1
  rw [Complex.tan_arg, div_le_iff₀ hxr] at ht
  exact ht

/-- **v22 Theorem 13 (b) with `ε(a) = arctan(Vol(a)/1800)`**: for `0 < a < 1`, `W` the root of
`W² + W = e^{−2πia}` with `Im W > 0`, `w₀ = Log W`, `b = √x`, `t = −2πix`:
`|I((a−1)/b) − M(x)| ≤ C·|x|·|M(x)|` uniformly for `0 < |x| ≤ x₁`,
`0 ≤ arg x ≤ arctan(Vol(a)/1800)`, `M(x) = (1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}`. -/
theorem n62_v_thm13b_explicit {a : ℝ} {W : ℂ} {δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) (hδ : 0 < δ)
    (hδ2 : δ < π / 2 - π / 6) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x →
      arg x ≤ Real.arctan (n53_Vol a / 1800) →
      ‖n29_FI δ x ((a - 1) / z9_b x) - 1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
            Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ ≤
        C * ‖x‖ * ‖1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
            Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  have hV1 : n53_Vol a / 1800 ≤ 1 := by linarith [(n53_vc_facts ha0 ha1).V1]
  obtain ⟨C₁, x₁, hx₁, h1⟩ := n62_v_core ha0 ha1 hW hWi hδ hδ2
  obtain ⟨C₂, x₂, hx₂, h2⟩ := n51_grow_thm13 ha0 ha1 hW hWi hδ (by linarith)
  refine ⟨max C₁ C₂, min x₁ x₂, lt_min hx₁ hx₂, fun x hx0 hxx harg0 harg1 ↦ ?_⟩
  obtain ⟨h4, hxr, hτ⟩ := n62_v_arg hx0 hV1 harg0 harg1
  have hxx1 : ‖x‖ ≤ x₁ := hxx.trans (min_le_left _ _)
  have hxx2 : ‖x‖ ≤ x₂ := hxx.trans (min_le_right _ _)
  rcases (arg_nonneg_iff.1 harg0).lt_or_eq with hxi | hxi
  · refine (h1 x hx0 hxx1 hxi hτ (by linarith)).trans ?_
    rw [mul_assoc C₁, mul_assoc (max C₁ C₂)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · obtain ⟨r, rfl⟩ : ∃ r : ℝ, x = r := ⟨x.re, Complex.ext (by simp) (by simp [hxi.symm])⟩
    rw [ofReal_re] at hxr
    have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hxr.le]
    rw [hn] at hxx2 ⊢
    refine (h2 r hxr hxx2).trans ?_
    gcongr
    exact le_max_right _ _

/-- **Theorem 13 (b)** of v22: for `0 < a < 1` there is `ε(a) > 0` such that Theorem 13 (a)
holds uniformly for `0 ≤ arg x ≤ ε(a)`: with `b = √x`, `t = −2πix`, `W` the root of
`W² + W = e^{−2πia}` with `Im W > 0`, `w₀ = Log W`, `V(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)`,
`V″(w₀) = −(1 + 2W)/(1 + W)`:

  `I((a−1)/b) = (1/(2πb))·(2πt/(−V″(w₀)))^{1/2}·e^{V(w₀)/t}·(1 + O(t))`,

i.e. `|I − M(x)| ≤ C·|x|·|M(x)|` for `0 < |x| ≤ x₁`, `0 ≤ arg x ≤ ε(a)`, the root written as
`−i·(2πt/V″(w₀))^{1/2}`, principal root.

Scope: complex `x ≠ 0` with `|x| ≤ x₁`, `0 ≤ arg x ≤ ε(a)`, `I = n29_FI δ x` along `e^{−iδ}ℝ`
for any fixed `0 < δ < π/3`, `Li₂ = Li2c`, the error `O(t)` written as `C·|x|`. Beyond the text,
`ε(a) = arctan(Vol(a)/1800)` works (`n62_v_thm13b_explicit`): the tilt is `tan φ₁ = Vol(a)/(4π²)`
of v252 §4 and (L1) is v252 Theorem 280 (3) (`n53_vc_theorem280_3`) instead of the choice
`(3π²/2)·tan φ₁ < Vol/2` of v22 §3. Not formalised: the remark after (b) that the constants are
locally uniform in `a`.
[formalises: v22 Theorem 13 (b)] -/
theorem n62_v_thm13b {a : ℝ} {W : ℂ} {δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) (hδ : 0 < δ)
    (hδ2 : δ < π / 2 - π / 6) :
    ∃ ε > 0, ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x → arg x ≤ ε →
      ‖n29_FI δ x ((a - 1) / z9_b x) - 1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
            Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ ≤
        C * ‖x‖ * ‖1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
            Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ :=
  ⟨Real.arctan (n53_Vol a / 1800),
    Real.arctan_pos.2 (by have := (n53_vc_facts ha0 ha1).V0; positivity),
    n62_v_thm13b_explicit ha0 ha1 hW hWi hδ hδ2⟩

end MockTheta.N62
