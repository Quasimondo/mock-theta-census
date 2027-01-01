module

public import MockTheta.N67UL1
import Mathlib.Tactic

/-!
# v22 Theorem 13 locally uniformly in `a`, and Theorem 13 as a whole

Notation of `N62VMain`: `b = √x`, `t = −2πix`, `I(u) = n29_FI δ x u`, `W² + W = e^{−2πia}`,
`Im W > 0`, `w₀ = Log W`, `V = n51_gV a`, the tilted contour `γ = n62_v_ga a` of v22 §3, and

  `M(x) = (1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}`,  `V″(w₀) = −(1 + 2W)/(1 + W)`.

* `n67_u_core`: the proof of `N62.n62_v_core` (Laplace's method on `C′` at complex `x`) with the
  constants of (L1), Taylor and the sector as hypotheses: one `C` and one `x₁` serve for all `a`
  satisfying them (`QSeries.Analytic.laplace_method_rel` already has constants depending only on
  its parameters);
* `n67_u_unif_pos`: these hypotheses hold uniformly for `a ∈ [a₁, a₂] ⊂ (0, 1)`, with the
  explicit constants of `n67_u_dist`, `n67_u_L1`, `n67_u_near` and those of `N56.n56_u_taylor`;
* `n67_u_thm13b_unif`: **v22 Theorem 13 (b) locally uniformly in `a`**;
* `n67_u_thm13a_unif`: v22 Theorem 13 (a) locally uniformly in `a` (`N56.n56_thm13_unif`);
* `n67_u_thm13`: **v22 Theorem 13** (a), (b) and the uniformity remark together.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N67

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N51
  MockTheta.N53 MockTheta.N54 MockTheta.N56 MockTheta.N62 QSeries.Analytic

set_option maxHeartbeats 2000000 in
-- one long Laplace estimate with many local definitions (as `N62.n62_v_core`)
/-- **Laplace's method on `C′` at complex `x` with constants given by hypotheses**: the error
constant `C` and the range `|x| ≤ x₁` depend only on `c, r, C₄, Φ₃, A, ε` (`u` is the slope of
the sector `Im x ≤ u·Re x`). -/
theorem n67_u_core {c r C₄ Φ3 A u ε : ℝ} (hc : 0 < c) (hr : 0 < r) (hC₄ : 0 ≤ C₄)
    (hΦ3 : 0 ≤ Φ3) (hA : 0 < A) (hε : 0 < ε) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ (a : ℝ) (W A3 : ℂ), 0 < a → a < 1 →
      W ^ 2 + W = cexp (-(2 * π * I * a)) → 0 < W.im →
      ε ≤ min (n46_eta0 a) (π - n46_eta0 a) / 2 →
      ‖(1 + 2 * W) / (1 + W)‖ ≤ A → ‖A3‖ ≤ Φ3 → u ≤ n53_Vol a / 1800 →
      (∀ x : ℂ, x ≠ 0 → 0 ≤ x.im → x.im ≤ u * x.re → ∀ s : ℝ,
        ((n51_gV a (n62_v_ga a s) - n51_gV a (n53_w0 a)) *
          (((‖(-2 * π * I * x : ℂ)‖ : ℝ) : ℂ) / (-2 * π * I * x))).re ≤
          -(c * min (s ^ 2) |s|)) →
      (∀ s : ℝ, |s| ≤ r → ‖n51_gV a (Complex.log W - I * s) - n51_gV a (Complex.log W) -
        ((1 + 2 * W) / (1 + W)) / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4) →
      ∀ δ : ℝ, 0 < δ → δ < π / 2 - π / 6 →
      ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 < x.im → x.im ≤ u * x.re → arg x ≤ π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - 1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV a (Complex.log W) / (-2 * π * I * x))‖ ≤
        C * ‖x‖ * ‖1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV a (Complex.log W) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨Cn, hCn, hnear⟩ := n67_u_near hε
  set r' := min (min r ε) 1
  have hr' : 0 < r' := lt_min (lt_min hr hε) one_pos
  have hr'r : r' ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hr'ε : r' ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  set E := 2 * Real.exp (63 * π)
  have hE0 : 0 < E := by positivity
  set C2 := E * 3 + Cn + 2 with hC2
  have hC2p : 0 ≤ C2 := by positivity
  have hC2E : E * 3 ≤ C2 := by linarith
  have hC2n : Cn ≤ C2 := by linarith
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_method_rel hc hr' hC₄ hΦ3 hC2p hA
  refine ⟨2 * π * |K|, min (1 / 4) (T₀ / (2 * π)), lt_min (by norm_num) (by positivity),
    fun a W A3 ha0 ha1 hW hWi hεa hA2A hA3 hu hL1 hTay δ hδ hδ2 x hx0 hx1 hxi hτ harg1 ↦ ?_⟩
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
  have huT : u ≤ T := hu.trans hVT
  have hu5 : u ≤ 1 / 5 := by linarith [FA.V1]
  have hlogW := n62_v_W_eq ha0 ha1 hW hWi
  set w₀ := Complex.log W with hw₀
  have hw₀' : w₀ = (r₀ : ℂ) + (η₀ : ℂ) * I := by rw [hlogW, ← n53_vc_vt_w0]; rfl
  have hεa' : ε ≤ (π - η₀) / 2 := hεa.trans (by linarith [min_le_right η₀ (π - η₀)])
  have hr'ρ : r' ≤ min η₀ (π - η₀) / 2 := hr'ε.trans hεa
  set A2 : ℂ := (1 + 2 * W) / (1 + W)
  have hA2 : A2 ≠ 0 := by
    have h1 : 1 + 2 * W ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    exact div_ne_zero h1 (n51_gW_one_ne hWi)
  have hD3 : 1 + |r₀| + |T| ≤ 3 := by
    have : |r₀| ≤ 1 := by rw [abs_le]; constructor <;> linarith [FA.r0a, FA.r0b, FA.L1]
    rw [abs_of_pos hT0]; linarith
  have hx4 : ‖x‖ ≤ 1 / 4 := hx1.trans (min_le_left _ _)
  have hxT : ‖x‖ ≤ T₀ / (2 * π) := hx1.trans (min_le_right _ _)
  have harg0 : 0 ≤ arg x := arg_nonneg_iff.2 hxi.le
  have harg : |arg x| ≤ π / 3 := by rw [abs_of_nonneg harg0]; exact harg1
  have hcone := n54_s_cone hx0 harg0 harg1
  have hxr := n49_re_pos hx0 hcone
  have hxT' : x.im ≤ T * x.re := hτ.trans (mul_le_mul_of_nonneg_right huT hxr.le)
  have h5 : 5 * x.im ≤ x.re := by nlinarith [mul_le_mul_of_nonneg_right hu5 hxr.le]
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
    have hs' := hs.trans hr'ρ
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
    have h2 : ‖n62_v_dga a s‖ ≤ 3 := (n62_v_dgam_norm r₀ η₀ T s).trans hD3
    have hN := norm_nonneg (cexp (V s / t))
    have h3 : 1 ≤ Real.exp (C2 * |s|) := Real.one_le_exp (by positivity)
    calc ‖F (n62_v_ga a s)‖ * ‖n62_v_dga a s‖ ≤ (E * ‖cexp (V s / t)‖) * 3 :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (E * 3) * 1 * ‖cexp (V s / t)‖ := by ring
      _ ≤ C2 * Real.exp (C2 * |s|) * ‖cexp (V s / t)‖ := by gcongr
  have hfl : ∀ s : ℝ, |s| ≤ r' →
      ‖f s - cexp (V s / t)‖ ≤ C2 * ‖t‖ * ‖cexp (V s / t)‖ := fun s hs ↦ by
    obtain ⟨-, e2⟩ := hnr s hs
    have hfs : f s = F (n62_v_ga a s) := by
      simp only [hf, e2]; rw [mul_assoc, neg_mul, I_mul_I, neg_neg, mul_one]
    rw [hfs]
    refine (hnear a ha0 ha1 hεa' x hx0 hx4 hcone s (hs.trans hr'ρ)).trans ?_
    have := norm_nonneg (cexp (V s / t))
    have := norm_nonneg t
    gcongr
  obtain ⟨hfi, hb⟩ := hK t ht htT V0 A2 A3 V f hA2 hA2A hA3 hVm hfm hTay' hL1' hfb hfl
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

/-- **Laplace's method on `C′` uniformly for `a ∈ [a₁, a₂] ⊂ (0, 1)`** at `Im x > 0`: one slope
`u > 0`, one `C` and one `x₁` for all `a ∈ [a₁, a₂]`, `W = W(a)` and `0 < δ < π/3`. -/
theorem n67_u_unif_pos {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) :
    ∃ u > 0, ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a₁ a₂, ∀ δ : ℝ, 0 < δ → δ < π / 2 - π / 6 →
      ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 < x.im → x.im ≤ u * x.re → arg x ≤ π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - 1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * n46_W a) / (1 + n46_W a))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV a (Complex.log (n46_W a)) / (-2 * π * I * x))‖ ≤
        C * ‖x‖ * ‖1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * n46_W a) / (1 + n46_W a))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV a (Complex.log (n46_W a)) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm, hmK⟩ := n53_l_unif h0 h1
  obtain ⟨mV, hmV, hmVK⟩ := n67_u_vol_unif h0 h1
  have hmin : ∀ a ∈ Icc a₁ a₂, m / 2 ≤ min (arg (n46_W a)) (π - arg (n46_W a)) := by
    intro a ha
    have hWi := n46_W_im_pos (by linarith [ha.1] : 0 < a) (by linarith [ha.2])
    have := n56_u_min_arg hWi (n56_W_bounds a).2.1
    have := hmK a ha
    linarith
  set R : ℝ := m / 4 with hRdef
  have hR : 0 < R := by positivity
  have hRK : ∀ a ∈ Icc a₁ a₂, R ≤ (π - arg (n46_W a)) / 2 := by
    intro a ha
    have := hmin a ha
    have := min_le_right (arg (n46_W a)) (π - arg (n46_W a))
    simp only [R]; linarith
  obtain ⟨B, hB⟩ := n56_u_Bunif h0 h1 hRK
  set Ku : ℝ := 2 + (1 + 2 * π + 2) / (m / 2) with hKu
  have hKu2 : 2 ≤ Ku := by
    have : 0 ≤ (1 + 2 * π + 2) / (m / 2) := by positivity
    linarith
  set κ : ℝ := 1 / Ku with hκdef
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκdef, div_le_one (by linarith)]; linarith
  set c : ℝ := mV / 72 * κ ^ 2 / 2 with hcdef
  have hc0 : 0 < c := by positivity
  set u : ℝ := mV / 1800 with hudef
  have hu0 : 0 < u := by positivity
  set Φ3 : ℝ := (2 * |B| / R ^ 4 * (R / 2) ^ 4 + 2 * |B| + 10 / 2 * (R / 2) ^ 2) / (R / 2) ^ 3
  obtain ⟨C, x₁, hx₁, hcore⟩ := n67_u_core (c := c) (r := R / 2) (C₄ := 2 * |B| / R ^ 4)
    (Φ3 := Φ3) (A := 10) (u := u) (ε := m / 4) hc0 (by positivity) (by positivity)
    (by positivity) (by norm_num) (by positivity)
  refine ⟨u, hu0, C, x₁, hx₁, fun a ha δ hδ hδ2 x hx0 hxx hxi hτ harg ↦ ?_⟩
  have ha0 : 0 < a := by linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2]
  have FA := n53_vc_facts ha0 ha1
  set W := n46_W a with hWdef
  have hW : W ^ 2 + W = cexp (-(2 * π * I * a)) := by
    rw [hWdef, n46_W_eq]; congr 1; ring
  have hWi : 0 < W.im := n46_W_im_pos ha0 ha1
  obtain ⟨-, -, hA2⟩ := n56_W_bounds a
  have hmW := hmin a ha
  have hη : n46_eta0 a = arg W := rfl
  -- the sector
  have hεa : m / 4 ≤ min (n46_eta0 a) (π - n46_eta0 a) / 2 := by rw [hη]; linarith
  have hu : u ≤ n53_Vol a / 1800 := by
    simp only [u]; exact div_le_div_of_nonneg_right (hmVK a ha) (by norm_num)
  -- (L1) with the uniform constant
  have hK0 : 2 + (|n46_r0 a| + π * n53_vc_T a + 2 * π + 2) / (π - n46_eta0 a) ≤ Ku := by
    have hr0 : |n46_r0 a| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith [FA.r0a, FA.r0b, FA.L1]
    have hg : m / 2 ≤ π - n46_eta0 a := by
      rw [hη]; linarith [min_le_right (arg W) (π - arg W)]
    have hnum : |n46_r0 a| + π * n53_vc_T a + 2 * π + 2 ≤ 1 + 2 * π + 2 := by
      linarith [FA.T1]
    have := div_le_div₀ (by positivity) hnum (by positivity) hg
    simp only [Ku]; linarith
  have hdist : ∀ s : ℝ, κ * |s| ≤ ‖n62_v_ga a s - n53_w0 a‖ := by
    intro s
    refine le_trans ?_ (n67_u_dist ha0 ha1 s)
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg s)
    exact one_div_le_one_div_of_le (by
      have : 0 ≤ (|n46_r0 a| + π * n53_vc_T a + 2 * π + 2) / (π - n46_eta0 a) := by
        have := FA.e1; have := FA.T0; positivity
      linarith) hK0
  have hL1a := n67_u_L1 ha0 ha1 hκ hκ1 hdist
  have hL1 : ∀ x : ℂ, x ≠ 0 → 0 ≤ x.im → x.im ≤ u * x.re → ∀ s : ℝ,
      ((n51_gV a (n62_v_ga a s) - n51_gV a (n53_w0 a)) *
        (((‖(-2 * π * I * x : ℂ)‖ : ℝ) : ℂ) / (-2 * π * I * x))).re ≤
        -(c * min (s ^ 2) |s|) := by
    intro y hy0 hyi hyu s
    have hyr : 0 ≤ y.re := by
      by_contra hneg
      have := lt_of_not_ge hneg
      nlinarith
    have h := hL1a y hy0 hyi (hyu.trans (mul_le_mul_of_nonneg_right hu hyr)) s
    have hmm : 0 ≤ min (s ^ 2) |s| := le_min (sq_nonneg s) (abs_nonneg s)
    have hcc : c ≤ n53_Vol a / 72 * κ ^ 2 / 2 := by
      simp only [c]
      have := hmVK a ha
      gcongr
    nlinarith [mul_le_mul_of_nonneg_right hcc hmm]
  -- Taylor
  obtain ⟨A3, hA3, hTay⟩ := n56_u_taylor ha0 ha1 hW hWi hR (hRK a ha) (hB a ha)
  have hA3' : ‖A3‖ ≤ Φ3 := by
    refine hA3.trans ?_
    simp only [Φ3]
    gcongr
  exact hcore a W A3 ha0 ha1 hW hWi hεa hA2 hA3' hu hL1 hTay δ hδ hδ2 x hx0 hxx hxi hτ harg

/-- **v22 Theorem 13 (b) locally uniformly in `a`**: for `[a₁, a₂] ⊂ (0, 1)` there are one
`ε > 0`, one `C` and one `x₁ > 0` such that for all `a ∈ [a₁, a₂]`, `W` the root of
`W² + W = e^{−2πia}` with `Im W > 0`, `w₀ = Log W`, `b = √x`, `t = −2πix`:
`|I((a−1)/b) − M(x)| ≤ C·|x|·|M(x)|` for `0 < |x| ≤ x₁`, `0 ≤ arg x ≤ ε`,
`M(x) = (1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}`.

Scope: as `N62.n62_v_thm13b` (`I = n29_FI δ x`, every `0 < δ < π/3` with the same constants,
`Li₂ = Li2c`, `O(t)` as `C·|x|`), with `a` in a closed interval `[a₁, a₂] ⊂ (0, 1)` (every
compact subset of `(0, 1)` lies in one); `ε = arctan(min(u, 1))` with `u = min Vol/1800` on
`[a₁, a₂]`. Not formalised: that the constants degenerate as `a → 0` or `1`.
[formalises: v22 Theorem 13 (b, locally uniform in a)] -/
theorem n67_u_thm13b_unif {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) :
    ∃ ε > 0, ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a₁ a₂, ∀ W : ℂ,
      W ^ 2 + W = cexp (-(2 * π * I * a)) → 0 < W.im → ∀ δ : ℝ, 0 < δ → δ < π / 2 - π / 6 →
      ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x → arg x ≤ ε →
      ‖n29_FI δ x ((a - 1) / z9_b x) - 1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
            Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ ≤
        C * ‖x‖ * ‖1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
            Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨u, hu, C₁, x₁, hx₁, h1u⟩ := n67_u_unif_pos h0 h1
  obtain ⟨x₂, hx₂, C₂, h2u⟩ := n56_thm13_unif h0 h1
  refine ⟨Real.arctan (min u 1), Real.arctan_pos.2 (lt_min hu one_pos), max C₁ C₂, min x₁ x₂,
    lt_min hx₁ hx₂, fun a ha W hW hWi δ hδ hδ2 x hx0 hxx harg0 harg1 ↦ ?_⟩
  have ha0 : 0 < a := by linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2]
  obtain rfl : W = n46_W a := n46_W_unique ha0 ha1 (by rw [hW]; ring_nf) hWi
  obtain ⟨h4, hxr, hτ⟩ := n62_v_arg hx0 (min_le_right u 1) harg0 harg1
  have hτ' : x.im ≤ u * x.re := hτ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hxr.le)
  have hxx1 : ‖x‖ ≤ x₁ := hxx.trans (min_le_left _ _)
  have hxx2 : ‖x‖ ≤ x₂ := hxx.trans (min_le_right _ _)
  rcases (arg_nonneg_iff.1 harg0).lt_or_eq with hxi | hxi
  · refine (h1u a ha δ hδ hδ2 x hx0 hxx1 hxi hτ' (by linarith)).trans ?_
    rw [mul_assoc C₁, mul_assoc (max C₁ C₂)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · obtain ⟨r, rfl⟩ : ∃ r : ℝ, x = r := ⟨x.re, Complex.ext (by simp) (by simp [hxi.symm])⟩
    rw [ofReal_re] at hxr
    have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hxr.le]
    rw [hn] at hxx2 ⊢
    refine (h2u a ha δ hδ (by linarith) r hxr hxx2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hxr.le)
      (norm_nonneg _)

/-- **v22 Theorem 13 (a) locally uniformly in `a`** (`N56.n56_thm13_unif` for every root `W`):
for `[a₁, a₂] ⊂ (0, 1)` one `C` and one `x₁ > 0` serve for all `a ∈ [a₁, a₂]` and all
`0 < δ < π/2`: `|I((a−1)/b) − M(x)| ≤ C·x·|M(x)|` for real `0 < x ≤ x₁`.

Scope: as `N51.n51_grow_thm13` (real `x`, `I = n29_FI δ x`, `Li₂ = Li2c`, `O(t)` as `C·x`),
with `a` in a closed interval `[a₁, a₂] ⊂ (0, 1)`. Not formalised: that the constants
degenerate as `a → 0` or `1`.
[formalises: v22 Theorem 13 (a, locally uniform in a)] -/
theorem n67_u_thm13a_unif {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a₁ a₂, ∀ W : ℂ,
      W ^ 2 + W = cexp (-(2 * π * I * a)) → 0 < W.im → ∀ δ : ℝ, 0 < δ → δ < π / 2 →
      ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x ((a - 1) / z9_b x) - 1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
            Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ ≤
        C * x * ‖1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
            Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ := by
  obtain ⟨x₁, hx₁, K, hK⟩ := n56_thm13_unif h0 h1
  refine ⟨K, x₁, hx₁, fun a ha W hW hWi δ hδ hδ2 x hx hxx ↦ ?_⟩
  obtain rfl : W = n46_W a :=
    n46_W_unique (by linarith [ha.1]) (by linarith [ha.2]) (by rw [hW]; ring_nf) hWi
  exact hK a ha δ hδ hδ2 x hx hxx

/-- The main term of v22 Theorem 13, `M(x) = (1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}` with
`b = √x`, `t = −2πix`, `w₀ = Log W`, `V(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)`,
`V″(w₀) = −(1 + 2W)/(1 + W)`. -/
def n67_u_M (a : ℝ) (W x : ℂ) : ℂ :=
  1 / (2 * π * z9_b x) * (-I) *
    (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
    cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
      Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))

/-- **Theorem 13** of v22: with `b = √x`, `t = −2πix`, `W` the root of `W² + W = e^{−2πia}` with
`Im W > 0`, `w₀ = Log W`, `V(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)`, `V″(w₀) = −(1 + 2W)/(1 + W)`
and `M(x) = n67_u_M a W x = (1/(2πb))·(2πt/(−V″(w₀)))^{1/2}·e^{V(w₀)/t}` (the root as
`−i·(2πt/V″(w₀))^{1/2}`, principal root), `I((a−1)/b) = M(x)·(1 + O(t))`:
(a) at real `x → 0⁺`; (b) uniformly for `0 ≤ arg x ≤ ε(a)` with some `ε(a) > 0`;
and the constants (`C`, `x₁`, and `ε`) are uniform for `a` in compact subsets of `(0, 1)`.

Scope: `I = n29_FI δ x` along `e^{−iδ}ℝ` (`0 < δ < π/2` at real `x`, `0 < δ < π/3` in (b)),
`Li₂ = Li2c`, `O(t)` written as `C·|x|`, compact subsets of `(0, 1)` as closed intervals
`[a₁, a₂]`. Not formalised: the descriptive remark that the constants degenerate as `a → 0`
or `1` (where `Vol(z) → 0`).
[formalises: v22 Theorem 13] -/
theorem n67_u_thm13 :
    (∀ (a : ℝ) (W : ℂ) (δ : ℝ), 0 < a → a < 1 → W ^ 2 + W = cexp (-(2 * π * I * a)) →
      0 < W.im → 0 < δ → δ < π / 2 →
      ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
        ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a W x‖ ≤ C * x * ‖n67_u_M a W x‖) ∧
    (∀ (a : ℝ) (W : ℂ) (δ : ℝ), 0 < a → a < 1 → W ^ 2 + W = cexp (-(2 * π * I * a)) →
      0 < W.im → 0 < δ → δ < π / 2 - π / 6 →
      ∃ ε > 0, ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x → arg x ≤ ε →
        ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a W x‖ ≤ C * ‖x‖ * ‖n67_u_M a W x‖) ∧
    (∀ a₁ a₂ : ℝ, 0 < a₁ → a₂ < 1 →
      ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a₁ a₂, ∀ W : ℂ,
        W ^ 2 + W = cexp (-(2 * π * I * a)) → 0 < W.im → ∀ δ : ℝ, 0 < δ → δ < π / 2 →
        ∀ x : ℝ, 0 < x → x ≤ x₁ →
        ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a W x‖ ≤ C * x * ‖n67_u_M a W x‖) ∧
    (∀ a₁ a₂ : ℝ, 0 < a₁ → a₂ < 1 →
      ∃ ε > 0, ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a₁ a₂, ∀ W : ℂ,
        W ^ 2 + W = cexp (-(2 * π * I * a)) → 0 < W.im → ∀ δ : ℝ, 0 < δ → δ < π / 2 - π / 6 →
        ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x → arg x ≤ ε →
        ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a W x‖ ≤ C * ‖x‖ * ‖n67_u_M a W x‖) :=
  ⟨fun _ _ _ ha0 ha1 hW hWi hδ hδ2 ↦ n51_grow_thm13 ha0 ha1 hW hWi hδ hδ2,
    fun _ _ _ ha0 ha1 hW hWi hδ hδ2 ↦ n62_v_thm13b ha0 ha1 hW hWi hδ hδ2,
    fun _ _ h0 h1 ↦ n67_u_thm13a_unif h0 h1,
    fun _ _ h0 h1 ↦ n67_u_thm13b_unif h0 h1⟩

end MockTheta.N67
