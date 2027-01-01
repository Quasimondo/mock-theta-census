module

public import MockTheta.N68BGrow
public import MockTheta.N62VMain
import Mathlib.Tactic

/-!
# v248 Theorem 271 (1), growing integral `I((a−1)/b)` to all orders on the sector

Notation of v22 §3 (`N62VMain`): `0 < a < 1`, `W² + W = e^{−2πia}`, `Im W > 0`, `w₀ = Log W`,
complex `x ≠ 0`, `b = √x`, `t = −2πix`, `I(u) = n29_FI δ x u`, the tilted contour
`C′ = n62_v_ga a`, `M(x) = n68_s_M a W x` the main term of `N62.n62_v_core`.

* `n68_s_M`: the main term `(1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}`; at real `x` it is
  `N63.n63_g_Mgrow` (`n68_s_M_real`);
* `n68_s_core`: for `Im x > 0`, `arg x ≤ 60°`, `Im x ≤ (Vol(a)/1800)·Re x` and every `N ≥ 1`:
  `I((a−1)/b) = M(x)·(Σ_{k<N} c_k^{int}(W; 0)t^k + O(|x|^N))`. Proof: the contour identity,
  (L1) and the global bound of `n62_v_core`, the local data `n68_local` (`r = 0`) along `C′`
  near `w₀` (`d = −i`), and Lemma P337 (`n63_a_lemmaP337`);
* `n68_s_grow`: the same for `0 ≤ arg x ≤ arctan(Vol(a)/1800)` (real `x`: `N63.n63_g_grow`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N68

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N51
  MockTheta.N53 MockTheta.N54 MockTheta.N62 MockTheta.N63

/-- The main term `M(x) = (1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}` at complex `x`. -/
def n68_s_M (a : ℝ) (W x : ℂ) : ℂ :=
  1 / (2 * π * z9_b x) * (-I) *
    (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
    cexp (n51_gV a (Complex.log W) / (-2 * π * I * x))

lemma n68_s_M_real (a : ℝ) (W : ℂ) (x : ℝ) : n68_s_M a W x = n63_g_Mgrow a W x := rfl

set_option maxHeartbeats 4000000 in
-- the assembly of the hypotheses of Lemma P337 on the contour `C′`
/-- **Laplace's method to all orders on `C′` at complex `x`**: for `Im x > 0`,
`arg x ≤ 60°` and `Im x ≤ (Vol(a)/1800)·Re x`,
`|I((a−1)/b) − M(x)·Σ_{k<N} c_k^{int}(W; 0)t^k| ≤ C|x|^N·|M(x)|`. -/
theorem n68_s_core {a : ℝ} {W : ℂ} {δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) (hδ : 0 < δ)
    (hδ2 : δ < π / 2 - π / 6) {N : ℕ} (hN : 1 ≤ N) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 < x.im →
      x.im ≤ n53_Vol a / 1800 * x.re → arg x ≤ π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n68_s_M a W x *
          ∑ k ∈ Finset.range N, n63_g_cint N (Complex.log W) k * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n68_s_M a W x‖ := by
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
  set w₀ := Complex.log W with hw₀def
  have hw₀' : w₀ = (r₀ : ℂ) + (η₀ : ℂ) * I := by rw [hlogW, ← n53_vc_vt_w0]; rfl
  have hw₀im : w₀.im = η₀ := by rw [hw₀']; simp
  have hw₀ : |w₀.im| < π := by rw [hw₀im, abs_lt]; constructor <;> linarith
  set d : ℂ := -I with hddef
  have hd : ‖d‖ = 1 := by simp [d]
  have hd0 : d ≠ 0 := by simp [d]
  obtain ⟨ρl, hρl, CL, hCL0, x₂, hx₂, hx₂4, hAc, hBc, hTV, hTa, hloc⟩ :=
    n68_local hw₀ hN hd (0 : ℂ)
  obtain ⟨c, hc, hL1⟩ := n62_v_L1 ha0 ha1
  set ρ := min η₀ (π - η₀) / 2 with hρ
  have hρ0 : 0 < ρ := by
    have : 0 < min η₀ (π - η₀) := lt_min he0 (by linarith)
    positivity
  have hρ1 : ρ ≤ η₀ / 2 := by simp only [ρ]; linarith [min_le_left η₀ (π - η₀)]
  have hρ2 : ρ ≤ (π - η₀) / 2 := by simp only [ρ]; linarith [min_le_right η₀ (π - η₀)]
  set r' := min ρl ρ
  have hr' : 0 < r' := lt_min hρl hρ0
  have hr'l : r' ≤ ρl := min_le_left _ _
  have hr'ρ : r' ≤ ρ := min_le_right _ _
  set D := 1 + |r₀| + |T| with hD
  have hD1 : 1 ≤ D := by have := abs_nonneg r₀; have := abs_nonneg T; linarith
  set E := 2 * Real.exp (63 * π)
  have hE0 : 0 < E := by positivity
  set C := max (max CL 1) (E * D) with hCdef
  have hC1 : 1 ≤ C := le_max_of_le_left (le_max_right _ _)
  have hCL : CL ≤ C := le_max_of_le_left (le_max_left _ _)
  have hCE : E * D ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := by linarith
  set A2 : ℂ := iteratedDeriv 2 (n51_dV 0) w₀ * d ^ 2 with hA2def
  set Aj : ℕ → ℂ := fun j ↦ iteratedDeriv j (n51_dV 0) w₀ * d ^ j / (j ! : ℂ) with hAjdef
  set B : ℕ → ℕ → ℂ := fun m l ↦
    iteratedDeriv l (n68_amp 0 N m w₀) w₀ * d ^ l / (l ! : ℂ) with hBdef
  have hW0 : W ≠ 0 := n51_gW_ne hWi
  have h1W : 1 + W ≠ 0 := n51_gW_one_ne hWi
  have hA2e : -A2 = -(1 + 2 * W) / (1 + W) := by
    rw [hA2def, n63_g_dV0_d2 hw₀, hw₀def, Complex.exp_log hW0, hddef]
    field_simp
    ring_nf
    rw [I_sq]; ring
  obtain ⟨T₀, hT₀, K, hK⟩ := n63_a_lemmaP337 hN hc hr' hC0 (A := ‖A2‖ + 1) (by positivity)
  refine ⟨|K| * (2 * π) ^ N, min x₂ (T₀ / (2 * π)), lt_min hx₂ (by positivity),
    fun x hx0 hx1 hxi hτ harg1 ↦ ?_⟩
  have hxx₂ : ‖x‖ ≤ x₂ := hx1.trans (min_le_left _ _)
  have hx4 : ‖x‖ ≤ 1 / 4 := hxx₂.trans hx₂4
  have hxT : ‖x‖ ≤ T₀ / (2 * π) := hx1.trans (min_le_right _ _)
  have harg0 : 0 ≤ arg x := arg_nonneg_iff.2 hxi.le
  have harg : |arg x| ≤ π / 3 := by rw [abs_of_nonneg harg0]; exact harg1
  have hcone := n54_s_cone hx0 harg0 harg1
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx4 hcone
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
  set f : ℝ → ℂ := fun s ↦ n54_s_F x (((a : ℂ) - 1) / z9_b x) (n62_v_ga a s) *
    n62_v_dga a s * I with hf
  set V : ℝ → ℂ := fun s ↦ n51_gV a (n62_v_ga a s) with hV
  set V0 := n51_gV a w₀
  have hFc : Continuous (fun s ↦ n54_s_F x (((a : ℂ) - 1) / z9_b x) (n62_v_ga a s)) := by
    rw [continuous_iff_continuousAt]
    intro s
    have him := n62_v_gam_im_nonneg (r₀ := r₀) (T := T) he0 he1 s
    exact ((n62_g_F_diff hxr _ (by unfold n62_v_ga; linarith)).continuousAt).comp
      (n62_v_gam_cont r₀ η₀ T).continuousAt
  have hfm : AEStronglyMeasurable f :=
    ((hFc.aestronglyMeasurable).mul (n62_v_dgam_meas r₀ η₀ T).aestronglyMeasurable).mul
      aestronglyMeasurable_const
  have hnr : ∀ s : ℝ, |s| ≤ r' → n62_v_ga a s = w₀ + s * d ∧ n62_v_dga a s = -I := by
    intro s hs
    have hs1 : |s| ≤ η₀ := by linarith
    have hs2 : |s| < π - η₀ := by linarith
    obtain ⟨e1, e2⟩ := n62_v_gam_near (r₀ := r₀) (T := T) hs1 hs2
    refine ⟨?_, e2⟩
    have e1' : n62_v_ga a s = (r₀ : ℂ) + (η₀ : ℂ) * I - I * s := e1
    rw [e1', hw₀', hddef]; ring
  -- Taylor for `V`
  have hcrit : iteratedDeriv 1 (n51_dV 0) w₀ = -(-(2 * π * I * (a - 1))) := by
    rw [n63_g_dV0_d1 hw₀]
    have h0 := n51_gV1_w0 ha0 ha1 hW hWi
    simp only [n51_gV1, n51_dV1] at h0 ⊢
    push_cast at h0 ⊢
    linear_combination h0
  have hTay : ∀ s : ℝ, |s| ≤ r' → ‖V s - V0 - A2 / 2 * s ^ 2 -
      ∑ j ∈ Finset.range (2 * N - 1), Aj (j + 3) * (s : ℂ) ^ (j + 3)‖ ≤
        C * |s| ^ (2 * N + 2) := by
    intro s hs
    have e := n63_g_taylor_V hN (d := d) hcrit (V := n51_gV a) (n63_g_gV_eq a) s
    simp only [hV, (hnr s hs).1, V0, hA2def, hAjdef]
    rw [e]
    exact (hTV s (hs.trans hr'l)).trans (by gcongr)
  have hL1' : ∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|) := by
    intro s
    have := hL1 x hx0 hxi.le hτ s
    rw [← hlogW] at this
    exact this
  have hfb : ∀ s : ℝ, ‖f s‖ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖ := by
    intro s
    simp only [hf, norm_mul, Complex.norm_I, mul_one]
    have h1 := n62_v_bound ha0 ha1 hx0 hx4 harg0 harg1 hxT' s
    have h2 : ‖n62_v_dga a s‖ ≤ D := n62_v_dgam_norm r₀ η₀ T s
    have hN0 := norm_nonneg (cexp (V s / t))
    have h3 : 1 ≤ Real.exp (C * |s|) := Real.one_le_exp (by positivity)
    calc ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) (n62_v_ga a s)‖ * ‖n62_v_dga a s‖ ≤
          (E * ‖cexp (V s / t)‖) * D := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (E * D) * 1 * ‖cexp (V s / t)‖ := by ring
      _ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖ := by gcongr
  have hfl : ∀ s : ℝ, |s| ≤ r' → ‖f s - cexp (V s / t) *
      ∑ m ∈ Finset.range N, n68_amp 0 N m w₀ (w₀ + s * d) * t ^ m‖ ≤
        C * ‖t‖ ^ N * ‖cexp (V s / t)‖ := by
    intro s hs
    obtain ⟨e1, e2⟩ := hnr s hs
    have hs1 : |s| ≤ ρ := hs.trans hr'ρ
    rw [abs_le] at hs1
    have him : (w₀ + s * d).im = η₀ - s := by
      rw [hddef]; simp [hw₀im]; ring
    have hloc' := hloc x hx0 hxx₂ harg s (hs.trans hr'l)
    simp only [zero_mul, Complex.exp_zero, one_mul] at hloc'
    have hfs : f s = n54_s_F x (((a : ℂ) - 1) / z9_b x) (w₀ + s * d) := by
      simp only [hf, e1, e2]; rw [mul_assoc, neg_mul, I_mul_I, neg_neg, mul_one]
    have hVs : V s = n51_gV a (w₀ + s * d) := by simp only [hV, e1]
    rw [hfs, hVs, n62_v_F_strip_eq hxr hcx a (by rw [him]; linarith) (by rw [him]; linarith),
      ← n62_v_expV]
    have e : ∀ (Q A B S : ℂ), Q * A - Q * B * S = Q * (A - B * S) :=
      fun _ _ _ _ ↦ by ring
    rw [e, norm_mul, norm_mul (cexp _) (cexp _)]
    calc _ ≤ ‖cexp ((-((w₀ + s * d) ^ 2 / 2) - 2 * π * I * ((a : ℂ) - 1) * (w₀ + s * d)) /
          (-2 * π * I * x))‖ * (CL * ‖t‖ ^ N * ‖cexp (Li2c (-cexp (w₀ + s * d)) /
            (-2 * π * I * x))‖) := by gcongr
      _ ≤ ‖cexp ((-((w₀ + s * d) ^ 2 / 2) - 2 * π * I * ((a : ℂ) - 1) * (w₀ + s * d)) /
          (-2 * π * I * x))‖ * (C * ‖t‖ ^ N * ‖cexp (Li2c (-cexp (w₀ + s * d)) /
            (-2 * π * I * x))‖) := by gcongr
      _ = _ := by ring
  obtain ⟨hfi, hb, -, -⟩ := hK t ht htT V0 A2 Aj B (fun m s ↦ n68_amp 0 N m w₀ (w₀ + s * d))
    V f (by linarith) (fun j hj ↦ (hAc (j + 3) (by omega)).trans hCL)
    (fun m hm l hl ↦ (hBc m hm l hl).trans hCL) hfm hTay
    (fun m hm s hs ↦ (hTa m hm s (hs.trans hr'l)).trans (by gcongr))
    hL1' hfb hfl
  -- the coefficients
  have hcoef : ∀ k, lao_coeff N A2 Aj B k = n63_g_cint N w₀ k := fun k ↦ by
    rw [← n68_cint_zero]; exact n68_cint_rotate 0 N w₀ hd0 k
  simp only [hcoef] at hb
  -- the contour identity
  have hR : IntegrableOn (fun r : ℝ ↦ n54_s_F x (((a : ℂ) - 1) / z9_b x) (r₀ + r * 1) * 1)
      (Ioi 0) := by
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
      funext s; simp only [hf, n62_v_ga, n62_v_dga]; ring_nf; rw [I_sq]; ring
    rw [this, integral_const_mul]; ring
  set M0 := (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)
  have hM : n68_s_M a W x = 1 / (2 * π * z9_b x) * (-I) * M0 := by
    simp only [n68_s_M, M0, hA2e, t, V0, w₀]; ring
  rw [hI, hM]
  set S := ∑ k ∈ Finset.range N, n63_g_cint N w₀ k * t ^ k
  have e : 1 / (2 * π * z9_b x) * (-I) * (∫ s, f s) -
      1 / (2 * π * z9_b x) * (-I) * M0 * S =
      (1 / (2 * π * z9_b x) * (-I)) * ((∫ s, f s) - M0 * S) := by ring
  rw [e, norm_mul, norm_mul (1 / (2 * π * z9_b x) * (-I))]
  set Nn := ‖1 / (2 * π * z9_b x) * (-I)‖
  have hNn : 0 ≤ Nn := norm_nonneg _
  rw [htn] at hb
  have hK' : K * (2 * π * ‖x‖) ^ N * ‖M0‖ ≤ |K| * (2 * π) ^ N * ‖x‖ ^ N * ‖M0‖ := by
    rw [mul_pow]
    have : 0 ≤ (2 * π) ^ N * ‖x‖ ^ N * ‖M0‖ := by positivity
    nlinarith [le_abs_self K]
  calc Nn * ‖(∫ s, f s) - M0 * S‖
      ≤ Nn * (|K| * (2 * π) ^ N * ‖x‖ ^ N * ‖M0‖) := by
        gcongr; exact hb.trans hK'
    _ = _ := by ring

/-- **The growing integral `I((a−1)/b)` to all orders on the sector `0 ≤ arg x ≤ ε(a)`**
(v248 Theorem 271 (1), second bullet): for `0 < a < 1`, `W` the root of `W² + W = e^{−2πia}`
with `Im W > 0` and every `N ≥ 1` there are `C`, `x₁ > 0` with
`|I((a−1)/b) − M(x)·Σ_{k<N} c_k^{int}(W; 0)t^k| ≤ C·|x|^N·|M(x)|` for complex `x ≠ 0`,
`|x| ≤ x₁`, `0 ≤ arg x ≤ ε(a) = arctan(Vol(a)/1800)`, where `t = −2πix`, `b = √x`,
`M(x) = n68_s_M a W x = (1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}` and
`c_k^{int}(W; 0) = n63_g_cint N (Log W) k`.

Scope: the setting of `N62.n62_v_thm13b_explicit` (`I = n29_FI δ x` with `0 < δ < π/3`,
principal roots), the error `O(|t|^N)` written as `C·|x|^N·|M(x)|`. The sector is the explicit
`ε(a) = arctan(Vol(a)/1800)` of `n62_v_thm13b_explicit`, and the coefficients depend on `N`
only through the truncation order of the amplitude (`n63_g_cint`). Not formalised here: the
closed forms of `c_k^{int}` (part (2), `N68ERat`) and local uniformity in `a`. -/
theorem n68_s_grow {a : ℝ} {W : ℂ} {δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) (hδ : 0 < δ)
    (hδ2 : δ < π / 2 - π / 6) {N : ℕ} (hN : 1 ≤ N) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x →
      arg x ≤ Real.arctan (n53_Vol a / 1800) →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n68_s_M a W x *
          ∑ k ∈ Finset.range N, n63_g_cint N (Complex.log W) k * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n68_s_M a W x‖ := by
  have hpi := Real.pi_pos
  have hV1 : n53_Vol a / 1800 ≤ 1 := by linarith [(n53_vc_facts ha0 ha1).V1]
  obtain ⟨C₁, x₁, hx₁, h1⟩ := n68_s_core ha0 ha1 hW hWi hδ hδ2 hN
  obtain ⟨C₂, x₂, hx₂, h2⟩ := n63_g_grow ha0 ha1 hW hWi hδ (by linarith) hN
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
    rw [n68_s_M_real]
    refine (h2 r hxr hxx2).trans ?_
    gcongr
    exact le_max_right _ _

end MockTheta.N68
