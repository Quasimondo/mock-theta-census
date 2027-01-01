module

public import MockTheta.N68SGrow
public import MockTheta.N68BHalf
public import MockTheta.N62GMain
import Mathlib.Tactic

/-!
# v248 Theorem 271 (1) at `a = ½`, growing integrals to all orders on the sector `≤ 11°`

Notation of v19 §5 (`N62GMain`): `a = ½`, `W₀ = e^{2πi/3}`, `w₀ = Log W₀ = 2πi/3`, complex
`x ≠ 0`, `b = √x`, `t = −2πix`, `I(u) = n29_FI δ x u`, the contour `Γ = n62_g_gam`.

* `n68_s_F_shift`: the integrand of `I((a + κx)/b)` is `e^{κw}` times that of `I(a/b)`;
* `n68_s_hcore`: for `0 ≤ κ ≤ 1`, `Im x > 0`, `5·Im x ≤ Re x`, `arg x ≤ 60°` and `N ≥ 1`:
  `I((−½ + κx)/b) = e^{κw₀}·M(x)·(Σ_{k<N} c_k^{int}(W₀; κ)t^k + O(|x|^N))`,
  `M = n68_s_M (1/2) W₀`; proof as `N62.n62_g_core` with the local data `n68_local` (`r = κ`)
  and Lemma P337 (`n63_a_lemmaP337`) applied to `e^{−κw₀}` times the integrand;
* `n68_s_Mh`: the main term of `N62.n62_g_thm6`, equal to `n68_s_M (1/2) W₀` (`n68_s_Mh_eq`);
* `n68_s_half`: `I(−1/(2b))` with `c_k^{int}(W₀; 0)` and `I(b − 1/(2b))` with
  `e^{2πi/3}·c_k^{int}(W₀; 1)`, for `0 ≤ arg x ≤ 11°` (real `x`: `N63.n63_g_grow`,
  `n68_b_half`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N68

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N49 MockTheta.N51 MockTheta.N54
  MockTheta.N62 MockTheta.N63

/-- The factor `e^{κw}`: `F_{(a + κx)/b}(w) = e^{κw}·F_{a/b}(w)`. -/
lemma n68_s_F_shift {x : ℂ} (hx : 0 < x.re) (a w : ℂ) (κ : ℝ) :
    n54_s_F x ((a + κ * x) / z9_b x) w = cexp (κ * w) * n54_s_F x (a / z9_b x) w := by
  have hb := n29_b_ne hx
  have hb2 := n29_b_sq hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  unfold n54_s_F
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  generalize z9_b x = b at hb hb2 ⊢
  rw [← hb2]
  field_simp
  ring

set_option maxHeartbeats 4000000 in
-- the assembly of the hypotheses of Lemma P337 on the contour `Γ`
/-- **Laplace's method to all orders on `Γ` at complex `x`** (`a = ½`, factor `e^{κw}`): for
`0 ≤ κ ≤ 1`, `Im x > 0`, `5·Im x ≤ Re x`, `arg x ≤ 60°`,
`|I((−½ + κx)/b) − e^{κw₀}·M(x)·Σ_{k<N} c_k^{int}(W₀; κ)t^k| ≤ C|x|^N·|M(x)|`. -/
theorem n68_s_hcore {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2 - π / 6) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ1 : κ ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 < x.im → 5 * x.im ≤ x.re →
      arg x ≤ π / 3 →
      ‖n29_FI δ x ((-1 / 2 + κ * x) / z9_b x) -
          cexp (κ * Complex.log (cexp (2 * π * I / 3))) *
          n68_s_M (1 / 2) (cexp (2 * π * I / 3)) x * ∑ k ∈ Finset.range N,
            n68_cint κ N (Complex.log (cexp (2 * π * I / 3))) k * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n68_s_M (1 / 2) (cexp (2 * π * I / 3)) x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hW, hWi⟩ := n51_gm_half_W
  set W := cexp (2 * π * I / 3) with hWdef
  set w₀ := Complex.log W with hw₀def
  have hw₀e : w₀ = 2 * π * I / 3 := n51_gm_half_log
  have hw₀im : w₀.im = 2 * π / 3 := by rw [hw₀e]; simp
  have hw₀re : w₀.re = 0 := by rw [hw₀e]; simp
  have hw₀ : |w₀.im| < π := by rw [hw₀im, abs_lt]; constructor <;> linarith
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  set d : ℂ := -I with hddef
  have hd : ‖d‖ = 1 := by simp [d]
  have hd0 : d ≠ 0 := by simp [d]
  obtain ⟨ρl, hρl, CL, hCL0, x₂, hx₂, hx₂4, hAc, hBc, hTV, hTa, hloc⟩ :=
    n68_local hw₀ hN hd (κ : ℂ)
  obtain ⟨c, hc, hL1⟩ := n62_g_L1
  set r' := min ρl (π / 6)
  have hr' : 0 < r' := lt_min hρl (by positivity)
  have hr'l : r' ≤ ρl := min_le_left _ _
  have hr'6 : r' ≤ π / 6 := min_le_right _ _
  set g0 : ℂ := cexp (κ * w₀) with hg0
  set CG := Real.exp (63 * π + 1)
  set C := max (max CL 2) CG with hCdef
  have hC2 : 2 ≤ C := le_max_of_le_left (le_max_right _ _)
  have hCL : CL ≤ C := le_max_of_le_left (le_max_left _ _)
  have hCG : CG ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := by linarith
  set A2 : ℂ := iteratedDeriv 2 (n51_dV 0) w₀ * d ^ 2 with hA2def
  set Aj : ℕ → ℂ := fun j ↦ iteratedDeriv j (n51_dV 0) w₀ * d ^ j / (j ! : ℂ) with hAjdef
  set B : ℕ → ℕ → ℂ := fun m l ↦
    iteratedDeriv l (n68_amp κ N m w₀) w₀ * d ^ l / (l ! : ℂ) with hBdef
  have hW0 : W ≠ 0 := n51_gW_ne hWi
  have h1W : 1 + W ≠ 0 := n51_gW_one_ne hWi
  have hA2e : -A2 = -(1 + 2 * W) / (1 + W) := by
    rw [hA2def, n63_g_dV0_d2 hw₀, hw₀def, Complex.exp_log hW0, hddef]
    field_simp
    ring_nf
    rw [I_sq]; ring
  obtain ⟨T₀, hT₀, K, hK⟩ := n63_a_lemmaP337 hN hc hr' hC0 (A := ‖A2‖ + 1) (by positivity)
  refine ⟨‖g0‖ * |K| * (2 * π) ^ N, min x₂ (T₀ / (2 * π)), lt_min hx₂ (by positivity),
    fun x hx0 hx1 hxi h5 harg1 ↦ ?_⟩
  have hxx₂ : ‖x‖ ≤ x₂ := hx1.trans (min_le_left _ _)
  have hx4 : ‖x‖ ≤ 1 / 4 := hxx₂.trans hx₂4
  have hxT : ‖x‖ ≤ T₀ / (2 * π) := hx1.trans (min_le_right _ _)
  have harg0 : 0 ≤ arg x := arg_nonneg_iff.2 hxi.le
  have harg : |arg x| ≤ π / 3 := by rw [abs_of_nonneg harg0]; exact harg1
  have hcone := n54_s_cone hx0 harg0 harg1
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx4 hcone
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
  set f : ℝ → ℂ := fun s ↦ n54_s_F x ((-1 / 2 : ℂ) / z9_b x) (n62_g_gam s) *
    n62_g_dgam s * I with hf
  set E : ℝ → ℂ := fun s ↦ cexp (κ * (n62_g_gam s - w₀)) * f s with hE
  set V : ℝ → ℂ := fun s ↦ n51_gV (1 / 2) (n62_g_gam s) with hV
  set V0 := n51_gV (1 / 2) w₀
  have hFc : Continuous (fun s ↦ n54_s_F x ((-1 / 2 : ℂ) / z9_b x) (n62_g_gam s)) := by
    rw [continuous_iff_continuousAt]
    intro s
    exact ((n62_g_F_diff hxr _ (by linarith [n62_g_gam_im s])).continuousAt).comp
      n62_g_gam_cont.continuousAt
  have hfm : AEStronglyMeasurable f :=
    ((hFc.aestronglyMeasurable).mul n62_g_dgam_meas.aestronglyMeasurable).mul
      aestronglyMeasurable_const
  have hEm : AEStronglyMeasurable E :=
    (((measurable_const.mul (n62_g_gam_cont.measurable.sub measurable_const)).cexp
      ).aestronglyMeasurable).mul hfm
  have hnr : ∀ s : ℝ, |s| ≤ r' → n62_g_gam s = w₀ + s * d ∧ n62_g_dgam s = -I := by
    intro s hs
    obtain ⟨e1, e2⟩ := n62_g_gam_near (hs.trans hr'6)
    refine ⟨?_, e2⟩
    rw [e1, hddef]; ring
  -- Taylor for `V`
  have hcrit : iteratedDeriv 1 (n51_dV 0) w₀ =
      -(-(2 * π * I * (((1 / 2 : ℝ) : ℂ) - 1))) := by
    rw [n63_g_dV0_d1 hw₀]
    have h0 := n51_gV1_w0 ha0 ha1 hW hWi
    simp only [n51_gV1, n51_dV1] at h0 ⊢
    push_cast at h0 ⊢
    linear_combination h0
  have hTay : ∀ s : ℝ, |s| ≤ r' → ‖V s - V0 - A2 / 2 * s ^ 2 -
      ∑ j ∈ Finset.range (2 * N - 1), Aj (j + 3) * (s : ℂ) ^ (j + 3)‖ ≤
        C * |s| ^ (2 * N + 2) := by
    intro s hs
    have e := n63_g_taylor_V hN (d := d) hcrit (V := n51_gV (1 / 2)) (n63_g_gV_eq (1 / 2)) s
    simp only [hV, (hnr s hs).1, V0, hA2def, hAjdef]
    rw [e]
    exact (hTV s (hs.trans hr'l)).trans (by gcongr)
  have hL1' : ∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|) :=
    fun s ↦ hL1 x hx0 hxi.le h5 s
  have hfb : ∀ s : ℝ, ‖E s‖ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖ := by
    intro s
    have hk : ‖cexp (κ * (n62_g_gam s - w₀))‖ ≤ Real.exp |s| := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      have e : ((κ : ℂ) * (n62_g_gam s - w₀)).re = κ * (n62_g_gam s).re := by
        simp [hw₀re]
      rw [e]
      have hre := n62_g_gam_re s
      rcases le_total 0 (n62_g_gam s).re with h | h
      · calc κ * (n62_g_gam s).re ≤ 1 * (n62_g_gam s).re := by gcongr
          _ ≤ _ := by linarith
      · have : κ * (n62_g_gam s).re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ0 h
        linarith [abs_nonneg s]
    have hF := n62_g_bound hx0 hx4 harg0 harg1 s
    have hN0 := norm_nonneg (cexp (V s / t))
    simp only [hE, hf, norm_mul, Complex.norm_I, mul_one, n62_g_dgam_norm]
    calc ‖cexp (κ * (n62_g_gam s - w₀))‖ * ‖n54_s_F x ((-1 / 2 : ℂ) / z9_b x) (n62_g_gam s)‖
        ≤ Real.exp |s| * (CG * Real.exp |s| * ‖cexp (V s / t)‖) := by gcongr
      _ = CG * Real.exp (2 * |s|) * ‖cexp (V s / t)‖ := by
          rw [two_mul, Real.exp_add]; ring
      _ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖ := by
          have h2 : Real.exp (2 * |s|) ≤ Real.exp (C * |s|) :=
            Real.exp_le_exp.2 (by nlinarith [abs_nonneg s])
          gcongr
  have hfl : ∀ s : ℝ, |s| ≤ r' → ‖E s - cexp (V s / t) *
      ∑ m ∈ Finset.range N, n68_amp κ N m w₀ (w₀ + s * d) * t ^ m‖ ≤
        C * ‖t‖ ^ N * ‖cexp (V s / t)‖ := by
    intro s hs
    obtain ⟨e1, e2⟩ := hnr s hs
    have hs6 := hs.trans hr'6
    rw [abs_le] at hs6
    have him : |(w₀ + s * d).im| < π := by
      have : (w₀ + s * d).im = 2 * π / 3 - s := by rw [hddef]; simp [hw₀im]; ring
      rw [this, abs_lt]; constructor <;> linarith
    have hloc' := hloc x hx0 hxx₂ harg s (hs.trans hr'l)
    have hEs : E s = cexp (κ * (s * d)) * n54_s_F x ((-1 / 2 : ℂ) / z9_b x) (w₀ + s * d) := by
      simp only [hE, hf, e1, e2, add_sub_cancel_left]
      rw [mul_assoc (n54_s_F _ _ _), neg_mul, I_mul_I, neg_neg, mul_one]
    have hVs : V s = n51_gV (1 / 2) (w₀ + s * d) := by simp only [hV, e1]
    rw [hEs, hVs, n54_s_F_strip hxr hcx _ him, ← n62_g_expV]
    have e : ∀ (G Q A B S : ℂ), G * (Q * A) - Q * B * S = Q * (G * A - B * S) :=
      fun _ _ _ _ _ ↦ by ring
    rw [e, norm_mul, norm_mul (cexp _) (cexp _)]
    calc _ ≤ ‖cexp ((-((w₀ + s * d) ^ 2 / 2) - 2 * π * I * (-1 / 2 : ℂ) * (w₀ + s * d)) /
          (-2 * π * I * x))‖ * (CL * ‖t‖ ^ N * ‖cexp (Li2c (-cexp (w₀ + s * d)) /
            (-2 * π * I * x))‖) := by gcongr
      _ ≤ ‖cexp ((-((w₀ + s * d) ^ 2 / 2) - 2 * π * I * (-1 / 2 : ℂ) * (w₀ + s * d)) /
          (-2 * π * I * x))‖ * (C * ‖t‖ ^ N * ‖cexp (Li2c (-cexp (w₀ + s * d)) /
            (-2 * π * I * x))‖) := by gcongr
      _ = _ := by ring
  obtain ⟨hEi, hb, -, -⟩ := hK t ht htT V0 A2 Aj B
    (fun m s ↦ n68_amp κ N m w₀ (w₀ + s * d)) V E
    (by linarith) (fun j hj ↦ (hAc (j + 3) (by omega)).trans hCL)
    (fun m hm l hl ↦ (hBc m hm l hl).trans hCL) hEm hTay
    (fun m hm s hs ↦ (hTa m hm s (hs.trans hr'l)).trans (by gcongr))
    hL1' hfb hfl
  -- the coefficients
  have hcoef : ∀ k, lao_coeff N A2 Aj B k = n68_cint κ N w₀ k := fun k ↦
    n68_cint_rotate κ N w₀ hd0 k
  simp only [hcoef] at hb
  -- the contour identity
  have hshift : ∀ w : ℂ, n54_s_F x ((-1 / 2 + κ * x) / z9_b x) w =
      g0 * (cexp (κ * (w - w₀)) * n54_s_F x ((-1 / 2 : ℂ) / z9_b x) w) := by
    intro w
    rw [n68_s_F_shift hxr, hg0, ← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have h3 : IntegrableOn (fun r : ℝ ↦ n54_s_F x ((-1 / 2 + κ * x) / z9_b x) (0 + r * 1) * 1)
      (Ioi 0) := by
    have hi : Integrable (fun r : ℝ ↦ (g0 * (-I)) * E (r + 2 * π / 3)) :=
      (hEi.comp_add_right (2 * π / 3)).const_mul _
    refine hi.integrableOn.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hr0 : (0 : ℝ) < r := hr
    obtain ⟨e1, e2⟩ := n62_g_gam_G3 (s := r + 2 * π / 3) (by linarith)
    rw [show r + 2 * π / 3 - 2 * π / 3 = r by ring] at e1
    simp only [hE, hf, e1, e2]
    rw [hshift, zero_add, mul_one, mul_one, mul_one]
    ring_nf; rw [I_sq]; ring
  have hI : n29_FI δ x ((-1 / 2 + κ * x) / z9_b x) =
      1 / (2 * π * z9_b x) * (-I) * (g0 * ∫ s, E s) := by
    rw [n62_g_contour hx0 hx4 harg hxi h5 _ hδ hδ' h3]
    have : (fun s ↦ n54_s_F x ((-1 / 2 + κ * x) / z9_b x) (n62_g_gam s) * n62_g_dgam s) =
        fun s ↦ (-I) * (g0 * E s) := by
      funext s
      simp only [hE, hf]
      rw [hshift]
      ring_nf; rw [I_sq]; ring
    rw [this, integral_const_mul, integral_const_mul]; ring
  set M0 := (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)
  have hM : n68_s_M (1 / 2) W x = 1 / (2 * π * z9_b x) * (-I) * M0 := by
    simp only [n68_s_M, M0, hA2e, t, V0, w₀]; ring
  rw [hI, hM]
  set S := ∑ k ∈ Finset.range N, n68_cint κ N w₀ k * t ^ k
  have e : 1 / (2 * π * z9_b x) * (-I) * (g0 * ∫ s, E s) -
      g0 * (1 / (2 * π * z9_b x) * (-I) * M0) * S =
      g0 * ((1 / (2 * π * z9_b x) * (-I)) * ((∫ s, E s) - M0 * S)) := by ring
  rw [e, norm_mul, norm_mul, norm_mul (1 / (2 * π * z9_b x) * (-I))]
  set Nn := ‖1 / (2 * π * z9_b x) * (-I)‖
  have hNn : 0 ≤ Nn := norm_nonneg _
  rw [htn] at hb
  have hK' : K * (2 * π * ‖x‖) ^ N * ‖M0‖ ≤ |K| * (2 * π) ^ N * ‖x‖ ^ N * ‖M0‖ := by
    rw [mul_pow]
    have : 0 ≤ (2 * π) ^ N * ‖x‖ ^ N * ‖M0‖ := by positivity
    nlinarith [le_abs_self K]
  calc ‖g0‖ * (Nn * ‖(∫ s, E s) - M0 * S‖)
      ≤ ‖g0‖ * (Nn * (|K| * (2 * π) ^ N * ‖x‖ ^ N * ‖M0‖)) := by
        gcongr; exact hb.trans hK'
    _ = _ := by ring

/-- The main term of v19 Theorem 6 (growing half) at complex `x`:
`(t/2π)^{1/2}·3^{−1/4}·e^{−iπ/12}·b^{−1}·exp((−5π²/12 − i·Cl₂(π/3))/t)`. -/
def n68_s_Mh (x : ℂ) : ℂ :=
  (-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
    cexp (-(π * I / 12)) * (1 / z9_b x) *
    cexp ((-(5 * (π : ℂ) ^ 2 / 12) - I * (Cl2 (π / 3) : ℂ)) / (-2 * π * I * x))

/-- `n68_s_M (1/2) W₀ x = n68_s_Mh x` for `x ≠ 0`, `|arg x| < π/2` (`N62.n62_g_half_M`). -/
lemma n68_s_Mh_eq {x : ℂ} (hx : x ≠ 0) (h1 : -(π / 2) < arg x) (h2 : arg x < π / 2) :
    n68_s_M (1 / 2) (cexp (2 * π * I / 3)) x = n68_s_Mh x := by
  unfold n68_s_M n68_s_Mh
  rw [n62_g_half_M hx h1 h2, n51_gm_half_V]

/-- **The growing integrals at `a = ½` to all orders on the sector `0 ≤ arg x ≤ 11°`**
(v248 Theorem 271 (1), third bullet, growing half): with `W₀ = e^{2πi/3}`, `b = √x`,
`t = −2πix`, `M(x) = n68_s_Mh x = (t/2π)^{1/2}·3^{−1/4}·e^{−iπ/12}·b^{−1}·
exp((−5π²/12 − i·Cl₂(π/3))/t)` (the main term of v19 Theorem 6) and every `N ≥ 1`:
`|I(−1/(2b)) − M(x)·Σ_{k<N} c_k^{int}(W₀; 0)t^k| ≤ C|x|^N·|M(x)|` and
`|I(b − 1/(2b)) − e^{2πi/3}·M(x)·Σ_{k<N} c_k^{int}(W₀; 1)t^k| ≤ C|x|^N·|M(x)|`
for complex `x ≠ 0`, `|x| ≤ x₁`, `0 ≤ arg x ≤ 11π/180`, where
`c_k^{int}(W₀; r) = n63_g_cint N (Log W₀) k` (`r = 0`), `n63_g_cint1 N (Log W₀) k` (`r = 1`).

Scope: the setting of `N62.n62_g_thm6` (`I = n29_FI δ x` with `0 < δ < π/3`, principal roots;
`arg x ≤ 11°` is used only through `5·Im x ≤ Re x`), the errors `O(|t|^N)` written as
`C·|x|^N·|M(x)|`. The first estimate is the `a = ½` case of the second bullet (on this larger
sector), the second is the text's `I(b − 1/(2b))`, its prefactor
`(e^{2πi/3}/(2πb))·(2πt(1 + W₀)/(1 + 2W₀))^{1/2}·e^{V(w₀)/t}` written as `e^{2πi/3}·M(x)`
(`n68_s_Mh_eq`, `N62.n62_g_half_M`). Not formalised
here: the decaying `e^w`-integral `I(b + 1/(2b))` on its sector `0 ≤ arg x ≤ 60°`. -/
theorem n68_s_half {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2 - π / 6) {N : ℕ} (hN : 1 ≤ N) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x → arg x ≤ 11 * π / 180 →
      ‖n29_FI δ x (-1 / (2 * z9_b x)) - n68_s_Mh x * ∑ k ∈ Finset.range N,
          n63_g_cint N (Complex.log (cexp (2 * π * I / 3))) k * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n68_s_Mh x‖ ∧
      ‖n29_FI δ x (z9_b x - 1 / (2 * z9_b x)) - cexp (2 * π * I / 3) * n68_s_Mh x *
          ∑ k ∈ Finset.range N,
            n63_g_cint1 N (Complex.log (cexp (2 * π * I / 3))) k * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n68_s_Mh x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hW, hWi⟩ := n51_gm_half_W
  have hW0 : cexp (2 * π * I / 3) ≠ 0 := Complex.exp_ne_zero _
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨C₁, x₁, hx₁, h1⟩ := n68_s_hcore hδ hδ2 le_rfl zero_le_one hN
  obtain ⟨C₂, x₂, hx₂, h2⟩ := n68_s_hcore hδ hδ2 zero_le_one le_rfl hN
  obtain ⟨C₃, x₃, hx₃, h3⟩ := n63_g_grow ha0 ha1 hW hWi hδ (by linarith) hN
  obtain ⟨-, C₄, x₄, hx₄, h4⟩ := n68_b_half hδ (by linarith) hN
  set Cm := max (max C₁ C₂) (max C₃ C₄) with hCm
  refine ⟨Cm, min (min x₁ x₂) (min x₃ x₄), lt_min (lt_min hx₁ hx₂) (lt_min hx₃ hx₄),
    fun x hx0 hxx harg0 harg1 ↦ ?_⟩
  have hxx1 : ‖x‖ ≤ x₁ := hxx.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxx2 : ‖x‖ ≤ x₂ := hxx.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hxx3 : ‖x‖ ≤ x₃ := hxx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxx4 : ‖x‖ ≤ x₄ := hxx.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hC1 : C₁ ≤ Cm := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : C₂ ≤ Cm := (le_max_right _ _).trans (le_max_left _ _)
  have hC3 : C₃ ≤ Cm := (le_max_left _ _).trans (le_max_right _ _)
  have hC4 : C₄ ≤ Cm := (le_max_right _ _).trans (le_max_right _ _)
  have h5 := n62_g_arg hx0 harg0 harg1
  have harg3 : arg x ≤ π / 3 := by linarith
  have hcone := n54_s_cone hx0 harg0 harg3
  have hxr := n49_re_pos hx0 hcone
  have hb := n29_b_ne hxr
  have hb2 := n29_b_sq hxr
  have hM := n68_s_Mh_eq hx0 (by linarith) (by linarith)
  have hxM : 0 ≤ ‖x‖ ^ N * ‖n68_s_Mh x‖ := by positivity
  have e0 : (-1 / 2 + ((0 : ℝ) : ℂ) * x) / z9_b x = -1 / (2 * z9_b x) := by
    rw [ofReal_zero, zero_mul, add_zero, div_div]
  have e1 : (-1 / 2 + ((1 : ℝ) : ℂ) * x) / z9_b x = z9_b x - 1 / (2 * z9_b x) := by
    generalize z9_b x = b at hb hb2 ⊢
    rw [← hb2]; push_cast; field_simp; ring
  rcases (arg_nonneg_iff.1 harg0).lt_or_eq with hxi | hxi
  · constructor
    · have h := h1 x hx0 hxx1 hxi h5 harg3
      rw [e0] at h
      simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul, n68_cint_zero, hM] at h
      refine h.trans ?_
      rw [mul_assoc C₁, mul_assoc Cm]
      exact mul_le_mul_of_nonneg_right hC1 hxM
    · have h := h2 x hx0 hxx2 hxi h5 harg3
      rw [e1] at h
      simp only [ofReal_one, one_mul, Complex.exp_log hW0, n68_cint_one, hM] at h
      refine h.trans ?_
      rw [mul_assoc C₂, mul_assoc Cm]
      exact mul_le_mul_of_nonneg_right hC2 hxM
  · obtain ⟨r, rfl⟩ : ∃ r : ℝ, x = r := ⟨x.re, Complex.ext (by simp) (by simp [hxi.symm])⟩
    rw [ofReal_re] at hxr
    have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hxr.le]
    rw [hn] at hxx3 hxx4 ⊢
    rw [← hM, n68_s_M_real]
    constructor
    · have h := h3 r hxr hxx3
      have e : (((1 / 2 : ℝ) : ℂ) - 1) / z9_b r = -1 / (2 * z9_b r) := by
        push_cast; field_simp; ring
      rw [e] at h
      refine h.trans ?_
      gcongr
    · refine (h4 r hxr hxx4).trans ?_
      gcongr

end MockTheta.N68
