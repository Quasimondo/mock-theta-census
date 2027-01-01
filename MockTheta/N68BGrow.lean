module

public import MockTheta.N68ALocal
public import MockTheta.N63GGrow
public import MockTheta.N51GrowExp
import Mathlib.Tactic

/-!
# v248 Theorem 271 (1), growing integrals with the factor `e^{κw}`, at real `x`: all orders

Notation of v22 §1–§2 (`N51GrowDefs`): `0 < a < 1`, `W² + W = e^{−2πia}`, `Im W > 0`,
`w₀ = Log W = r₀ + iη₀`, `V = n51_gV a`, real `x > 0`, `b = √x`, `t = −2πix`,
`I(u) = n29_FI δ x u`, the contour `C = n51_gGam r₀ η₀`, `M(x) = n63_g_Mgrow a W x`.

* `n68_b_E_shift`: the integrand of `I((a − 1 + κx)/b) = I(κb + (a − 1)/b)` is `e^{κw}` times
  that of `I((a − 1)/b)`;
* `n68_b_grow`: for `0 ≤ κ ≤ 1` and every `N ≥ 1`,
  `I(κb + (a−1)/b) = e^{κw₀}·M(x)·(Σ_{k<N} c_k^{int}(W; κ)t^k + O(x^N))`,
  `c_k^{int}(W; κ) = n68_cint κ N (Log W) k`. Proof as in `N63.n63_g_grow`: the contour identity
  `N51.n51_grow_contour` (at `c = a − 1 + κx ∈ (−1, 0)`), (L1) `N51.n51_grow_L1`, the global
  bound `N51.n51_g_E_bound` with `|e^{κw}| ≤ e^{|r₀| + |s|}` on `C`, the local data `n68_local`
  along `C₄` (`d = −i`), and Lemma P337 applied to `e^{−κw₀}` times the integrand.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N68

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N49 MockTheta.N51 MockTheta.N63

/-- The factor `e^{κw}`: `n51_gE x ((a − 1 + κx)/b) w = e^{κw}·n51_gE x ((a − 1)/b) w`. -/
lemma n68_b_E_shift {x : ℝ} (hx : 0 < x) (a κ : ℝ) (w : ℂ) :
    n51_gE x ((a - 1 + κ * x) / z9_b x) w = cexp (κ * w) * n51_gE x ((a - 1) / z9_b x) w := by
  have hxr : 0 < (x : ℂ).re := by simpa using hx
  have hb := n29_b_ne hxr
  have hb2 := n29_b_sq hxr
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  unfold n51_gE
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  generalize z9_b x = b at hb hb2 ⊢
  rw [← hb2]
  field_simp
  ring

set_option maxHeartbeats 4000000 in
-- the assembly of the hypotheses of Lemma P337 on the contour `C`
/-- **The growing integrals with the factor `e^{κw}` to all orders, at real `x`.** For
`0 < a < 1`, `W` the root of `W² + W = e^{−2πia}` with `Im W > 0`, `0 ≤ κ ≤ 1` and `N ≥ 1` there
are `C`, `x₁ > 0` with `|I((a − 1 + κx)/b) − e^{κ Log W}·M(x)·Σ_{k<N} c_k^{int}(W; κ)t^k| ≤
C·x^N·|M(x)|` for `0 < x ≤ x₁`, `M = n63_g_Mgrow a W x`, `t = −2πix`. -/
theorem n68_b_grow {a κ : ℝ} {W : ℂ} {δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hδ : 0 < δ) (hδ2 : δ < π / 2) {N : ℕ} (hN : 1 ≤ N) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x ((a - 1 + κ * x) / z9_b x) - cexp (κ * Complex.log W) * n63_g_Mgrow a W x *
          ∑ k ∈ Finset.range N, n68_cint κ N (Complex.log W) k * (-2 * π * I * x) ^ k‖ ≤
        C * x ^ N * ‖n63_g_Mgrow a W x‖ := by
  have hpi := Real.pi_pos
  set r₀ := Real.log ‖W‖
  set η₀ := arg W
  obtain ⟨hη0, hη1⟩ := n51_gW_arg hWi
  obtain ⟨c, hc, hL1⟩ := n51_grow_L1 ha0 ha1 hW hWi
  set w₀ := Complex.log W with hw₀def
  have hw₀ : |w₀.im| < π := by
    rw [hw₀def, Complex.log_im, abs_lt]; constructor <;> linarith
  set d : ℂ := -I with hddef
  have hd : ‖d‖ = 1 := by simp [d]
  have hd0 : d ≠ 0 := by simp [d]
  obtain ⟨r, hr, CL, hCL0, x₂, hx₂, hx₂4, hAc, hBc, hTV, hTa, hloc⟩ :=
    n68_local hw₀ hN hd (κ : ℂ)
  set ε := min η₀ (π - η₀) / 2 with hε
  have hεp : 0 < ε := by simp only [ε]; exact div_pos (lt_min hη0 (by linarith)) two_pos
  have hε1 : ε ≤ η₀ / 2 := by simp only [ε]; linarith [min_le_left η₀ (π - η₀)]
  have hε2 : ε ≤ (π - η₀) / 2 := by simp only [ε]; linarith [min_le_right η₀ (π - η₀)]
  set r' := min r ε
  have hr' : 0 < r' := lt_min hr hεp
  set g0 : ℂ := cexp (κ * w₀) with hg0
  have hg0ne : g0 ≠ 0 := Complex.exp_ne_zero _
  set CG := 2 * Real.exp (63 * π) * max 1 |r₀| * (‖g0⁻¹‖ * Real.exp |r₀|)
  set C := max (max CL 1) CG with hCdef
  have hC1 : 1 ≤ C := le_max_of_le_left (le_max_right _ _)
  have hCL : CL ≤ C := le_max_of_le_left (le_max_left _ _)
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
  refine ⟨‖g0‖ * |K| * (2 * π) ^ N, min (min x₂ ((1 - a) / 2)) (T₀ / (2 * π)),
    lt_min (lt_min hx₂ (by linarith)) (by positivity), fun x hx hx1 ↦ ?_⟩
  have hxx₂ : x ≤ x₂ := hx1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxa : x ≤ (1 - a) / 2 := hx1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx4 : x ≤ 1 / 4 := hxx₂.trans hx₂4
  have hxT : x ≤ T₀ / (2 * π) := hx1.trans (min_le_right _ _)
  set t : ℂ := -2 * π * I * x with ht_def
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have ht : t ≠ 0 := by
    simp only [t]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hpi.ne'))
      I_ne_zero) hxc
  have htn : ‖t‖ = 2 * π * x := n51_gm_t_norm hx
  have htT : ‖t‖ ≤ T₀ := by
    rw [htn]; rw [le_div_iff₀ (by positivity)] at hxT; linarith
  set u : ℂ := (a - 1) / z9_b x
  set f : ℝ → ℂ := fun s ↦ n51_gE x u (n51_gGam r₀ η₀ s) * n51_gDGam r₀ η₀ s * I with hf
  set E : ℝ → ℂ := fun s ↦ cexp (κ * (n51_gGam r₀ η₀ s - w₀)) * f s with hE
  set V : ℝ → ℂ := fun s ↦ n51_gV a (n51_gGam r₀ η₀ s) with hV
  set V0 := n51_gV a w₀
  have hlogW : w₀ = (r₀ : ℂ) + (η₀ : ℂ) * I := n51_gm_log_W
  -- the near-saddle piece `C₄`
  have hC4 : ∀ s : ℝ, |s| ≤ r' → n51_gGam r₀ η₀ s = w₀ + s * d ∧ n51_gDGam r₀ η₀ s = -I := by
    intro s hs
    have hs1 : |s| ≤ ε := hs.trans (min_le_right _ _)
    rw [abs_le] at hs1
    obtain ⟨e1, e2⟩ := n51_gm_gam_C4 (r₀ := r₀) (by linarith : η₀ - π < s) (by linarith)
    refine ⟨?_, e2⟩
    rw [e1, hlogW, hddef]; push_cast; ring
  have hgam_meas : Measurable (n51_gGam r₀ η₀) := by
    unfold n51_gGam
    refine Measurable.ite measurableSet_Iic (by fun_prop) (Measurable.ite measurableSet_Iic
      (by fun_prop) (Measurable.ite measurableSet_Iic (by fun_prop)
        (Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop))))
  have hfm : AEStronglyMeasurable f :=
    (((n51_gm_E_gam_cont hx hx4 u hη0 hη1).aestronglyMeasurable).mul
      (n51_gm_dgam_meas r₀ η₀).aestronglyMeasurable).mul aestronglyMeasurable_const
  have hEm : AEStronglyMeasurable E :=
    (((measurable_const.mul (hgam_meas.sub measurable_const)).cexp).aestronglyMeasurable).mul hfm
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
    simp only [hV, (hC4 s hs).1, V0, hA2def, hAjdef]
    rw [show iteratedDeriv 2 (n51_dV 0) w₀ * d ^ 2 / 2 * (s : ℂ) ^ 2 =
      iteratedDeriv 2 (n51_dV 0) w₀ * d ^ 2 / 2 * (s : ℂ) ^ 2 from rfl, e]
    exact (hTV s (hs.trans (min_le_left _ _))).trans (by gcongr)
  have hL1' : ∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|) := by
    intro s
    rw [n51_gm_t_u hx, mul_I_re]
    have := hL1 s
    simp only [hV]
    linarith
  have hfb : ∀ s : ℝ, ‖E s‖ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖ := by
    intro s
    have hE0 := n51_g_E_bound hx hx4 a (n51_gm_gam_region (r₀ := r₀) hη0 hη1 s)
    have hD := n51_gm_dgam_norm r₀ η₀ s
    have hN0 := norm_nonneg (cexp (V s / t))
    have hre := n51_gm_gam_re r₀ hη0 hη1 s
    have hk : ‖cexp (κ * (n51_gGam r₀ η₀ s - w₀))‖ ≤ ‖g0⁻¹‖ * Real.exp |r₀| *
        Real.exp |s| := by
      rw [show (κ : ℂ) * (n51_gGam r₀ η₀ s - w₀) = κ * n51_gGam r₀ η₀ s + -(κ * w₀) by ring,
        Complex.exp_add, Complex.exp_neg, norm_mul, mul_comm, ← hg0, mul_assoc,
        ← Real.exp_add]
      gcongr
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      have e : ((κ : ℂ) * n51_gGam r₀ η₀ s).re = κ * (n51_gGam r₀ η₀ s).re := by simp
      rw [e]
      rcases le_total 0 (n51_gGam r₀ η₀ s).re with h | h
      · calc κ * (n51_gGam r₀ η₀ s).re ≤ 1 * (n51_gGam r₀ η₀ s).re := by gcongr
          _ ≤ _ := by linarith
      · have : κ * (n51_gGam r₀ η₀ s).re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ0 h
        linarith [abs_nonneg r₀, abs_nonneg s]
    have h1 : Real.exp |s| ≤ Real.exp (C * |s|) :=
      Real.exp_le_exp.2 (by nlinarith [abs_nonneg s])
    simp only [hE, hf, norm_mul, Complex.norm_I, mul_one]
    calc ‖cexp (κ * (n51_gGam r₀ η₀ s - w₀))‖ * (‖n51_gE x u (n51_gGam r₀ η₀ s)‖ *
          ‖n51_gDGam r₀ η₀ s‖) ≤ (‖g0⁻¹‖ * Real.exp |r₀| * Real.exp |s|) *
          ((2 * Real.exp (63 * π) * ‖cexp (V s / t)‖) * max 1 |r₀|) := by
          gcongr
      _ = CG * Real.exp |s| * ‖cexp (V s / t)‖ := by ring
      _ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖ := by
          gcongr; exact le_max_right _ _
  have hfl : ∀ s : ℝ, |s| ≤ r' → ‖E s - cexp (V s / t) *
      ∑ m ∈ Finset.range N, n68_amp κ N m w₀ (w₀ + s * d) * t ^ m‖ ≤
        C * ‖t‖ ^ N * ‖cexp (V s / t)‖ := by
    intro s hs
    obtain ⟨e1, e2⟩ := hC4 s hs
    have hs1 : |s| ≤ ε := hs.trans (min_le_right _ _)
    rw [abs_le] at hs1
    have him : (w₀ + s * d).im = η₀ - s := by
      simp [hddef, hw₀def, η₀, Complex.log_im]; ring
    have hloc' := hloc x hxc (by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]; exact hxx₂)
      (by rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; positivity) s
      (hs.trans (min_le_left _ _))
    simp only [hE, hf, hV, e1, e2, show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], mul_assoc,
      mul_one, add_sub_cancel_left]
    rw [n51_g_E_eq hx, n51_g_Psi_strip hx hx4 (by rw [him]; linarith) (by rw [him]; linarith),
      n51_g_exp_V]
    have e : ∀ (G A B Cc : ℂ) (S : ℂ), G * (A * B) - A * Cc * S = A * (G * B - Cc * S) :=
      fun _ _ _ _ _ ↦ by ring
    rw [e, norm_mul]
    calc _ ≤ ‖cexp ((-((w₀ + s * d) ^ 2 / 2) - 2 * π * I * (a - 1) * (w₀ + s * d)) /
          (-2 * π * I * x))‖ * (CL * ‖t‖ ^ N * ‖cexp (Li2c (-cexp (w₀ + s * d)) /
            (-2 * π * I * x))‖) := by gcongr
      _ ≤ ‖cexp ((-((w₀ + s * d) ^ 2 / 2) - 2 * π * I * (a - 1) * (w₀ + s * d)) /
          (-2 * π * I * x))‖ * (C * ‖t‖ ^ N * ‖cexp (Li2c (-cexp (w₀ + s * d)) /
            (-2 * π * I * x))‖) := by gcongr
      _ = _ := by rw [norm_mul (cexp _) (cexp _)]; ring
  obtain ⟨-, hb, -, -⟩ := hK t ht htT V0 A2 Aj B (fun m s ↦ n68_amp κ N m w₀ (w₀ + s * d)) V E
    (by linarith) (fun j hj ↦ (hAc (j + 3) (by omega)).trans hCL)
    (fun m hm l hl ↦ (hBc m hm l hl).trans hCL) hEm hTay
    (fun m hm s hs ↦ (hTa m hm s (hs.trans (min_le_left _ _))).trans (by gcongr))
    hL1' hfb hfl
  -- the coefficients
  have hcoef : ∀ k, lao_coeff N A2 Aj B k = n68_cint κ N w₀ k := fun k ↦
    n68_cint_rotate κ N w₀ hd0 k
  simp only [hcoef] at hb
  -- the contour identity
  have hCont := (n51_grow_contour (c := a - 1 + κ * x) hx hδ hδ2 (by nlinarith) (by nlinarith)
    r₀ η₀ hη0 hη1).2
  push_cast at hCont
  have hI : n29_FI δ x ((a - 1 + κ * x) / z9_b x) =
      1 / (2 * π * z9_b x) * (-I) * (g0 * ∫ s, E s) := by
    rw [hCont]
    have : (fun s ↦ n51_gE x ((a - 1 + κ * x) / z9_b x) (n51_gGam r₀ η₀ s) *
        n51_gDGam r₀ η₀ s) = fun s ↦ (-I) * (g0 * E s) := by
      funext s
      simp only [hE, hf, u, hg0]
      rw [n68_b_E_shift hx a κ, show (κ : ℂ) * n51_gGam r₀ η₀ s =
        κ * w₀ + κ * (n51_gGam r₀ η₀ s - w₀) by ring, Complex.exp_add]
      ring_nf; rw [I_sq]; ring
    rw [this, integral_const_mul, integral_const_mul]; ring
  set M0 := (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)
  have hM : n63_g_Mgrow a W x = 1 / (2 * π * z9_b x) * (-I) * M0 := by
    simp only [n63_g_Mgrow, M0, hA2e, t, V0, w₀]; ring
  rw [hI, hM]
  set S := ∑ k ∈ Finset.range N, n68_cint κ N w₀ k * t ^ k
  have e : 1 / (2 * π * z9_b x) * (-I) * (g0 * ∫ s, E s) -
      g0 * (1 / (2 * π * z9_b x) * (-I) * M0) * S =
      g0 * ((1 / (2 * π * z9_b x) * (-I)) * ((∫ s, E s) - M0 * S)) := by ring
  rw [e, norm_mul, norm_mul, norm_mul (1 / (2 * π * z9_b x) * (-I))]
  set Nn := ‖1 / (2 * π * z9_b x) * (-I)‖
  have hNn : 0 ≤ Nn := norm_nonneg _
  rw [htn] at hb
  have hK' : K * (2 * π * x) ^ N * ‖M0‖ ≤ |K| * (2 * π) ^ N * x ^ N * ‖M0‖ := by
    rw [mul_pow]
    have : 0 ≤ (2 * π) ^ N * x ^ N * ‖M0‖ := by positivity
    nlinarith [le_abs_self K]
  calc ‖g0‖ * (Nn * ‖(∫ s, E s) - M0 * S‖)
      ≤ ‖g0‖ * (Nn * (|K| * (2 * π) ^ N * x ^ N * ‖M0‖)) := by
        gcongr; exact hb.trans hK'
    _ = _ := by ring

end MockTheta.N68
