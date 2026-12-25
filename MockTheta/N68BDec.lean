module

public import MockTheta.N68ALocal
public import MockTheta.N63ALemmaP337
public import MockTheta.N63GDec
import Mathlib.Tactic

/-!
# v248 Theorem 271 (1), decaying integrals with the factor `e^{κw}`, at real `x`: all orders

Notation of v19 §4 (`N51Dec`): `0 < a < 1`, `W² + W = e^{−2πia}`, `Im W < 0`,
`w₁ = Log W = r₁ + iη₁`, `V = n51_dV a`, real `x > 0`, `b = √x`, `t = −2πix`,
`I(u) = n29_FI δ x u`, `M(x) = n51_dM a W x = (1/(2πb))·(2πt(1 + W)/(1 + 2W))^{1/2}·e^{V(w₁)/t}`.

* `n68_b_dec`: for `0 ≤ κ ≤ 1` and every `N ≥ 1`,
  `I(κb + a/b) = e^{κw₁}·M(x)·(Σ_{k<N} c_k^{int}(W; κ)t^k + O(x^N))`,
  `c_k^{int}(W; κ) = n68_cint κ N (Log W) k`. Proof as in `N51.n51_dec_gen`: the contour shift
  `N51.n51_ds_shift` to `Im w = η₁` (direction `d = 1`), (L1) `N51.n51_dv_L1`, the global bound
  from v19 Lemma B (i) with `|e^{κs}| ≤ e^{|s|}`, the local data `n68_local` (v16 Lemma S), and
  Lemma P337 (`n63_a_lemmaP337`) applied to `e^{−κw₁}` times the integrand.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N68

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N34 MockTheta.N49 MockTheta.N51
  MockTheta.N63

set_option maxHeartbeats 4000000 in
-- the assembly of the hypotheses of Lemma P337 on the horizontal line
/-- **The decaying integrals with the factor `e^{κw}` to all orders, at real `x`.** For
`0 < a < 1`, `W` the root of `W² + W = e^{−2πia}` with `Im W < 0`, `0 ≤ κ ≤ 1` and `N ≥ 1` there
are `C`, `x₁ > 0` with `|I(κb + a/b) − e^{κ Log W}·M(x)·Σ_{k<N} c_k^{int}(W; κ)t^k| ≤
C·x^N·|M(x)|` for `0 < x ≤ x₁`, `M = n51_dM a W x`, `t = −2πix`. -/
theorem n68_b_dec {a κ : ℝ} {W : ℂ} {δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hδ : 0 < δ) (hδ2 : δ < π / 2) {N : ℕ} (hN : 1 ≤ N) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x (κ * z9_b x + a / z9_b x) - cexp (κ * Complex.log W) * n51_dM a W x *
          ∑ k ∈ Finset.range N, n68_cint κ N (Complex.log W) k * (-2 * π * I * x) ^ k‖ ≤
        C * x ^ N * ‖n51_dM a W x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hη0, hη1, hη2⟩ := n51_dw_eta ha0 ha1 hW hWi
  have hηn := (n51_dw_arg hWi).2
  set η := arg W with hηdef
  set w₁ := Complex.log W with hw₁
  obtain ⟨c, hc, hL1⟩ := n51_dv_L1 ha0 ha1 hW hWi
  have hw₁s : |w₁.im| < π := by simpa using n51_dw_strip hWi 0
  set d : ℂ := 1 with hddef
  have hd : ‖d‖ = 1 := by simp [d]
  have hd0 : d ≠ 0 := one_ne_zero
  obtain ⟨r, hr, CL, hCL0, x₂, hx₂, hx₂4, hAc, hBc, hTV, hTa, hloc⟩ :=
    n68_local hw₁s hN hd (κ : ℂ)
  set C : ℝ := max (max CL 1) (Real.exp (63 * π)) with hCdef
  have hC1 : 1 ≤ C := le_max_of_le_left (le_max_right _ _)
  have hCL : CL ≤ C := le_max_of_le_left (le_max_left _ _)
  have hC0 : 0 ≤ C := by linarith
  set A2 : ℂ := iteratedDeriv 2 (n51_dV 0) w₁ * d ^ 2 with hA2def
  set Aj : ℕ → ℂ := fun j ↦ iteratedDeriv j (n51_dV 0) w₁ * d ^ j / (j ! : ℂ) with hAjdef
  set B : ℕ → ℕ → ℂ := fun m l ↦
    iteratedDeriv l (n68_amp κ N m w₁) w₁ * d ^ l / (l ! : ℂ) with hBdef
  have h1W := n51_dw_one_ne hWi
  have hW0 := n51_dw_ne hWi
  have h2W : 1 + 2 * W ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hA2e : A2 = -(1 + 2 * W) / (1 + W) := by
    rw [hA2def, n63_g_dV0_d2 hw₁s, hw₁, Complex.exp_log hW0, hddef]
    field_simp; ring
  obtain ⟨T₀, hT₀, K, hK⟩ := n63_a_lemmaP337 hN hc hr hC0 (A := ‖A2‖ + 1) (by positivity)
  set D : ℝ := -(2 * η + 2 * π * a)
  have hD : 0 < D := by simp only [D]; linarith
  set g0 : ℂ := cexp (κ * w₁) with hg0
  have hg0ne : g0 ≠ 0 := Complex.exp_ne_zero _
  refine ⟨‖g0‖ * |K| * (2 * π) ^ N, min x₂ (min (T₀ / (2 * π)) (D / (4 * π))),
    lt_min hx₂ (lt_min (by positivity) (by positivity)), fun x hx hx₁ ↦ ?_⟩
  have hxx₂ : x ≤ x₂ := hx₁.trans (min_le_left _ _)
  have hx4 : x ≤ 1 / 4 := hxx₂.trans hx₂4
  have hxT : x ≤ T₀ / (2 * π) := hx₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxD : x ≤ D / (4 * π) := hx₁.trans ((min_le_right _ _).trans (min_le_right _ _))
  set b := Real.sqrt x with hbdef
  have hb0 : 0 < b := Real.sqrt_pos.2 hx
  have hbb : b * b = x := Real.mul_self_sqrt hx.le
  have hzb : z9_b (x : ℂ) = b := n29_b_real hx
  set u : ℝ := κ * b + a / b with hu
  set h : ℝ := η / (2 * π * b) with hh
  -- the contour shift
  have hh1 : -(1 / (2 * b)) < h := by
    simp only [h]; rw [neg_lt, ← neg_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hh0 : h < 0 := div_neg_of_neg_of_pos hηn (by positivity)
  have hu0 : 0 < u := by simp only [u]; positivity
  have hhu : 0 < h + u := by
    have e : h + u = (η + 2 * π * a) / (2 * π * b) + κ * b := by
      simp only [h, u]; field_simp; ring
    rw [e]; have : 0 < (η + 2 * π * a) / (2 * π * b) := div_pos (by linarith) (by positivity)
    positivity
  have h2hu : 2 * h + u < 0 := by
    have e : 2 * h + u = (2 * π * κ * x - D) / (2 * π * b) := by
      simp only [h, u, D]; rw [← hbb]; field_simp; ring
    rw [e]; apply div_neg_of_neg_of_pos _ (by positivity)
    have : 2 * π * κ * x ≤ 2 * π * x := by
      have := mul_le_mul_of_nonneg_left hκ1 (by positivity : (0 : ℝ) ≤ 2 * π * x); linarith
    have : 2 * π * x ≤ D / 2 := by rw [le_div_iff₀ (by positivity)] at hxD; linarith
    linarith
  obtain ⟨hGi, hshift⟩ := n51_ds_shift hx hx4 hδ hδ2 hh1 hh0 hu0 hhu h2hu
  have hFI : n29_FI δ x (κ * z9_b x + a / z9_b x) = n29_FI δ x (u : ℂ) := by
    rw [hzb]; congr 1; simp only [u]; push_cast; ring
  -- the change of variables
  set k : ℝ := 1 / (2 * π * b) with hk
  have hk0 : 0 < k := by positivity
  set r₁ := w₁.re
  set G : ℝ → ℂ := fun s' ↦ n51_dF x u (s' + h * I) with hG
  set f : ℝ → ℂ := fun s ↦ n51_dF x u ((w₁ + s * d) / (2 * π * b)) with hf
  have hfG : ∀ s : ℝ, f s = G (k * (r₁ + s)) := by
    intro s
    simp only [f, G, hddef, mul_one]
    congr 1
    have hw : w₁ = r₁ + η * I := by
      rw [hηdef, ← Complex.log_im]; exact (Complex.re_add_im w₁).symm
    rw [hw]
    have : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb0.ne'
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    simp only [k, h]; push_cast; field_simp; ring
  have hfi : Integrable f := by
    have := (hGi.comp_mul_left' hk0.ne').comp_add_left r₁
    refine this.congr (Eventually.of_forall fun s ↦ ?_)
    simp only [hfG]
  have hint : ∫ s', G s' = k * ∫ s, f s := by
    have h1 : ∫ s, f s = ∫ s, G (k * s) := by
      simp_rw [hfG]
      exact integral_add_left_eq_self (fun s ↦ G (k * s)) r₁
    rw [h1, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hk0), Complex.real_smul,
      ← mul_assoc]
    have : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk0.ne'
    push_cast; field_simp
  -- the integrand
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by
    simp only [t]; simp [hpi.ne', hx.ne', I_ne_zero]
  have hnt : ‖t‖ = 2 * π * x := n51_dec_norm_t hx
  set V : ℝ → ℂ := fun s ↦ n51_dV a (w₁ + s * d) with hV
  have hstrip : ∀ s : ℝ, |(w₁ + s * d).im| < π := fun s ↦ by
    simpa [hddef] using n51_dw_strip hWi s
  set Q : ℝ → ℂ := fun s ↦
    cexp ((-((w₁ + s * d) ^ 2 / 2) - 2 * π * I * a * (w₁ + s * d)) / t) with hQ
  set E : ℝ → ℂ := fun s ↦ cexp (κ * (s * d)) * (Q s * cexp (-fadInt x (w₁ + s * d) (1 / 2)))
    with hE
  have hfe : ∀ s : ℝ, f s = g0 * E s := fun s ↦ by
    have := n51_dec_ident hx hx4 a κ (hstrip s)
    simp only [f, u, E, Q, g0]
    rw [this, show (κ : ℂ) * (w₁ + s * d) = κ * w₁ + κ * (s * d) by ring, Complex.exp_add]
    ring
  have hEi : Integrable E := by
    have : E = fun s ↦ g0⁻¹ * f s := by
      funext s; rw [hfe, ← mul_assoc, inv_mul_cancel₀ hg0ne, one_mul]
    rw [this]; exact hfi.const_mul _
  have hVe : ∀ s : ℝ, cexp (V s / t) = Q s * cexp (Li2c (-cexp (w₁ + s * d)) / t) := by
    intro s; rw [← Complex.exp_add]; congr 1; simp only [V, n51_dV]; ring
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hxn : ‖(x : ℂ)‖ ≤ 1 / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.le]; exact hx4
  have hcone : ‖(x : ℂ)‖ ≤ 2 * (x : ℂ).re := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.le, ofReal_re]; linarith
  have hT : ‖t‖ ≤ T₀ := by
    rw [hnt]; rw [le_div_iff₀ (by positivity)] at hxT; linarith
  have hcrit : iteratedDeriv 1 (n51_dV 0) w₁ = -(-(2 * π * I * a)) := by
    rw [n63_g_dV0_d1 hw₁s]
    have h0 := n51_dw_crit ha0 ha1 hW hWi
    simp only [n51_dV1]
    rw [hw₁, Complex.exp_log hW0]
    push_cast
    linear_combination -h0
  have hTay : ∀ s : ℝ, |s| ≤ r → ‖V s - n51_dV a w₁ - A2 / 2 * s ^ 2 -
      ∑ j ∈ Finset.range (2 * N - 1), Aj (j + 3) * (s : ℂ) ^ (j + 3)‖ ≤
        C * |s| ^ (2 * N + 2) := by
    intro s hs
    have e := n63_g_taylor_V hN (d := d) hcrit (V := n51_dV a) (n63_g_dV_eq a) s
    simp only [hV, hA2def, hAjdef]
    rw [e]
    exact (hTV s hs).trans (by gcongr)
  have hL1' : ∀ s : ℝ, ((V s - n51_dV a w₁) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤
      -(c * min (s ^ 2) |s|) := by
    intro s
    rw [n51_dec_u hx, mul_I_re, sub_im]
    have := hL1 s
    simp only [V, hddef, mul_one]; linarith
  have hks : ∀ s : ℝ, ‖cexp (κ * (s * d))‖ ≤ Real.exp (C * |s|) := fun s ↦ by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have e : ((κ : ℂ) * (s * d)).re = κ * s := by simp [hddef]
    rw [e]
    calc κ * s ≤ κ * |s| := mul_le_mul_of_nonneg_left (le_abs_self s) hκ0
      _ ≤ 1 * |s| := by gcongr
      _ ≤ C * |s| := by gcongr
  have hfb : ∀ s : ℝ, ‖E s‖ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖ := by
    intro s
    simp only [E]
    rw [hVe, norm_mul, norm_mul, norm_mul]
    have hB := n49_lemmaB_i_cone hxc hxn hcone (w := w₁ + s * d) (hstrip s).le
    have hEC : Real.exp (63 * π) ≤ C := le_max_right _ _
    calc _ ≤ Real.exp (C * |s|) * (‖Q s‖ *
          (Real.exp (63 * π) * ‖cexp (Li2c (-cexp (w₁ + s * d)) / t)‖)) := by
          gcongr
          · exact hks s
      _ ≤ Real.exp (C * |s|) * (‖Q s‖ *
          (C * ‖cexp (Li2c (-cexp (w₁ + s * d)) / t)‖)) := by gcongr
      _ = _ := by ring
  have hfl : ∀ s : ℝ, |s| ≤ r → ‖E s - cexp (V s / t) *
      ∑ m ∈ Finset.range N, n68_amp κ N m w₁ (w₁ + s * d) * t ^ m‖ ≤
        C * ‖t‖ ^ N * ‖cexp (V s / t)‖ := by
    intro s hs
    have hloc' := hloc x hxc (by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]; exact hxx₂)
      (by rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; positivity) s hs
    have e : E s - cexp (V s / t) *
        ∑ m ∈ Finset.range N, n68_amp κ N m w₁ (w₁ + s * d) * t ^ m =
        Q s * (cexp (κ * (s * d)) * cexp (-fadInt x (w₁ + s * d) (1 / 2)) -
          cexp (Li2c (-cexp (w₁ + s * d)) / t) *
            ∑ m ∈ Finset.range N, n68_amp κ N m w₁ (w₁ + s * d) * t ^ m) := by
      simp only [E]; rw [hVe]; ring
    rw [e, norm_mul, hVe, norm_mul (Q s)]
    calc _ ≤ ‖Q s‖ * (CL * ‖t‖ ^ N * ‖cexp (Li2c (-cexp (w₁ + s * d)) / t)‖) := by gcongr
      _ ≤ ‖Q s‖ * (C * ‖t‖ ^ N * ‖cexp (Li2c (-cexp (w₁ + s * d)) / t)‖) := by gcongr
      _ = _ := by ring
  obtain ⟨-, hb, -, -⟩ := hK t ht0 hT (n51_dV a w₁) A2 Aj B
    (fun m s ↦ n68_amp κ N m w₁ (w₁ + s * d)) V E (by linarith)
    (fun j hj ↦ (hAc (j + 3) (by omega)).trans hCL)
    (fun m hm l hl ↦ (hBc m hm l hl).trans hCL) hEi.aestronglyMeasurable hTay
    (fun m hm s hs ↦ (hTa m hm s hs).trans (by gcongr))
    hL1' hfb hfl
  have hcoef : ∀ k, lao_coeff N A2 Aj B k = n68_cint κ N w₁ k := fun k ↦
    n68_cint_rotate κ N w₁ hd0 k
  simp only [hcoef] at hb
  -- assemble
  have hroot : 2 * π * t / -A2 = 2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W) := by
    rw [hA2e]; simp only [t]; field_simp
  rw [hroot] at hb
  set M' : ℂ := (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
    cexp (n51_dV a w₁ / t) with hM'
  have hM : n51_dM a W x = (k : ℂ) * M' := by
    simp only [n51_dM, M', k, hzb, t]; push_cast; ring
  have hfint : ∫ s, f s = g0 * ∫ s, E s := by
    simp_rw [hfe]; exact integral_const_mul _ _
  rw [hFI, hshift, hint, hM, hfint]
  set S := ∑ k ∈ Finset.range N, n68_cint κ N w₁ k * t ^ k
  have e : (k : ℂ) * (g0 * ∫ s, E s) - g0 * ((k : ℂ) * M') * S =
      g0 * ((k : ℂ) * ((∫ s, E s) - M' * S)) := by ring
  rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
  rw [hnt] at hb
  have hK' : K * (2 * π * x) ^ N * ‖M'‖ ≤ |K| * (2 * π) ^ N * x ^ N * ‖M'‖ := by
    rw [mul_pow]
    have : 0 ≤ (2 * π) ^ N * x ^ N * ‖M'‖ := by positivity
    nlinarith [le_abs_self K]
  calc ‖g0‖ * (k * ‖(∫ s, E s) - M' * S‖) ≤
        ‖g0‖ * (k * (|K| * (2 * π) ^ N * x ^ N * ‖M'‖)) := by
        gcongr; exact hb.trans hK'
    _ = _ := by ring

end MockTheta.N68
