module

public import MockTheta.N68BDec
public import MockTheta.N62DThm
import Mathlib.Tactic

/-!
# v248 Theorem 271 (1), decaying integrals with the factor `e^{κw}`, on the sector `0 ≤ arg x ≤ 60°`

Notation of v19 §4 at complex `x` (`N54SThm`, `N62DUpper`): `0 < a < 1`, `W² + W = e^{−2πia}`,
`Im W < 0`, `w₁ = Log W`, `V = n51_dV a`, `b = √x`, `t = −2πix`, `I(u) = n29_FI δ x u`,
`M(x) = N54.n54_s_M a W x = (1/(2πb))·(2πt(1 + W)/(1 + 2W))^{1/2}·e^{V(w₁)/t}`.

* `n68_s_dec_upper`: for `Im x > 0`, `arg x ≤ 60°`, `0 ≤ κ ≤ 1` and `N ≥ 1`,
  `I(κb + a/b) = e^{κw₁}·M(x)·(Σ_{k<N} c_k^{int}(W; κ)t^k + O(|x|^N))`, uniformly; proof as in
  `N62.n62_d_upper` (the shift `N62.n62_d_shift` to `Im w = η₁`, (L1) `N54.n54_s_L1`, Lemma B (i))
  with the local data `n68_local` and Lemma P337 (`n63_a_lemmaP337`);
* `n68_s_dec`: the same uniformly on `0 ≤ arg x ≤ 60°` (the real axis is `n68_b_dec`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N68

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N34 MockTheta.N49 MockTheta.N51
  MockTheta.N54 MockTheta.N62 MockTheta.N63

set_option maxHeartbeats 4000000 in
-- the assembly of the hypotheses of Lemma P337 on the horizontal line
/-- **The decaying integrals with the factor `e^{κw}` to all orders for `Im x > 0`**,
`arg x ≤ 60°`, constants uniform in `x` and in the admissible `δ`. -/
theorem n68_s_dec_upper {a κ : ℝ} {W : ℂ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, 0 < x.im → arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ →
      δ < π / 2 - |arg (z9_b x)| →
      ‖n29_FI δ x ((κ * x + a) / z9_b x) - cexp (κ * Complex.log W) * n54_s_M a W x *
          ∑ k ∈ Finset.range N, n68_cint κ N (Complex.log W) k * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n54_s_M a W x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hη0, hη1, hη2⟩ := n51_dw_eta ha0 ha1 hW hWi
  have hηn := (n51_dw_arg hWi).2
  set η := arg W with hηdef
  set w₁ := Complex.log W with hw₁
  obtain ⟨c, hc, hL1⟩ := n54_s_L1 ha0 ha1 hW hWi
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
  set g0 : ℂ := cexp (κ * w₁) with hg0
  have hg0ne : g0 ≠ 0 := Complex.exp_ne_zero _
  refine ⟨‖g0‖ * |K| * (2 * π) ^ N, min x₂ (T₀ / (2 * π)), lt_min hx₂ (by positivity),
    fun x hxi harg hx₁ δ hδ hδ' ↦ ?_⟩
  have hxx₂ : ‖x‖ ≤ x₂ := hx₁.trans (min_le_left _ _)
  have hx4 : ‖x‖ ≤ 1 / 4 := hxx₂.trans hx₂4
  have hxT : ‖x‖ ≤ T₀ / (2 * π) := hx₁.trans (min_le_right _ _)
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  have harg0 : 0 ≤ arg x := arg_nonneg_iff.2 hxi.le
  have hcone := n54_s_cone hx0 harg0 harg
  have harg' : |arg x| ≤ π / 3 := by rw [abs_of_nonneg harg0]; exact harg
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx4 hcone
  obtain ⟨hGi, hshift⟩ := n62_d_shift hxi hx4 hcone ha0.le hκ0 hκ1 (η := η) hηn.le hη1.le hη0
    hδ hδ'
  set F := n54_s_F x (((κ : ℂ) * x + a) / z9_b x) with hF
  set f : ℝ → ℂ := fun s ↦ F (w₁ + s * d) with hf
  set r₁ := w₁.re
  have hw : w₁ = (r₁ : ℂ) + η * I := by
    rw [hηdef, ← Complex.log_im]; exact (Complex.re_add_im w₁).symm
  have hfG : ∀ s : ℝ, f s = F (((r₁ + s : ℝ) : ℂ) + η * I) := by
    intro s; simp only [f, hddef, mul_one]; congr 1; rw [hw]; push_cast; ring
  have hfi : Integrable f := by
    refine (hGi.comp_add_left r₁).congr (Eventually.of_forall fun s ↦ ?_)
    simp only [hfG]
  have hint : ∫ s : ℝ, F (s + η * I) = ∫ s, f s := by
    simp_rw [hfG]
    exact (integral_add_left_eq_self (fun s : ℝ ↦ F ((s : ℂ) + η * I)) r₁).symm
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by simp [t, hpi.ne', hx0, I_ne_zero]
  have hnt : ‖t‖ = 2 * π * ‖x‖ := n54_s_norm_t x
  set V : ℝ → ℂ := fun s ↦ n51_dV a (w₁ + s * d) with hV
  have hstrip : ∀ s : ℝ, |(w₁ + s * d).im| < π := fun s ↦ by
    simpa [hddef] using n51_dw_strip hWi s
  set Q : ℝ → ℂ := fun s ↦
    cexp ((-((w₁ + s * d) ^ 2 / 2) - 2 * π * I * a * (w₁ + s * d)) / t) with hQ
  set E : ℝ → ℂ := fun s ↦ cexp (κ * (s * d)) * (Q s * cexp (-fadInt x (w₁ + s * d) (1 / 2)))
    with hE
  have hfe : ∀ s : ℝ, f s = g0 * E s := fun s ↦ by
    simp only [f, hF, E, Q, g0]
    rw [n62_d_F_kappa hxr, n54_s_F_strip hxr hcx a (hstrip s),
      show (κ : ℂ) * (w₁ + s * d) = κ * w₁ + κ * (s * d) by ring, Complex.exp_add]
    ring
  have hEi : Integrable E := by
    have : E = fun s ↦ g0⁻¹ * f s := by
      funext s; rw [hfe, ← mul_assoc, inv_mul_cancel₀ hg0ne, one_mul]
    rw [this]; exact hfi.const_mul _
  have hVe : ∀ s : ℝ, cexp (V s / t) = Q s * cexp (Li2c (-cexp (w₁ + s * d)) / t) := by
    intro s; rw [← Complex.exp_add]; congr 1; simp only [V, n51_dV]; ring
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
    have := hL1 x hx0 hcone hxi.le s
    simp only [V, hddef, mul_one, t]
    exact this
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
    have hB := n49_lemmaB_i_cone hx0 hx4 hcone (w := w₁ + s * d) (hstrip s).le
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
    have hloc' := hloc x hx0 hxx₂ harg' s hs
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
  have hM : n54_s_M a W x = 1 / (2 * π * z9_b x) * M' := by
    simp only [n54_s_M, M', t]; ring
  have hfint : ∫ s, f s = g0 * ∫ s, E s := by
    simp_rw [hfe]; exact integral_const_mul _ _
  rw [hshift, hint, hM, hfint]
  set S := ∑ k ∈ Finset.range N, n68_cint κ N w₁ k * t ^ k
  set k0 : ℂ := 1 / (2 * π * z9_b x)
  have e : k0 * (g0 * ∫ s, E s) - g0 * (k0 * M') * S = g0 * (k0 * ((∫ s, E s) - M' * S)) := by
    ring
  rw [e, norm_mul, norm_mul, norm_mul]
  rw [hnt] at hb
  have hK' : K * (2 * π * ‖x‖) ^ N * ‖M'‖ ≤ |K| * (2 * π) ^ N * ‖x‖ ^ N * ‖M'‖ := by
    rw [mul_pow]
    have : 0 ≤ (2 * π) ^ N * ‖x‖ ^ N * ‖M'‖ := by positivity
    nlinarith [le_abs_self K]
  calc ‖g0‖ * (‖k0‖ * ‖(∫ s, E s) - M' * S‖) ≤
        ‖g0‖ * (‖k0‖ * (|K| * (2 * π) ^ N * ‖x‖ ^ N * ‖M'‖)) := by
        gcongr; exact hb.trans hK'
    _ = _ := by ring

/-- **The decaying integrals with the factor `e^{κw}` to all orders on the sector**
`0 ≤ arg x ≤ 60°`: `|I(κb + a/b) − e^{κw₁}M(x)Σ_{k<N} c_k^{int}(W; κ)t^k| ≤ C|x|^N|M(x)|`. -/
theorem n68_s_dec {a κ : ℝ} {W : ℂ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2 - π / 6) {N : ℕ} (hN : 1 ≤ N) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x → arg x ≤ π / 3 →
      ‖n29_FI δ x (κ * z9_b x + a / z9_b x) - cexp (κ * Complex.log W) * n54_s_M a W x *
          ∑ k ∈ Finset.range N, n68_cint κ N (Complex.log W) k * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n54_s_M a W x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C₁, x₁, hx₁, h1⟩ := n68_s_dec_upper ha0 ha1 hW hWi hκ0 hκ1 hN
  obtain ⟨C₂, x₂, hx₂, h2⟩ := n68_b_dec ha0 ha1 hW hWi hκ0 hκ1 hδ (by linarith) hN
  refine ⟨max C₁ C₂, min x₁ x₂, lt_min hx₁ hx₂, fun x hx0 hxx harg0 harg1 ↦ ?_⟩
  have hu : ∀ y : ℂ, 0 < y.re → (κ : ℂ) * z9_b y + a / z9_b y = (κ * y + a) / z9_b y := by
    intro y hy
    have hb := n29_b_ne hy
    have hb2 := n29_b_sq hy
    generalize z9_b y = b at hb hb2 ⊢
    rw [← hb2]; field_simp
  rcases (arg_nonneg_iff.1 harg0).lt_or_eq with hxi | hxi
  · have hcone := n54_s_cone hx0 harg0 harg1
    have hb : |arg (z9_b x)| = arg x / 2 := by
      rw [n54_s_arg_b hx0, abs_of_nonneg (by linarith)]
    rw [hu x (n49_re_pos hx0 hcone)]
    have := h1 x hxi harg1 (hxx.trans (min_le_left _ _)) δ hδ (by rw [hb]; linarith)
    exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (norm_nonneg _))
  · have hre : 0 < x.re := by
      rcases lt_trichotomy x.re 0 with h | h | h
      · have := arg_eq_pi_iff.2 ⟨h, hxi.symm⟩; linarith
      · exact absurd (Complex.ext h hxi.symm) hx0
      · exact h
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, x = r := ⟨x.re, Complex.ext (by simp) (by simp [hxi.symm])⟩
    rw [ofReal_re] at hre
    have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hre.le]
    have hM : n54_s_M a W r = n51_dM a W r := rfl
    rw [hn] at hxx ⊢
    rw [hM]
    refine (h2 r hre (hxx.trans (min_le_right _ _))).trans ?_
    gcongr
    exact le_max_right _ _

end MockTheta.N68
