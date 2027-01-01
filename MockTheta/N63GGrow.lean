module

public import MockTheta.N63GCoef
public import MockTheta.N63ALemmaP337
public import MockTheta.N51GrowThm
import Mathlib.Tactic

/-!
# v248 Theorem 271 (1), growing integral, at real `x`: all orders

Notation of v22 §1–§2 (`N51GrowDefs`): `0 < a < 1`, `W² + W = e^{−2πia}`, `Im W > 0`,
`w₀ = Log W = r₀ + iη₀`, `V = n51_gV a` (`−w²/2 − 2πi(a − 1)w + Li₂(−e^w)`), real `x > 0`,
`b = √x`, `t = −2πix`, `I(u) = n29_FI δ x u`, the contour `C = n51_gGam r₀ η₀`, and
`c_k^{int}(W; 0) = n63_g_cint N (Log W) k` (`N63GLocal`).

* `n63_g_Mgrow a W x = (1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}`, the main term of
  `N51.n51_grow_thm13` (v22 Theorem 13 (a));
* `n63_g_grow`: `I((a−1)/b) = M(x)·(Σ_{k<N} c_k^{int}(W; 0)t^k + O(x^N))` for every
  `N ≥ 1`. Proof: the contour identity `N51.n51_grow_contour`, (L1) `N51.n51_grow_L1`, the global
  bound `N51.n51_g_E_bound`, the local data `n63_g_local` along the vertical piece `C₄`
  (`d = −i`) from v16 Lemma S (`n63_g_SHyp_holds`), and Lemma P337 (`n63_a_lemmaP337`); the
  coefficients along `d = −i` are those along `d = 1` (`n63_g_cint_rotate`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N49 MockTheta.N51

/-- The main term `M(x) = (1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}` of the growing integral
(the text's `(2πt/(−V″))^{1/2}` with the root whose quotient by `−i` has positive real part). -/
def n63_g_Mgrow (a : ℝ) (W : ℂ) (x : ℝ) : ℂ :=
  1 / (2 * π * z9_b x) * (-I) *
    (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
    cexp (n51_gV a (Complex.log W) / (-2 * π * I * x))

lemma n63_g_gV_eq (a : ℝ) (w : ℂ) : n51_gV a w = n51_dV 0 w + (-(2 * π * I * (a - 1))) * w := by
  simp only [n51_gV, n51_dV]; push_cast; ring

set_option maxHeartbeats 4000000 in
-- the assembly of the hypotheses of Lemma P337 on the contour `C`
/-- **v248 Theorem 271 (1), growing integral, at real `x`.** For `0 < a < 1`, `W` the root of
`W² + W = e^{−2πia}` with `Im W > 0` and every `N ≥ 1` there are `C`, `x₁ > 0` with
`|I((a−1)/b) − M(x)·Σ_{k<N} c_k^{int}(W; 0)t^k| ≤ C·x^N·|M(x)|` for `0 < x ≤ x₁`,
`M = n63_g_Mgrow a W x`, `t = −2πix`.

Scope: real `x → 0⁺` only (the text has `0 ≤ arg x ≤ ε(a)`); `I = n29_FI δ x` along `e^{−iδ}ℝ`,
`0 < δ < π/2`; `c_k^{int}(W; 0) = n63_g_cint N (Log W) k` is Lemma P337's `c_k` (`lao_coeff N`) at
the Taylor data of `V` and of the amplitude `exp(Σ_{j≥1} B_{2j}(½)/(2j)!·t^{2j−1}Li_{2−2j}(−e^w))`
at `w₀` (the text's definition); its independence of `N` and the Eulerian-polynomial form are not
formalised. All `0 < a < 1` are covered, `a = ½` included (Lemma S holds on the whole strip). -/
theorem n63_g_grow {a : ℝ} {W : ℂ} {δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) (hδ : 0 < δ)
    (hδ2 : δ < π / 2) {N : ℕ} (hN : 1 ≤ N) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n63_g_Mgrow a W x *
          ∑ k ∈ Finset.range N, n63_g_cint N (Complex.log W) k * (-2 * π * I * x) ^ k‖ ≤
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
    n63_g_local n63_g_SHyp_holds hw₀ hN hd
  set ε := min η₀ (π - η₀) / 2 with hε
  have hεp : 0 < ε := by simp only [ε]; exact div_pos (lt_min hη0 (by linarith)) two_pos
  have hε1 : ε ≤ η₀ / 2 := by simp only [ε]; linarith [min_le_left η₀ (π - η₀)]
  have hε2 : ε ≤ (π - η₀) / 2 := by simp only [ε]; linarith [min_le_right η₀ (π - η₀)]
  set r' := min r ε
  have hr' : 0 < r' := lt_min hr hεp
  set CG := 2 * Real.exp (63 * π) * max 1 |r₀|
  set C := max CL CG with hCdef
  have hC0 : 0 ≤ C := le_max_of_le_left hCL0
  set A2 : ℂ := iteratedDeriv 2 (n51_dV 0) w₀ * d ^ 2 with hA2def
  set Aj : ℕ → ℂ := fun j ↦ iteratedDeriv j (n51_dV 0) w₀ * d ^ j / (j ! : ℂ) with hAjdef
  set B : ℕ → ℕ → ℂ := fun m l ↦ iteratedDeriv l (n63_g_amp N m) w₀ * d ^ l / (l ! : ℂ)
    with hBdef
  have hW0 : W ≠ 0 := n51_gW_ne hWi
  have h1W : 1 + W ≠ 0 := n51_gW_one_ne hWi
  have hA2e : -A2 = -(1 + 2 * W) / (1 + W) := by
    rw [hA2def, n63_g_dV0_d2 hw₀, hw₀def, Complex.exp_log hW0, hddef]
    field_simp
    ring_nf
    rw [I_sq]; ring
  obtain ⟨T₀, hT₀, K, hK⟩ := n63_a_lemmaP337 hN hc hr' hC0 (A := ‖A2‖ + 1) (by positivity)
  refine ⟨|K| * (2 * π) ^ N, min x₂ (T₀ / (2 * π)), lt_min hx₂ (by positivity),
    fun x hx hx1 ↦ ?_⟩
  have hxx₂ : x ≤ x₂ := hx1.trans (min_le_left _ _)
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
  have hfm : AEStronglyMeasurable f :=
    (((n51_gm_E_gam_cont hx hx4 u hη0 hη1).aestronglyMeasurable).mul
      (n51_gm_dgam_meas r₀ η₀).aestronglyMeasurable).mul aestronglyMeasurable_const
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
    exact (hTV s (hs.trans (min_le_left _ _))).trans (by gcongr; exact le_max_left _ _)
  have hL1' : ∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|) := by
    intro s
    rw [n51_gm_t_u hx, mul_I_re]
    have := hL1 s
    simp only [hV]
    linarith
  have hfb : ∀ s : ℝ, ‖f s‖ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖ := by
    intro s
    have hE := n51_g_E_bound hx hx4 a (n51_gm_gam_region (r₀ := r₀) hη0 hη1 s)
    have hD := n51_gm_dgam_norm r₀ η₀ s
    have hN0 := norm_nonneg (cexp (V s / t))
    have h1 : 1 ≤ Real.exp (C * |s|) := Real.one_le_exp (by positivity)
    simp only [hf, norm_mul, Complex.norm_I, mul_one]
    calc ‖n51_gE x u (n51_gGam r₀ η₀ s)‖ * ‖n51_gDGam r₀ η₀ s‖ ≤
          (2 * Real.exp (63 * π) * ‖cexp (V s / t)‖) * max 1 |r₀| :=
          mul_le_mul hE hD (norm_nonneg _) (by positivity)
      _ = CG * ‖cexp (V s / t)‖ := by ring
      _ ≤ C * ‖cexp (V s / t)‖ := by gcongr; exact le_max_right _ _
      _ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hN0 h1) hC0
  have hfl : ∀ s : ℝ, |s| ≤ r' → ‖f s - cexp (V s / t) *
      ∑ m ∈ Finset.range N, n63_g_amp N m (w₀ + s * d) * t ^ m‖ ≤
        C * ‖t‖ ^ N * ‖cexp (V s / t)‖ := by
    intro s hs
    obtain ⟨e1, e2⟩ := hC4 s hs
    have hs1 : |s| ≤ ε := hs.trans (min_le_right _ _)
    rw [abs_le] at hs1
    have him : (w₀ + s * d).im = η₀ - s := by
      simp [hddef, hw₀def, η₀, Complex.log_im]; ring
    have hloc' := hloc x hx hxx₂ s (hs.trans (min_le_left _ _))
    simp only [hf, hV, e1, e2, show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], mul_assoc,
      mul_one]
    rw [n51_g_E_eq hx, n51_g_Psi_strip hx hx4 (by rw [him]; linarith) (by rw [him]; linarith),
      n51_g_exp_V, show ∀ A B Cc S : ℂ, A * B - A * Cc * S = A * (B - Cc * S) from
        fun _ _ _ _ ↦ by ring, norm_mul]
    calc _ ≤ ‖cexp ((-((w₀ + s * d) ^ 2 / 2) - 2 * π * I * (a - 1) * (w₀ + s * d)) /
          (-2 * π * I * x))‖ * (CL * ‖t‖ ^ N * ‖cexp (Li2c (-cexp (w₀ + s * d)) /
            (-2 * π * I * x))‖) := by gcongr
      _ ≤ ‖cexp ((-((w₀ + s * d) ^ 2 / 2) - 2 * π * I * (a - 1) * (w₀ + s * d)) /
          (-2 * π * I * x))‖ * (C * ‖t‖ ^ N * ‖cexp (Li2c (-cexp (w₀ + s * d)) /
            (-2 * π * I * x))‖) := by gcongr; exact le_max_left _ _
      _ = _ := by rw [norm_mul (cexp _) (cexp _)]; ring
  obtain ⟨-, hb, -, -⟩ := hK t ht htT V0 A2 Aj B (fun m s ↦ n63_g_amp N m (w₀ + s * d)) V f
    (by linarith) (fun j hj ↦ (hAc (j + 3) (by omega)).trans (le_max_left _ _))
    (fun m hm l hl ↦ (hBc m hm l hl).trans (le_max_left _ _)) hfm hTay
    (fun m hm s hs ↦ (hTa m hm s (hs.trans (min_le_left _ _))).trans
      (by gcongr; exact le_max_left _ _))
    hL1' hfb hfl
  -- the coefficients
  have hcoef : ∀ k, lao_coeff N A2 Aj B k = n63_g_cint N w₀ k := fun k ↦
    n63_g_cint_rotate N w₀ hd0 k
  simp only [hcoef] at hb
  -- the contour identity
  have hCont := (n51_grow_contour (c := a - 1) hx hδ hδ2 (by linarith) (by linarith)
    r₀ η₀ hη0 hη1).2
  push_cast at hCont
  have hI : n29_FI δ x u = 1 / (2 * π * z9_b x) * (-I) * ∫ s, f s := by
    rw [hCont]
    have : (fun s ↦ n51_gE x ((a - 1) / z9_b x) (n51_gGam r₀ η₀ s) * n51_gDGam r₀ η₀ s) =
        fun s ↦ (-I) * f s := by
      funext s; simp only [hf, u]; ring_nf; rw [I_sq]; ring
    rw [this, integral_const_mul]; ring
  set M0 := (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)
  have hM : n63_g_Mgrow a W x = 1 / (2 * π * z9_b x) * (-I) * M0 := by
    simp only [n63_g_Mgrow, M0, hA2e, t, V0, w₀]; ring
  rw [hI, hM]
  have e : ∀ X Y : ℂ, 1 / (2 * π * z9_b x) * (-I) * X - 1 / (2 * π * z9_b x) * (-I) * M0 * Y =
      (1 / (2 * π * z9_b x) * (-I)) * (X - M0 * Y) := fun X Y ↦ by ring
  rw [e, norm_mul, norm_mul (1 / (2 * π * z9_b x) * (-I))]
  set Nn := ‖1 / (2 * π * z9_b x) * (-I)‖
  have hNn : 0 ≤ Nn := norm_nonneg _
  rw [htn] at hb
  have hK' : K * (2 * π * x) ^ N * ‖M0‖ ≤ |K| * (2 * π) ^ N * x ^ N * ‖M0‖ := by
    rw [mul_pow]
    have : 0 ≤ (2 * π) ^ N * x ^ N * ‖M0‖ := by positivity
    nlinarith [le_abs_self K]
  calc Nn * ‖(∫ s, f s) - M0 * ∑ k ∈ Finset.range N, n63_g_cint N w₀ k * t ^ k‖
      ≤ Nn * (|K| * (2 * π) ^ N * x ^ N * ‖M0‖) := mul_le_mul_of_nonneg_left (hb.trans hK') hNn
    _ = _ := by ring

end MockTheta.N63
