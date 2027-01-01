module

public import MockTheta.N56U1
public import MockTheta.N51GrowMain
public import MockTheta.N51GrowContour
import Mathlib.Tactic

/-!
# v22 Theorem 13 (a) uniformly in `a`: Lemma L on the contour `C` with explicit constants

Real `x > 0`, `b = √x`, `t = −2πix`, `I(u) = n29_FI δ x u` (along `e^{−iδ}ℝ`, `0 < δ < π/2`),
`0 < a < 1`, `W² + W = e^{−2πia}`, `Im W > 0`, `w₀ = Log W = r₀ + iη₀`, `V = n51_gV a`,
the contour `γ = n51_gGam r₀ η₀` of v22 §2, and

  `M(x) = (1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}`,  `V″(w₀) = −(1 + 2W)/(1 + W)`.

* `n56_core`: the proof of v22 Theorem 13 (a) at real `x` (`N51.n51_gm_main_of` with the
  contour identity `N51.n51_grow_contour`) with all constants as hypotheses: given the constant
  `c` of (L1), `r`, `C₄`, `Φ₃` of the Taylor bound, `A ≥ |V″(w₀)|`, `ε` with `2ε ≤ η₀`,
  `2ε ≤ π − η₀`, and `|r₀| ≤ 1`, one `K` and one `x₁` serve for every `a`, `W` satisfying them;
* `n56_thm13_unif`: these hypotheses hold uniformly for `a ∈ [a₁, a₂] ⊂ (0, 1)`,
  `W = W(a) = N46.n46_W a` (`n53_l_unif`, `n56_u_C4`, `n56_u_L1`, `n56_u_taylor`,
  `n56_u_Bunif`): `|I((a−1)/b) − M(x)| ≤ K·x·|M(x)|` for all `a ∈ [a₁, a₂]`, `0 < x ≤ x₁`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N56

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N47 MockTheta.N49
  MockTheta.N51 MockTheta.N53 QSeries.Analytic

set_option maxHeartbeats 2000000 in
-- one long Laplace estimate with many local definitions (as `N51.n51_gm_main_of`)
/-- **Theorem 13 (a) of v22 at real `x` with constants given by hypotheses**: the error
constant `K` and the range `x ≤ x₁` depend only on `c, r, C₄, Φ₃, A, ε`. -/
theorem n56_core {c r C₄ Φ3 A ε : ℝ} (hc : 0 < c) (hr : 0 < r) (hC₄ : 0 ≤ C₄)
    (hΦ3 : 0 ≤ Φ3) (hA : 0 < A) (hεp : 0 < ε) :
    ∃ K x₁ : ℝ, 0 < x₁ ∧ ∀ (a : ℝ) (W A3 : ℂ), 0 < a → a < 1 →
      W ^ 2 + W = cexp (-(2 * π * I * a)) → 0 < W.im → 2 * ε ≤ arg W →
      2 * ε ≤ π - arg W → |Real.log ‖W‖| ≤ 1 →
      ‖(1 + 2 * W) / (1 + W)‖ ≤ A → ‖A3‖ ≤ Φ3 →
      (∀ s : ℝ, c * min (s ^ 2) |s| ≤
        (n51_gV a (n51_gGam (Real.log ‖W‖) (arg W) s) - n51_gV a (Complex.log W)).im) →
      (∀ s : ℝ, |s| ≤ r → ‖n51_gV a (Complex.log W - I * s) - n51_gV a (Complex.log W) -
        ((1 + 2 * W) / (1 + W)) / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4) →
      ∀ δ : ℝ, 0 < δ → δ < π / 2 → ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x ((a - 1) / z9_b x) - 1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV a (Complex.log W) / (-2 * π * I * x))‖ ≤
        K * x * ‖1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV a (Complex.log W) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨Cn, hCn, hnear⟩ := n51_g_E_near hεp
  set r' := min r ε
  have hr' : 0 < r' := lt_min hr hεp
  set CL := max (2 * Real.exp (63 * π)) Cn
  have hCL : 0 ≤ CL := le_max_of_le_right hCn.le
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_method_rel hc hr' hC₄ hΦ3 hCL hA
  refine ⟨2 * π * |K|, min (1 / 4) (T₀ / (2 * π)), lt_min (by norm_num) (by positivity),
    fun a W A3 ha0 ha1 hW hWi hε1 hε2 hr0 hA2A hA3 hL1 hTay δ hδ hδ2 x hx hx1 ↦ ?_⟩
  set r₀ := Real.log ‖W‖ with hr₀def
  set η₀ := arg W with hη₀def
  obtain ⟨hη0, hη1⟩ := n51_gW_arg hWi
  have hCont : ∀ x : ℝ, 0 < x → x ≤ 1 / 4 → n29_FI δ x ((a - 1) / z9_b x) =
      1 / (2 * π * z9_b x) * ∫ s : ℝ, n51_gE x ((a - 1) / z9_b x)
        (n51_gGam r₀ η₀ s) * n51_gDGam r₀ η₀ s := fun x hx _ ↦ by
    have h := (n51_grow_contour (c := a - 1) hx hδ hδ2 (by linarith) (by linarith)
      r₀ η₀ hη0 hη1).2
    push_cast at h
    exact h
  set A2 : ℂ := (1 + 2 * W) / (1 + W)
  have hA2 : A2 ≠ 0 := by
    have h1 : 1 + 2 * W ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    exact div_ne_zero h1 (n51_gW_one_ne hWi)
  have hx4 : x ≤ 1 / 4 := hx1.trans (min_le_left _ _)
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
  set V0 := n51_gV a (Complex.log W)
  have hlogW : Complex.log W = (r₀ : ℂ) + (η₀ : ℂ) * I := n51_gm_log_W
  -- the near-saddle piece
  have hC4 : ∀ s : ℝ, |s| ≤ r' → n51_gGam r₀ η₀ s = Complex.log W - I * s ∧
      n51_gDGam r₀ η₀ s = -I := by
    intro s hs
    have hs1 : |s| ≤ ε := hs.trans (min_le_right _ _)
    rw [abs_le] at hs1
    obtain ⟨e1, e2⟩ := n51_gm_gam_C4 (r₀ := r₀) (by linarith : η₀ - π < s) (by linarith)
    refine ⟨?_, e2⟩
    rw [e1, hlogW]; push_cast; ring
  have hVm : Measurable V := (n51_gm_meas_V a).comp (n51_gm_gam_cont r₀ η₀).measurable
  have hfm : AEStronglyMeasurable f :=
    (((n51_gm_E_gam_cont hx hx4 u hη0 hη1).aestronglyMeasurable).mul
      (n51_gm_dgam_meas r₀ η₀).aestronglyMeasurable).mul aestronglyMeasurable_const
  have hTay' : ∀ s : ℝ, |s| ≤ r' → ‖V s - V0 - A2 / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4 := by
    intro s hs
    simp only [hV, (hC4 s hs).1]
    exact hTay s (hs.trans (min_le_left _ _))
  have hL1' : ∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|) := by
    intro s
    rw [n51_gm_t_u hx, mul_I_re]
    have := hL1 s
    simp only [hV]
    linarith
  have hD1 : max 1 |r₀| ≤ 1 := max_le le_rfl hr0
  have hfb : ∀ s : ℝ, ‖f s‖ ≤ CL * Real.exp (CL * |s|) * ‖cexp (V s / t)‖ := by
    intro s
    have hE := n51_g_E_bound hx hx4 a (n51_gm_gam_region (r₀ := r₀) hη0 hη1 s)
    have hD := (n51_gm_dgam_norm r₀ η₀ s).trans hD1
    have hN := norm_nonneg (cexp (V s / t))
    have h1 : 1 ≤ Real.exp (CL * |s|) := Real.one_le_exp (by positivity)
    simp only [hf, norm_mul, Complex.norm_I, mul_one]
    calc ‖n51_gE x u (n51_gGam r₀ η₀ s)‖ * ‖n51_gDGam r₀ η₀ s‖ ≤
          (2 * Real.exp (63 * π) * ‖cexp (V s / t)‖) * 1 :=
          mul_le_mul hE hD (norm_nonneg _) (by positivity)
      _ = (2 * Real.exp (63 * π)) * ‖cexp (V s / t)‖ := by ring
      _ ≤ CL * ‖cexp (V s / t)‖ := by gcongr; exact le_max_left _ _
      _ ≤ CL * Real.exp (CL * |s|) * ‖cexp (V s / t)‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hN h1) hCL
  have hfl : ∀ s : ℝ, |s| ≤ r' → ‖f s - cexp (V s / t)‖ ≤ CL * ‖t‖ * ‖cexp (V s / t)‖ := by
    intro s hs
    obtain ⟨e1, e2⟩ := hC4 s hs
    have hs1 : |s| ≤ ε := hs.trans (min_le_right _ _)
    rw [abs_le] at hs1
    have him : |(Complex.log W - I * s).im| ≤ π - ε := by
      rw [show (Complex.log W - I * s).im = η₀ - s by simp [η₀, Complex.log_im], abs_le]
      constructor <;> linarith
    have := hnear x hx hx4 a _ him
    simp only [hf, hV, e1, e2, show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], mul_assoc,
      mul_one]
    rw [n51_gm_t_norm hx] at this
    rw [htn]
    have hCn' : Cn ≤ CL := le_max_right _ _
    have hE0 := norm_nonneg (cexp (n51_gV a (Complex.log W - I * s) / t))
    have hx2 : 0 ≤ 2 * π * x := by positivity
    have key : Cn * (2 * π * x) * ‖cexp (n51_gV a (Complex.log W - I * s) / t)‖ ≤
        CL * (2 * π * x * ‖cexp (n51_gV a (Complex.log W - I * s) / t)‖) := by
      have := mul_le_mul_of_nonneg_right hCn' (mul_nonneg hx2 hE0)
      linarith
    exact le_trans this key
  obtain ⟨-, hb⟩ := hK t ht htT V0 A2 A3 V f hA2 hA2A hA3 hVm hfm hTay' hL1' hfb hfl
  -- the contour identity
  have hI : n29_FI δ x u = 1 / (2 * π * z9_b x) * (-I) * ∫ s, f s := by
    rw [hCont x hx hx4]
    have : (fun s ↦ n51_gE x ((a - 1) / z9_b x) (n51_gGam r₀ η₀ s) * n51_gDGam r₀ η₀ s) =
        fun s ↦ (-I) * f s := by
      funext s; simp only [hf, u]; ring_nf; rw [I_sq]; ring
    rw [this, integral_const_mul]; ring
  set M0 := (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)
  have hM : (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
      cexp (n51_gV a (Complex.log W) / (-2 * π * I * x)) = M0 := by
    simp only [M0, A2, t, V0, neg_div]
  have e : ∀ X Y : ℂ, 1 / (2 * π * z9_b x) * (-I) * X * Y =
      (1 / (2 * π * z9_b x) * (-I)) * (X * Y) := fun X Y ↦ by ring
  rw [hI, e, hM, ← mul_sub, norm_mul, norm_mul (1 / (2 * π * z9_b x) * (-I))]
  set N := ‖1 / (2 * π * z9_b x) * (-I)‖
  have hN : 0 ≤ N := norm_nonneg _
  rw [htn] at hb
  have hK' : K * (2 * π * x) * ‖M0‖ ≤ 2 * π * |K| * x * ‖M0‖ := by
    have : 0 ≤ ‖M0‖ := norm_nonneg _
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * x) this)
      (sub_nonneg.2 (le_abs_self K))]
  calc N * ‖(∫ s, f s) - M0‖ ≤ N * (2 * π * |K| * x * ‖M0‖) :=
        mul_le_mul_of_nonneg_left (hb.trans hK') hN
    _ = _ := by ring

/-- `|(1 + 2W)/(1 + W)| ≤ 10` and `½ ≤ |W| ≤ 2` for `W = W(a)`. -/
lemma n56_W_bounds (a : ℝ) : 1 / 2 ≤ ‖n46_W a‖ ∧ ‖n46_W a‖ ≤ 2 ∧
    ‖(1 + 2 * n46_W a) / (1 + n46_W a)‖ ≤ 10 := by
  have h1 := n53_l_norm_W_ge a
  have h2 := n53_l_norm_W_le a
  refine ⟨h1, h2, ?_⟩
  have hm := n46_norm_W_mul a
  have hpos : 0 < ‖1 + n46_W a‖ := by
    rcases (norm_nonneg (1 + n46_W a)).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hm; norm_num at hm
  have h3 : 1 / 2 ≤ ‖1 + n46_W a‖ := by
    rw [le_iff_lt_or_eq] at h2
    have : ‖1 + n46_W a‖ = 1 / ‖n46_W a‖ := by
      field_simp; linarith
    rw [this]; rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith [n53_l_norm_W_le a]
  rw [norm_div, div_le_iff₀ hpos]
  have : ‖1 + 2 * n46_W a‖ ≤ 5 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_ofNat]; linarith
  linarith

/-- **v22 Theorem 13 (a) uniformly for `a ∈ [a₁, a₂] ⊂ (0, 1)`** at real `x`:
`|I((a−1)/b) − M(x)| ≤ K·x·|M(x)|` with one `K` and one `x₁` for all `a ∈ [a₁, a₂]` and all
`0 < δ < π/2`, `W = W(a)` the root of `W² + W = e^{−2πia}` with `Im W > 0`. -/
theorem n56_thm13_unif {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) :
    ∃ x₁ : ℝ, 0 < x₁ ∧ ∃ K : ℝ, ∀ a ∈ Icc a₁ a₂, ∀ δ : ℝ, 0 < δ → δ < π / 2 →
      ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x ((a - 1) / z9_b x) - 1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * n46_W a) / (1 + n46_W a))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV a (Complex.log (n46_W a)) / (-2 * π * I * x))‖ ≤
        K * x * ‖1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * n46_W a) / (1 + n46_W a))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV a (Complex.log (n46_W a)) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm, hmK⟩ := n53_l_unif h0 h1
  set R : ℝ := m / 4 with hRdef
  have hR : 0 < R := by positivity
  have hRK : ∀ a ∈ Icc a₁ a₂, R ≤ (π - arg (n46_W a)) / 2 := by
    intro a ha
    have ha0 : 0 < a := by linarith [ha.1]
    have ha1 : a < 1 := by linarith [ha.2]
    have hWi := n46_W_im_pos ha0 ha1
    have := n56_u_min_arg hWi (n56_W_bounds a).2.1
    have := min_le_right (arg (n46_W a)) (π - arg (n46_W a))
    have := hmK a ha
    simp only [R]; linarith
  obtain ⟨B, hB⟩ := n56_u_Bunif h0 h1 hRK
  set k : ℝ := m / 50 with hk
  have hk0 : 0 < k := by positivity
  set c : ℝ := min (min (k / 2) (k / 2 * (m / 2)))
    (min (min (2 * π * (1 - a₂)) (2 * π * a₁)) (k / 2 * (m / 2) ^ 2 / (2 * π + 2))) with hcdef
  have hc0 : 0 < c := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by nlinarith) (by positivity)) (by positivity))
  set Φ3 : ℝ := (2 * |B| / R ^ 4 * (R / 2) ^ 4 + 2 * |B| + 10 / 2 * (R / 2) ^ 2) / (R / 2) ^ 3
  obtain ⟨K, x₁, hx₁, hcore⟩ := n56_core (c := c) (r := R / 2) (C₄ := 2 * |B| / R ^ 4)
    (Φ3 := Φ3) (A := 10) (ε := m / 4) hc0 (by positivity) (by positivity) (by positivity)
    (by norm_num) (by positivity)
  refine ⟨x₁, hx₁, K, fun a ha δ hδ hδ2 x hx hxx ↦ ?_⟩
  have ha0 : 0 < a := by linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2]
  set W := n46_W a with hWdef
  have hW : W ^ 2 + W = cexp (-(2 * π * I * a)) := by
    rw [hWdef, n46_W_eq]; congr 1; ring
  have hWi : 0 < W.im := n46_W_im_pos ha0 ha1
  obtain ⟨hWl, hWu, hA2⟩ := n56_W_bounds a
  have hmW := hmK a ha
  have hmin := n56_u_min_arg hWi hWu
  have hmin1 := min_le_left (arg W) (π - arg W)
  have hmin2 := min_le_right (arg W) (π - arg W)
  have hlog : |Real.log ‖W‖| ≤ 1 := by
    have hW0 : 0 < ‖W‖ := by linarith
    have hl2 := Real.log_two_lt_d9
    rw [abs_le]; constructor
    · have : Real.log (1 / 2) ≤ Real.log ‖W‖ := Real.log_le_log (by norm_num) hWl
      rw [one_div, Real.log_inv] at this; linarith
    · have : Real.log ‖W‖ ≤ Real.log 2 := Real.log_le_log hW0 hWu
      linarith
  -- (L1)
  have hkle : k ≤ ‖W‖ / (1 + ‖W‖) ^ 2 * (2 * min (arg W) (π - arg W) / π ^ 2) :=
    le_trans (by simp only [k]; linarith) (n56_u_k_low hWi hWl hWu)
  have hC4 := n56_u_C4 ha0 ha1 hW hWi hkle
  have hμ : m / 2 ≤ min (arg W) (π - arg W) := by linarith
  have hL1 := n56_u_L1 ha0 ha1 hWi hk0 hC4 hc0
    ((min_le_left _ _).trans (min_le_left _ _))
    (((min_le_left _ _).trans (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    (((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans
      (by nlinarith [ha.2]))
    (((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))).trans
      (by nlinarith [ha.1]))
    (((min_le_right _ _).trans (min_le_right _ _)).trans (by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) hμ 2))
  -- Taylor
  obtain ⟨A3, hA3, hTay⟩ := n56_u_taylor ha0 ha1 hW hWi hR (hRK a ha) (hB a ha)
  have hA3' : ‖A3‖ ≤ Φ3 := by
    refine hA3.trans ?_
    simp only [Φ3]
    gcongr
  exact hcore a W A3 ha0 ha1 hW hWi (by linarith) (by linarith) hlog hA2 hA3' hL1 hTay δ hδ hδ2
    x hx hxx

end MockTheta.N56
