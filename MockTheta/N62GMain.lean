module

public import MockTheta.N62GContour
public import MockTheta.N51GrowThm
import Mathlib.Tactic

/-!
# v19 Theorem 6, growing half, at complex `x` in the sector `0 ≤ arg x ≤ 11°`

Assembly of v19 §5 at complex `x` (Laplace's method on the contour `Γ = Γ₁ ∪ Γ₂ ∪ Γ₃`):

* `n62_g_core`: for `Im x > 0`, `5·Im x ≤ Re x`, `arg x ≤ 60°`, and an amplitude `G` with
  `F_{A(x)/b} = G·F_{−1/(2b)}`: `I(A(x)/b) = M(x)·G(w₀)·(1 + O(x))`, `w₀ = 2πi/3`;
* `n62_g_half_M`: the main term at complex `x`, as in `n51_gm_half_M`;
* `n62_g_arg`: `0 ≤ arg x ≤ 11°` gives `5·Im x ≤ Re x`;
* `n62_g_thm6`: the growing half of v19 Theorem 6 for `0 ≤ arg x ≤ 11°`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N49 MockTheta.N51 MockTheta.N54
  QSeries.Analytic

/-- The factor `e^w`: `F_{(a + x)/b}(w) = e^w·F_{a/b}(w)`. -/
lemma n62_g_F_shift {x : ℂ} (hx : 0 < x.re) (a w : ℂ) :
    n54_s_F x ((a + x) / z9_b x) w = cexp w * n54_s_F x (a / z9_b x) w := by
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

/-- **Laplace's method on `Γ` at complex `x`** (v19 §5): for an amplitude `G` (continuous,
`|G(γ(s))| ≤ e^{|s|}`, a second-order Taylor bound at `w₀`, `G(w₀) ≠ 0`) with
`F_{A(x)/b} = G·F_{−1/(2b)}`, `I(A(x)/b) = M(x)·G(w₀)·(1 + O(x))` for `Im x > 0`,
`5·Im x ≤ Re x`, `arg x ≤ 60°`, where `M(x) = (1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}`. -/
theorem n62_g_core {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2 - π / 6) (A G : ℂ → ℂ) (g1 : ℂ)
    {L : ℝ} (hL : 0 ≤ L) (hGc : Continuous G) (hGb : ∀ s, ‖G (n62_g_gam s)‖ ≤ Real.exp |s|)
    (hGT : ∀ s : ℝ, |s| ≤ 1 → ‖G (Complex.log (cexp (2 * π * I / 3)) - I * s) -
      G (Complex.log (cexp (2 * π * I / 3))) - g1 * s‖ ≤ L * s ^ 2)
    (hG0 : G (Complex.log (cexp (2 * π * I / 3))) ≠ 0)
    (hFA : ∀ x : ℂ, 0 < x.re → ∀ w, n54_s_F x (A x / z9_b x) w =
      G w * n54_s_F x ((-1 / 2 : ℂ) / z9_b x) w) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 < x.im → 5 * x.im ≤ x.re →
      arg x ≤ π / 3 →
      ‖n29_FI δ x (A x / z9_b x) - 1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * cexp (2 * π * I / 3)) /
            (1 + cexp (2 * π * I / 3)))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV (1 / 2) (Complex.log (cexp (2 * π * I / 3))) / (-2 * π * I * x)) *
          G (Complex.log (cexp (2 * π * I / 3)))‖ ≤
        C * ‖x‖ * ‖1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * cexp (2 * π * I / 3)) /
            (1 + cexp (2 * π * I / 3)))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV (1 / 2) (Complex.log (cexp (2 * π * I / 3))) / (-2 * π * I * x)) *
          G (Complex.log (cexp (2 * π * I / 3)))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hW, hWi⟩ := n51_gm_half_W
  set W := cexp (2 * π * I / 3) with hWdef
  set w₀ := Complex.log W with hw₀
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨c, hc, hL1⟩ := n62_g_L1
  obtain ⟨r, hr, C₄, hC₄, A3, hTay⟩ := n51_g_taylor ha0 ha1 hW hWi
  obtain ⟨Cn, hCn, hnear⟩ := n62_g_near
  set r' := min (min r (π / 6)) 1
  have hr' : 0 < r' := lt_min (lt_min hr (by positivity)) one_pos
  have hr'r : r' ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hr'6 : r' ≤ π / 6 := (min_le_left _ _).trans (min_le_right _ _)
  have hr'1 : r' ≤ 1 := min_le_right _ _
  set A2 : ℂ := (1 + 2 * W) / (1 + W)
  have hA2 : A2 ≠ 0 := by
    have h1 : 1 + 2 * W ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    exact div_ne_zero h1 (n51_gW_one_ne hWi)
  have hA : 0 < ‖A2‖ := norm_pos_iff.2 hA2
  set g0 := G w₀
  have hg0 : 0 < ‖g0‖ := norm_pos_iff.2 hG0
  set E := Real.exp (63 * π + 1)
  set C2 := E + Cn * Real.exp 1 + 2 with hC2
  have hE0 : 0 < E := Real.exp_pos _
  have hC2p : 0 ≤ C2 := by positivity
  have hC2E : E ≤ C2 := by have := mul_pos hCn (Real.exp_pos 1); linarith
  have hC22 : 2 ≤ C2 := by have := mul_pos hCn (Real.exp_pos 1); linarith
  have hC2n : Cn * Real.exp 1 ≤ C2 := by linarith
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_amp_rel hc hr' hC₄ (norm_nonneg A3) hC2p hg0.le
    (norm_nonneg g1) hL hA hg0
  refine ⟨2 * π * |K|, min (1 / 4) (T₀ / (2 * π)), lt_min (by norm_num) (by positivity),
    fun x hx0 hx1 hxi h5 harg1 ↦ ?_⟩
  have hx4 : ‖x‖ ≤ 1 / 4 := hx1.trans (min_le_left _ _)
  have hxT : ‖x‖ ≤ T₀ / (2 * π) := hx1.trans (min_le_right _ _)
  have harg0 : 0 ≤ arg x := arg_nonneg_iff.2 hxi.le
  have harg : |arg x| ≤ π / 3 := by rw [abs_of_nonneg harg0]; exact harg1
  have hcone := n54_s_cone hx0 harg0 harg1
  have hxr := n49_re_pos hx0 hcone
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
  set F := n54_s_F x ((-1 / 2 : ℂ) / z9_b x) with hF
  set FA := n54_s_F x (A x / z9_b x) with hFA'
  set f : ℝ → ℂ := fun s ↦ F (n62_g_gam s) * n62_g_dgam s * I with hf
  set g : ℝ → ℂ := fun s ↦ G (n62_g_gam s) with hg
  set f2 : ℝ → ℂ := fun s ↦ FA (n62_g_gam s) * n62_g_dgam s * I with hf2
  set V : ℝ → ℂ := fun s ↦ n51_gV (1 / 2) (n62_g_gam s) with hV
  set V0 := n51_gV (1 / 2) w₀
  have hf2e : ∀ s, f2 s = g s * f s := fun s ↦ by
    simp only [hf2, hg, hf, hFA', hF, hFA x hxr]; ring
  have hFc : Continuous (fun s ↦ F (n62_g_gam s)) := by
    rw [continuous_iff_continuousAt]
    intro s
    exact ((n62_g_F_diff hxr _ (by linarith [n62_g_gam_im s])).continuousAt).comp
      n62_g_gam_cont.continuousAt
  have hfm : AEStronglyMeasurable f :=
    ((hFc.aestronglyMeasurable).mul n62_g_dgam_meas.aestronglyMeasurable).mul
      aestronglyMeasurable_const
  have hgm : Measurable g := (hGc.comp n62_g_gam_cont).measurable
  have hf2m : AEStronglyMeasurable f2 := by
    have : f2 = fun s ↦ g s * f s := funext hf2e
    rw [this]; exact hgm.aestronglyMeasurable.mul hfm
  have hVm : Measurable V := (n51_gm_meas_V (1 / 2)).comp n62_g_gam_cont.measurable
  have hnr : ∀ s : ℝ, |s| ≤ r' → n62_g_gam s = w₀ - I * s ∧ n62_g_dgam s = -I :=
    fun s hs ↦ n62_g_gam_near (hs.trans hr'6)
  have hTay' : ∀ s : ℝ, |s| ≤ r' → ‖V s - V0 - A2 / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4 := by
    intro s hs
    simp only [hV, (hnr s hs).1]
    exact hTay s (hs.trans hr'r)
  have hL1' : ∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|) :=
    fun s ↦ hL1 x hx0 hxi.le h5 s
  have hfb : ∀ s : ℝ, ‖f s‖ ≤ E * Real.exp |s| * ‖cexp (V s / t)‖ := by
    intro s
    simp only [hf, norm_mul, Complex.norm_I, mul_one, n62_g_dgam_norm]
    exact n62_g_bound hx0 hx4 harg0 harg1 s
  have hgb : ∀ s, ‖g s‖ ≤ C2 * Real.exp (C2 * |s|) := fun s ↦ by
    refine (hGb s).trans ?_
    have h1 : Real.exp |s| ≤ Real.exp (C2 * |s|) :=
      Real.exp_le_exp.2 (by nlinarith [abs_nonneg s])
    nlinarith [Real.exp_pos (C2 * |s|)]
  have hgT : ∀ s : ℝ, |s| ≤ r' → ‖g s - g0 - g1 * s‖ ≤ L * s ^ 2 := by
    intro s hs
    simp only [hg, (hnr s hs).1]
    exact hGT s (hs.trans hr'1)
  have hf2b : ∀ s, ‖f2 s‖ ≤ C2 * Real.exp (C2 * |s|) * ‖cexp (V s / t)‖ := fun s ↦ by
    rw [hf2e, norm_mul]
    have hN := norm_nonneg (cexp (V s / t))
    calc ‖g s‖ * ‖f s‖ ≤ Real.exp |s| * (E * Real.exp |s| * ‖cexp (V s / t)‖) :=
          mul_le_mul (hGb s) (hfb s) (norm_nonneg _) (by positivity)
      _ = E * Real.exp (2 * |s|) * ‖cexp (V s / t)‖ := by
          rw [two_mul, Real.exp_add]; ring
      _ ≤ C2 * Real.exp (C2 * |s|) * ‖cexp (V s / t)‖ := by
          have h2 : Real.exp (2 * |s|) ≤ Real.exp (C2 * |s|) :=
            Real.exp_le_exp.2 (by nlinarith [abs_nonneg s])
          gcongr
  have hf2l : ∀ s : ℝ, |s| ≤ r' →
      ‖f2 s - cexp (V s / t) * g s‖ ≤ C2 * ‖t‖ * ‖cexp (V s / t)‖ := fun s hs ↦ by
    obtain ⟨e1, e2⟩ := hnr s hs
    have hgs : ‖g s‖ ≤ Real.exp 1 := by
      refine (hGb s).trans (Real.exp_le_exp.2 (hs.trans hr'1))
    have hfs : f s = F (n62_g_gam s) := by
      simp only [hf, e2]; rw [mul_assoc, neg_mul, I_mul_I, neg_neg, mul_one]
    have hn := hnear x hx0 hx4 hcone s (hs.trans hr'6)
    rw [hf2e, show g s * f s - cexp (V s / t) * g s = g s * (f s - cexp (V s / t)) by ring,
      norm_mul, hfs]
    have hN := norm_nonneg (cexp (V s / t))
    have htN := norm_nonneg t
    calc ‖g s‖ * ‖F (n62_g_gam s) - cexp (V s / t)‖ ≤
          Real.exp 1 * (Cn * ‖t‖ * ‖cexp (V s / t)‖) :=
          mul_le_mul hgs hn (norm_nonneg _) (Real.exp_pos _).le
      _ = (Cn * Real.exp 1) * ‖t‖ * ‖cexp (V s / t)‖ := by ring
      _ ≤ C2 * ‖t‖ * ‖cexp (V s / t)‖ := by gcongr
  obtain ⟨hf2i, hb⟩ := hK t ht htT V0 A2 A3 g0 g1 V f2 g hA2 le_rfl le_rfl le_rfl le_rfl
    le_rfl hVm hgm hf2m hTay' hL1' hgT hgb hf2b hf2l
  -- the contour identity
  have h3 : IntegrableOn (fun r : ℝ ↦ FA (0 + r * 1) * 1) (Ioi 0) := by
    have hi : Integrable (fun r : ℝ ↦ f2 (r + 2 * π / 3) * (-I)) :=
      (hf2i.comp_add_right (2 * π / 3)).mul_const _
    refine hi.integrableOn.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hr0 : (0 : ℝ) < r := hr
    obtain ⟨e1, e2⟩ := n62_g_gam_G3 (s := r + 2 * π / 3) (by linarith)
    simp only [hf2, e1, e2]
    rw [show r + 2 * π / 3 - 2 * π / 3 = r by ring]
    ring_nf; rw [I_sq]; ring
  have hI : n29_FI δ x (A x / z9_b x) = 1 / (2 * π * z9_b x) * (-I) * ∫ s, f2 s := by
    rw [n62_g_contour hx0 hx4 harg hxi h5 (A x) hδ hδ' h3]
    have : (fun s ↦ n54_s_F x (A x / z9_b x) (n62_g_gam s) * n62_g_dgam s) =
        fun s ↦ (-I) * f2 s := by
      funext s; simp only [hf2, hFA']; ring_nf; rw [I_sq]; ring
    rw [this, integral_const_mul]; ring
  set M0 := (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t) * g0
  have hM : (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
      cexp (n51_gV (1 / 2) w₀ / (-2 * π * I * x)) * g0 = M0 := by
    simp only [M0, A2, t, V0, neg_div]
  have e : ∀ X Y Z : ℂ, 1 / (2 * π * z9_b x) * (-I) * X * Y * Z =
      (1 / (2 * π * z9_b x) * (-I)) * (X * Y * Z) := fun X Y Z ↦ by ring
  rw [hI, e, hM, ← mul_sub, norm_mul, norm_mul (1 / (2 * π * z9_b x) * (-I))]
  set N := ‖1 / (2 * π * z9_b x) * (-I)‖
  have hN : 0 ≤ N := norm_nonneg _
  rw [htn] at hb
  have hK' : K * (2 * π * ‖x‖) * ‖M0‖ ≤ 2 * π * |K| * ‖x‖ * ‖M0‖ := by
    have : 0 ≤ ‖M0‖ := norm_nonneg _
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * ‖x‖) this)
      (sub_nonneg.2 (le_abs_self K))]
  calc N * ‖(∫ s, f2 s) - M0‖ ≤ N * (2 * π * |K| * ‖x‖ * ‖M0‖) :=
        mul_le_mul_of_nonneg_left (hb.trans hK') hN
    _ = _ := by ring

/-- `b = √|x|·e^{i·arg x/2}`. -/
lemma n62_g_b_polar {x : ℂ} (hx : x ≠ 0) :
    z9_b x = (Real.sqrt ‖x‖ : ℂ) * cexp ((arg x / 2 : ℝ) * I) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [z9_b, sqrt_eq_exp hx, n51_gm_log_W, Real.sqrt_eq_rpow, ofReal_cpow hn.le,
    cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← Complex.exp_add, ofReal_log hn.le]
  congr 1
  push_cast; ring

/-- **The main term at complex `x`** (`|arg x| < π/2`): `(1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2} =
(t/2π)^{1/2}·3^{−1/4}·e^{−iπ/12}·b^{−1}`. -/
lemma n62_g_half_M {x : ℂ} (hx : x ≠ 0) (h1 : -(π / 2) < arg x) (h2 : arg x < π / 2) :
    1 / (2 * π * z9_b x) * (-I) * (2 * π * (-2 * π * I * x) /
      (-(1 + 2 * cexp (2 * π * I / 3)) / (1 + cexp (2 * π * I / 3)))) ^ (1 / 2 : ℂ) =
    (-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
      cexp (-(π * I / 12)) * (1 / z9_b x) := by
  have hpi := Real.pi_pos
  set R := ‖x‖ with hRdef
  set θ := arg x with hθ
  have hR : 0 < R := norm_pos_iff.2 hx
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h3s : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hxp : x = (R : ℂ) * cexp (θ * I) := (norm_mul_exp_arg_mul_I x).symm
  have hb := n62_g_b_polar hx
  rw [← hRdef, ← hθ] at hb
  have hsR : (Real.sqrt R : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hR).ne'
  -- the two radicands in polar form
  have e1 : 2 * π * (-2 * π * I * x) /
      (-(1 + 2 * cexp (2 * π * I / 3)) / (1 + cexp (2 * π * I / 3))) =
      ((4 * π ^ 2 * R / Real.sqrt 3 : ℝ) : ℂ) * cexp ((π / 3 + θ : ℝ) * I) := by
    have e1R : 2 * π * (-2 * π * I * (R : ℂ)) /
        (-(1 + 2 * cexp (2 * π * I / 3)) / (1 + cexp (2 * π * I / 3))) =
        ((4 * π ^ 2 * R / Real.sqrt 3 : ℝ) : ℂ) * cexp ((π / 3 : ℝ) * I) := by
      rw [n51_gm_half_W_eq, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      have hd : (1 + 2 * (-1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I)) =
          (Real.sqrt 3 : ℂ) * I := by
        push_cast; ring
      rw [hd]
      have hW1 : (1 + (-1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I)) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; norm_num at this
      have h3c : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
      field_simp
      push_cast
      have h33 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast h3s
      field_simp
      ring
    have ex : cexp (((π / 3 + θ : ℝ) : ℂ) * I) = cexp ((π / 3 : ℝ) * I) * cexp (θ * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [ex, hxp, ← mul_assoc _ (cexp _), ← e1R]
    ring
  have e2 : -2 * π * I * x / (2 * π) = (R : ℂ) * cexp ((θ - π / 2 : ℝ) * I) := by
    have ex : cexp (((θ - π / 2 : ℝ) : ℂ) * I) = cexp (θ * I) * (-I) := by
      rw [show (((θ - π / 2 : ℝ) : ℂ) * I) = θ * I + ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_add, Complex.exp_mul_I (((-(π / 2) : ℝ) : ℂ)), ← ofReal_cos, ← ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      push_cast; ring
    rw [ex, hxp]; field_simp
  rw [e1, e2, n51_gm_sqrt_polar (by positivity) (by linarith) (by linarith),
    n51_gm_sqrt_polar hR (by linarith) (by linarith), hb]
  have hRs : Real.sqrt (4 * π ^ 2 * R / Real.sqrt 3) =
      2 * π * Real.sqrt R * (3 : ℝ) ^ (-(1 / 4) : ℝ) := by
    rw [Real.sqrt_div' _ h3.le, n51_gm_sqrt3, Real.sqrt_mul' _ hR.le,
      Real.sqrt_mul' _ (by positivity), Real.sqrt_sq hpi.le, Real.rpow_neg (by norm_num)]
    norm_num
    ring
  rw [hRs]
  have hI : -I = cexp ((-(π / 2) : ℝ) * I) := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring
  set e := cexp ((θ / 2 : ℝ) * I) with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have ea : cexp (((π / 3 + θ) / 2 : ℝ) * I) = e * cexp ((π / 6 : ℝ) * I) := by
    rw [he, ← Complex.exp_add]; congr 1; push_cast; ring
  have eb : cexp (((θ - π / 2) / 2 : ℝ) * I) = e * cexp ((-(π / 4) : ℝ) * I) := by
    rw [he, ← Complex.exp_add]; congr 1; push_cast; ring
  have hexp : -I * cexp ((π / 6 : ℝ) * I) =
      cexp ((-(π / 4) : ℝ) * I) * cexp (-(π * I / 12)) := by
    rw [hI, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [ea, eb]
  have hcast : ((2 * π * Real.sqrt R * (3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) =
      2 * π * (Real.sqrt R : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) := by push_cast; ring
  rw [hcast]
  generalize cexp ((π / 6 : ℝ) * I) = P at hexp ⊢
  generalize cexp ((-(π / 4) : ℝ) * I) = P4 at hexp ⊢
  generalize cexp (-(π * I / 12)) = P12 at hexp ⊢
  field_simp
  linear_combination hexp

/-- `0 ≤ arg x ≤ 11°` gives `5·Im x ≤ Re x`. -/
lemma n62_g_arg {x : ℂ} (hx : x ≠ 0) (h0 : 0 ≤ arg x) (h1 : arg x ≤ 11 * π / 180) :
    5 * x.im ≤ x.re := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hpi := Real.pi_lt_d2
  have hs := Real.sin_le h0
  have hc := Real.one_sub_sq_div_two_le_cos (x := arg x)
  rw [Complex.sin_arg, div_le_iff₀ hn] at hs
  rw [Complex.cos_arg hx, le_div_iff₀ hn] at hc
  have ha : arg x ≤ 0.193 := by linarith
  have h2 : arg x ^ 2 ≤ 0.193 ^ 2 := pow_le_pow_left₀ h0 ha 2
  nlinarith [mul_le_mul_of_nonneg_right ha hn.le, mul_le_mul_of_nonneg_right h2 hn.le]

/-- **The growing half of v19 Theorem 6 at complex `x`**, `0 ≤ arg x ≤ 11°` (`a = ½`,
`W = e^{2πi/3}`, `b = √x`, `t = −2πix`, `I(u) = n29_FI δ x u`):
`I(−1/(2b)) = (t/2π)^{1/2}·3^{−1/4}·e^{−iπ/12}·b^{−1}·exp((−5π²/12 − i·Cl₂(π/3))/t)·(1 + O(x))`
and `I(b − 1/(2b)) = e^{2πi/3}·(the same)·(1 + O(x))`, principal roots, uniformly as `x → 0`.

Scope: the setting is that of `N51.n51_grow_thm6` (real `x`), now for complex `x ≠ 0` with
`|x| ≤ x₁` and `0 ≤ arg x ≤ 11π/180`, the error written as `C·|x|·|M(x)|`. The direction `δ` of
the state integral is fixed with `0 < δ < π/3` (admissible for the whole sector, as in
`N54.n54_s_thm7`), and the condition `arg x ≤ 11°` is used only through `5·Im x ≤ Re x`.
Not formalised here: the normalised form `𝓑₃, 𝓑₄` of v19 Theorem 6 (the statement is for the
state integrals themselves) and the decaying half (`N54.n54_s_thm7`, v26 Theorem 7′).
The real case is `n51_grow_thm6`; for `Im x > 0` the integral is moved onto `Γ` of v19 §5
(`n62_g_contour`) and Laplace's method is applied (`n62_g_core`), with the heights compared
with the corners `iπ` and `0` of `Γ₂` on `Γ₁` and `Γ₃` (`n62_g_height`). -/
theorem n62_g_thm6 {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2 - π / 6) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x → arg x ≤ 11 * π / 180 →
      ‖n29_FI δ x (-1 / (2 * z9_b x)) -
          (-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
            cexp (-(π * I / 12)) * (1 / z9_b x) *
            cexp ((-(5 * (π : ℂ) ^ 2 / 12) - I * (Cl2 (π / 3) : ℂ)) / (-2 * π * I * x))‖ ≤
        C * ‖x‖ * ‖(-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
            cexp (-(π * I / 12)) * (1 / z9_b x) *
            cexp ((-(5 * (π : ℂ) ^ 2 / 12) - I * (Cl2 (π / 3) : ℂ)) / (-2 * π * I * x))‖ ∧
      ‖n29_FI δ x (z9_b x - 1 / (2 * z9_b x)) - cexp (2 * π * I / 3) *
          ((-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
            cexp (-(π * I / 12)) * (1 / z9_b x) *
            cexp ((-(5 * (π : ℂ) ^ 2 / 12) - I * (Cl2 (π / 3) : ℂ)) / (-2 * π * I * x)))‖ ≤
        C * ‖x‖ * ‖cexp (2 * π * I / 3) *
          ((-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
            cexp (-(π * I / 12)) * (1 / z9_b x) *
            cexp ((-(5 * (π : ℂ) ^ 2 / 12) - I * (Cl2 (π / 3) : ℂ)) / (-2 * π * I * x)))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hW, hWi⟩ := n51_gm_half_W
  have hW0 : cexp (2 * π * I / 3) ≠ 0 := Complex.exp_ne_zero _
  have hWn : ‖cexp (2 * π * I / 3)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  -- `G = 1`
  obtain ⟨C₁, x₁, hx₁, h1⟩ := n62_g_core hδ hδ2 (fun _ ↦ -1 / 2) (fun _ ↦ 1) 0 le_rfl
    continuous_const (fun s ↦ by simp) (fun s _ ↦ by simp) one_ne_zero
    (fun x _ w ↦ by rw [one_mul])
  -- `G = e^w`
  obtain ⟨C₂, x₂, hx₂, h2⟩ := n62_g_core hδ hδ2 (fun x ↦ -1 / 2 + x) cexp
    (-I * cexp (2 * π * I / 3)) (norm_nonneg (cexp (2 * π * I / 3))) Complex.continuous_exp
    (fun s ↦ by rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (n62_g_gam_re s))
    (fun s hs ↦ by
      have e : cexp (Complex.log (cexp (2 * π * I / 3)) - I * s) -
          cexp (Complex.log (cexp (2 * π * I / 3))) - (-I * cexp (2 * π * I / 3)) * s =
          cexp (2 * π * I / 3) * (cexp (-I * s) - 1 - (-I * s)) := by
        rw [sub_eq_add_neg (Complex.log _), Complex.exp_add, Complex.exp_log hW0]
        ring_nf
      have hz : ‖-I * (s : ℂ)‖ ≤ 1 := by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact hs
      rw [e, norm_mul]
      refine mul_le_mul_of_nonneg_left ((Complex.norm_exp_sub_one_sub_id_le hz).trans
        (le_of_eq ?_)) (norm_nonneg _)
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        sq_abs])
    (by rw [Complex.exp_log hW0]; exact hW0)
    (fun x hx w ↦ n62_g_F_shift hx _ w)
  -- the real case
  obtain ⟨C₃, x₃, hx₃, h3⟩ := n51_grow_thm6 hδ (by linarith)
  refine ⟨max (max C₁ C₂) C₃, min (min x₁ x₂) x₃, lt_min (lt_min hx₁ hx₂) hx₃,
    fun x hx0 hxx harg0 harg1 ↦ ?_⟩
  have hxx1 : ‖x‖ ≤ x₁ := hxx.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxx2 : ‖x‖ ≤ x₂ := hxx.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hxx3 : ‖x‖ ≤ x₃ := hxx.trans (min_le_right _ _)
  have hC1 : C₁ ≤ max (max C₁ C₂) C₃ := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : C₂ ≤ max (max C₁ C₂) C₃ := (le_max_right _ _).trans (le_max_left _ _)
  have hC3 : C₃ ≤ max (max C₁ C₂) C₃ := le_max_right _ _
  have h5 := n62_g_arg hx0 harg0 harg1
  have harg3 : arg x ≤ π / 3 := by linarith
  have hcone := n54_s_cone hx0 harg0 harg3
  have hxr := n49_re_pos hx0 hcone
  have hb := n29_b_ne hxr
  have hb2 := n29_b_sq hxr
  set G := (-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
    cexp (-(π * I / 12)) * (1 / z9_b x) *
    cexp ((-(5 * (π : ℂ) ^ 2 / 12) - I * (Cl2 (π / 3) : ℂ)) / (-2 * π * I * x)) with hG
  rcases (arg_nonneg_iff.1 harg0).lt_or_eq with hxi | hxi
  · have hM := n62_g_half_M hx0 (by linarith) (by linarith)
    have hV := n51_gm_half_V
    have hxG : 0 ≤ ‖x‖ * ‖G‖ := by positivity
    constructor
    · have h := h1 x hx0 hxx1 hxi h5 harg3
      have e1 : (-1 / 2 : ℂ) / z9_b x = -1 / (2 * z9_b x) := by rw [div_div]
      rw [e1, hM, hV, mul_one] at h
      refine h.trans ?_
      rw [mul_assoc C₁, mul_assoc (max (max C₁ C₂) C₃)]
      exact mul_le_mul_of_nonneg_right hC1 hxG
    · have h := h2 x hx0 hxx2 hxi h5 harg3
      have e1 : (-1 / 2 + x) / z9_b x = z9_b x - 1 / (2 * z9_b x) := by
        generalize z9_b x = b at hb hb2 ⊢
        rw [← hb2]; field_simp; ring
      rw [e1, hM, hV, Complex.exp_log hW0] at h
      have e2 : (-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
          cexp (-(π * I / 12)) * (1 / z9_b x) *
          cexp ((-(5 * (π : ℂ) ^ 2 / 12) - I * (Cl2 (π / 3) : ℂ)) / (-2 * π * I * x)) *
          cexp (2 * π * I / 3) = cexp (2 * π * I / 3) * G := by rw [hG]; ring
      rw [e2] at h
      refine h.trans ?_
      have hxG2 : 0 ≤ ‖x‖ * ‖cexp (2 * π * I / 3) * G‖ := by positivity
      rw [mul_assoc C₂, mul_assoc (max (max C₁ C₂) C₃)]
      exact mul_le_mul_of_nonneg_right hC2 hxG2
  · obtain ⟨r, rfl⟩ : ∃ r : ℝ, x = r := ⟨x.re, Complex.ext (by simp) (by simp [hxi.symm])⟩
    rw [ofReal_re] at hxr
    have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hxr.le]
    rw [hn] at hxx3 ⊢
    obtain ⟨h3a, h3b⟩ := h3 r hxr hxx3
    constructor
    · refine h3a.trans ?_
      gcongr
    · refine h3b.trans ?_
      gcongr

end MockTheta.N62
