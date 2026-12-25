module

public import MockTheta.N39Phi
public import MockTheta.N39Adm
public import MockTheta.N34ELemma
import Mathlib.Tactic

/-!
# `J_k` on the whole cut plane: holomorphy in `(x, c₀, v)`

For a line `L = e^{−iδ}(ih₀ + ℝ)`, `y = y₀ + r·e^{−iδ}` (`y₀ = n33_m_y0 δ h₀`):
`n39_J δ h₀ x c₀ v = ∫_L e^{−πiy² + 2πvy}·(1/Φ_b(y))/(1 + e^{2πy/b}/w̃) dy`, `w̃ = e^{2πic₀/x}`,
with `1/Φ_b = n34_e_iPhi` on the cut plane.

* `n39_J_diff`: holomorphic in `((x, c₀), v)` on `{x ∈ ℂ \ (−∞, 0], L admissible for k} × ℂ`
  (the bounds of Lemma E′, `n34_lemmaE`, on a compact neighbourhood, and
  `differentiableOn_integral_gaussLine`);
* `n39_J_upper`: for `Im x > 0` it is `n33_m_Jup` (product formula);
* `n39_J_lower`: for `Im x < 0` it is `n28_Jline x w̃` (product at the modulus `1/x`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N39

open MockTheta.Z9 MockTheta.N21 MockTheta.N28 MockTheta.N29 MockTheta.N33 MockTheta.N34
  QSeries.Analytic

/-- The non-Gaussian part `(1/Φ_b(y))/(1 + e^{2πy/b}/w̃)·e^{−iδ}` of the integrand at
`y = y₀ + r·e^{−iδ}`, `p = (x, c₀)`. -/
def n39_A (δ h₀ : ℝ) (p : ℂ × ℂ) (r : ℝ) : ℂ :=
  n34_e_iPhi p.1 (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) *
    n33_m_ker p.1 p.2 (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) * cexp (-(δ * I))

/-- The kernel integral `J(v)` along `e^{−iδ}(ih₀ + ℝ)` on the cut plane. -/
def n39_J (δ h₀ : ℝ) (x c₀ v : ℂ) : ℂ :=
  ∫ r : ℝ, cexp (-(π * I * (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) ^ 2) +
    2 * π * v * (n33_m_y0 δ h₀ + r * cexp (-(δ * I)))) * n39_A δ h₀ (x, c₀) r

/-- `‖f‖ ≤ C·e^{π‖y₀‖²}·e^{2π‖y₀‖|s|}` from the two bounds of Lemma E′ at the point
`y = y₀ + s·e^{−iδ}`: `‖f‖ ≤ C` for `s ≤ 0` and `‖e^{πiy²}f‖ ≤ C` for `s ≥ 0`. -/
lemma n39_exp_le {f y₀ : ℂ} {δ C s : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2)
    (h1 : s ≤ 0 → ‖f‖ ≤ C)
    (h2 : 0 ≤ s → ‖cexp (π * I * (y₀ + s * cexp (-(δ * I))) ^ 2) * f‖ ≤ C) :
    ‖f‖ ≤ C * Real.exp (π * ‖y₀‖ ^ 2) * Real.exp (2 * π * ‖y₀‖ * |s|) := by
  have hpi := Real.pi_pos
  set y := y₀ + s * cexp (-(δ * I))
  have hE : 1 ≤ Real.exp (π * ‖y₀‖ ^ 2) * Real.exp (2 * π * ‖y₀‖ * |s|) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by positivity)
  rcases le_or_gt s 0 with hs | hs
  · have hC : 0 ≤ C := (norm_nonneg _).trans (h1 hs)
    calc _ ≤ C := h1 hs
      _ ≤ C * (Real.exp (π * ‖y₀‖ ^ 2) * Real.exp (2 * π * ‖y₀‖ * |s|)) :=
          le_mul_of_one_le_right hC hE
      _ = _ := by ring
  · have h := h2 hs.le
    have hC : 0 ≤ C := (norm_nonneg _).trans h
    have e1 : f = cexp (-(π * I * y ^ 2)) * (cexp (π * I * y ^ 2) * f) := by
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    have hG : ‖cexp (-(π * I * y ^ 2))‖ ≤
        Real.exp (π * ‖y₀‖ ^ 2) * Real.exp (2 * π * ‖y₀‖ * |s|) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have h3 : (-(π * I * y ^ 2)).re = π * (y ^ 2).im := by
        simp only [neg_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
      rw [h3]
      have h4 := gaussLine_im_sq_le y₀ δ s
      have h5 : 0 ≤ Real.sin (2 * δ) * s ^ 2 :=
        mul_nonneg (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le (sq_nonneg _)
      nlinarith
    rw [e1, norm_mul]
    calc _ ≤ (Real.exp (π * ‖y₀‖ ^ 2) * Real.exp (2 * π * ‖y₀‖ * |s|)) * C :=
          mul_le_mul hG h (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- The kernel `p ↦ n33_m_ker p.1 p.2 y` is holomorphic at `p`, `p.1` in the cut plane, off the
kernel poles. -/
lemma n39_ker_diff {p : ℂ × ℂ} (h1 : p.1 ∈ slitPlane) {y : ℂ}
    (hne : 1 + cexp (2 * π * y / z9_b p.1) / cexp (2 * π * I * p.2 / p.1) ≠ 0) :
    DifferentiableAt ℂ (fun p' : ℂ × ℂ ↦ n33_m_ker p'.1 p'.2 y) p := by
  have hb := n33_b_ne h1
  have hx0 := slitPlane_ne_zero h1
  have hbd : DifferentiableAt ℂ (fun p' : ℂ × ℂ ↦ z9_b p'.1) p :=
    (n33_differentiableAt_b h1).comp p differentiableAt_fst
  have hE1 : DifferentiableAt ℂ (fun p' : ℂ × ℂ ↦ cexp (2 * π * y / z9_b p'.1)) p := by
    simp only [div_eq_mul_inv]
    exact ((differentiableAt_const _).mul (hbd.inv hb)).cexp
  have hE2 : DifferentiableAt ℂ (fun p' : ℂ × ℂ ↦ cexp (2 * π * I * p'.2 / p'.1)) p := by
    simp only [div_eq_mul_inv]
    exact (((differentiableAt_const _).mul differentiableAt_snd).mul
      ((differentiableAt_fst (p := p)).inv hx0)).cexp
  have hden : DifferentiableAt ℂ (fun p' : ℂ × ℂ ↦ 1 + cexp (2 * π * y / z9_b p'.1) /
      cexp (2 * π * I * p'.2 / p'.1)) p :=
    ((differentiableAt_const (1 : ℂ)).add (hE1.mul (hE2.inv (Complex.exp_ne_zero _))))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ congrArg (1 + ·)
        (div_eq_mul_inv _ _))
  unfold n33_m_ker
  exact hden.inv hne

theorem n39_J_diff (k : ℤ) (δ h₀ : ℝ) :
    DifferentiableOn ℂ (fun q : (ℂ × ℂ) × ℂ ↦ n39_J δ h₀ q.1.1 q.1.2 q.2)
      ({p : ℂ × ℂ | p.1 ∈ slitPlane ∧ n34_l_adm p.1 p.2 k δ h₀} ×ˢ univ) := by
  set D := {p : ℂ × ℂ | p.1 ∈ slitPlane ∧ n34_l_adm p.1 p.2 k δ h₀} with hD
  have hDo : IsOpen D := n39_dom_open k δ h₀
  rintro ⟨p₀, v₀⟩ ⟨hp₀, -⟩
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hDo p₀ hp₀
  set B := closedBall p₀ (ε / 2)
  have hBD : B ⊆ D := (closedBall_subset_ball (by linarith)).trans hεD
  have hVB : ball p₀ (ε / 2) ⊆ B := ball_subset_closedBall
  have hBc : IsCompact B := isCompact_closedBall _ _
  set y₀ := n33_m_y0 δ h₀
  set e := cexp (-(δ * I))
  have hδ : 0 < δ := hp₀.2.1
  have hδ2 : δ < π / 2 := by
    have := hp₀.2.2.1; linarith [abs_nonneg (arg (z9_b p₀.1))]
  set 𝒦 := (fun p : ℂ × ℂ ↦ (p.1, δ, y₀)) '' B
  set W := (fun p : ℂ × ℂ ↦ ((p.1, δ, y₀), cexp (2 * π * I * p.2 / p.1))) '' B
  have h𝒦 : IsCompact 𝒦 := hBc.image (by fun_prop)
  have hW : IsCompact W := by
    refine hBc.image_of_continuousOn fun p hp ↦ ContinuousAt.continuousWithinAt ?_
    have hx0 := slitPlane_ne_zero (hBD hp).1
    fun_prop (disch := exact hx0)
  have hadm : ∀ t ∈ 𝒦, t.1 ∈ slitPlane ∧ 0 < t.2.1 ∧ t.2.1 < π / 2 - |arg (z9_b t.1)| ∧
      ∀ s : ℝ, n29_good t.1 (t.2.2 + s * cexp (-(t.2.1 * I))) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := hBD hp
    exact ⟨h1, h2.1, h2.2.1, n39_line_good h1 h2⟩
  have hW𝒦 : ∀ p ∈ W, p.1 ∈ 𝒦 := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  have hw : ∀ p ∈ W, p.2 ≠ 0 ∧ ∀ s : ℝ,
      1 + cexp (2 * π * (p.1.2.2 + s * cexp (-(p.1.2.1 * I))) / z9_b p.1.1) / p.2 ≠ 0 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := hBD hp
    exact ⟨Complex.exp_ne_zero _, n39_ker_ne h1 h2⟩
  obtain ⟨C, hC, hbd, hker⟩ := n34_lemmaE h𝒦 hadm hW hW𝒦 hw
  have hd := differentiableOn_integral_gaussLine (E := ℂ × ℂ) (A := n39_A δ h₀) (y₀ := y₀)
    isOpen_ball (V := ball p₀ (ε / 2))
    (C := C * Real.exp (π * ‖y₀‖ ^ 2) * C) (K := 2 * π * ‖y₀‖) hδ hδ2 ?_ ?_ ?_
  · have hn : ball p₀ (ε / 2) ×ˢ (univ : Set ℂ) ∈ 𝓝 (p₀, v₀) :=
      (isOpen_ball.prod isOpen_univ).mem_nhds ⟨mem_ball_self (by linarith), mem_univ v₀⟩
    exact (hd.differentiableAt hn).differentiableWithinAt
  · intro p hp
    obtain ⟨h1, h2⟩ := hBD (hVB hp)
    refine Continuous.aestronglyMeasurable ?_
    have hP : Continuous fun r : ℝ ↦ n34_e_iPhi p.1 (y₀ + r * e) := by
      refine continuous_iff_continuousAt.2 fun r ↦ ?_
      exact (n39_iPhi_diff h1 (n39_line_good h1 h2 r)).continuousAt.comp
        (f := fun r : ℝ ↦ (p.1, y₀ + r * e)) (x := r) (by fun_prop)
    have hKc : Continuous fun r : ℝ ↦ n33_m_ker p.1 p.2 (y₀ + r * e) := by
      unfold n33_m_ker
      exact Continuous.inv₀ (by fun_prop) fun r ↦ n39_ker_ne h1 h2 r
    unfold n39_A
    exact (hP.mul hKc).mul continuous_const
  · intro r p hp
    obtain ⟨h1, h2⟩ := hBD (hVB hp)
    have hP := (n39_iPhi_diff h1 (n39_line_good h1 h2 r)).comp p
      (f := fun p' : ℂ × ℂ ↦ (p'.1, y₀ + r * e)) (by fun_prop)
    unfold n39_A
    exact (hP.mul (n39_ker_diff h1 (n39_ker_ne h1 h2 r))).mul (differentiableAt_const _)
  · intro p hp r
    have hpK : (p.1, δ, y₀) ∈ 𝒦 := ⟨p, hVB hp, rfl⟩
    have hpW : ((p.1, δ, y₀), cexp (2 * π * I * p.2 / p.1)) ∈ W := ⟨p, hVB hp, rfl⟩
    have hPs := n39_exp_le (f := n34_e_iPhi p.1 (y₀ + r * e)) (y₀ := y₀) (s := r) hδ hδ2
      (hbd _ hpK r).1 (hbd _ hpK r).2
    have hk0 : ‖n33_m_ker p.1 p.2 (y₀ + r * e)‖ ≤ C := hker _ hpW r
    unfold n39_A
    rw [norm_mul, norm_mul, n34_e_norm_dir, mul_one]
    calc _ ≤ (C * Real.exp (π * ‖y₀‖ ^ 2) * Real.exp (2 * π * ‖y₀‖ * |r|)) * C :=
          mul_le_mul hPs hk0 (norm_nonneg _) (by positivity)
      _ = _ := by ring

theorem n39_J_upper {x : ℂ} (hx : 0 < x.im) (c₀ v : ℂ) (δ h₀ : ℝ) :
    n39_J δ h₀ x c₀ v = n33_m_Jup x c₀ δ h₀ v := by
  unfold n39_J n33_m_Jup
  refine integral_congr_ae ?_
  filter_upwards [n33_m_ae_N_ne_zero hx (n33_m_y0 δ h₀) (Complex.exp_ne_zero (-(δ * I)))]
    with r hr
  rw [n33_m_pt, n21_g, div_eq_mul_inv (cexp _) (z9_Phi _ _), n39_A, n34_e_iPhi_upper hx hr,
    n33_m_ker]
  simp only
  ring

theorem n39_J_lower {x : ℂ} (hx : x.im < 0) (c₀ v : ℂ) (δ h₀ : ℝ) :
    n39_J δ h₀ x c₀ v = n28_Jline x (cexp (2 * π * I * c₀ / x)) δ h₀ v := by
  unfold n39_J n28_Jline
  refine integral_congr_ae ?_
  filter_upwards [n33_m_ae_N_ne_zero (n29_im_inv_pos hx) (n33_m_y0 δ h₀)
    (Complex.exp_ne_zero (-(δ * I)))] with r hr
  have e1 : 2 * π * (z9_b x)⁻¹ * (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) =
      2 * π * (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) / z9_b x := by ring
  rw [n33_m_pt, n21_g, div_eq_mul_inv (cexp _) (z9_Phi _ _), n39_A, n34_e_iPhi_lower hx hr,
    n33_b_inv (n33_lower_slit hx), e1, n33_m_ker]
  simp only
  ring

end MockTheta.N39
