module

public import MockTheta.N34EFar
import Mathlib.Tactic

/-!
# v35 Lemma E′: bounds on shifted lines, for compact families on the whole cut plane

For a compact set `𝒦` of triples `(x, δ, y₀)` with `x ∈ ℂ \ (−∞, 0]`, `0 < δ < π/2 − |arg b|`
(`b = √x`) and no zero of `Φ_b` on the line `L = y₀ + e^{−iδ}ℝ`, and `y = y₀ + s·e^{−iδ}`:

* `n34_e_far_local`: near every admissible `(x₀, δ₀)` the far parts `s ≤ −S` and `s ≥ S` are
  bounded, uniformly in `‖y₀‖ ≤ R` (above and below the axis by the products,
  `n34_e_far_upper`, `n34_e_far_lower`; near `x₀ > 0` by `n34_e_far_axis` and, for `s ≥ S`, the
  inversion relation of `Ψ`);
* `n34_e_kernel`: `|1/(1 + e^{2πy/b}/w̃)| ≤ K` on `L` for a compact family of `(x, δ, y₀, w̃)`,
  `w̃ ≠ 0`, without kernel poles on `L`;
* `n34_lemmaE`: **Lemma E′ of v35**.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N34

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 QSeries.Analytic

lemma n34_e_norm_dir (δ : ℝ) : ‖cexp (-(δ * I))‖ = 1 := by
  rw [show -((δ : ℂ) * I) = ((-δ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

lemma n34_e_norm_exp_sq_le (y₀ : ℂ) (δ s : ℝ) :
    ‖cexp (π * I * (y₀ + s * cexp (-(δ * I))) ^ 2)‖ ≤ Real.exp (π * (‖y₀‖ + |s|) ^ 2) := by
  have hpi := Real.pi_pos
  set e := cexp (-(δ * I))
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have hy : ‖y₀ + s * e‖ ≤ ‖y₀‖ + |s| := by
    calc _ ≤ ‖y₀‖ + ‖(s : ℂ) * e‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, n34_e_norm_dir, mul_one, norm_real, Real.norm_eq_abs]
  have h6 : (π * I * (y₀ + s * e) ^ 2).re = -(π * ((y₀ + s * e) ^ 2).im) := by
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  rw [h6]
  have h7 : -((y₀ + s * e) ^ 2).im ≤ ‖y₀ + s * e‖ ^ 2 := by
    have := abs_im_le_norm ((y₀ + s * e) ^ 2); rw [norm_pow] at this
    linarith [neg_abs_le ((y₀ + s * e) ^ 2).im]
  have h8 : ‖y₀ + s * e‖ ^ 2 ≤ (‖y₀‖ + |s|) ^ 2 := by gcongr
  nlinarith

/-! ### The far parts near one admissible `(x₀, δ₀)` -/

/-- The property of the far parts with constants `C`, `S` at `(x, δ)`, for `‖y₀‖ ≤ R`. -/
def n34_e_farP (R C S : ℝ) (q : ℂ × ℝ) : Prop :=
  ∀ y₀ : ℂ, ‖y₀‖ ≤ R → (∀ s : ℝ, n29_good q.1 (y₀ + s * cexp (-(q.2 * I)))) → ∀ s : ℝ,
    (s ≤ -S → ‖n34_e_iPhi q.1 (y₀ + s * cexp (-(q.2 * I)))‖ ≤ C) ∧
    (S ≤ s → ‖cexp (π * I * (y₀ + s * cexp (-(q.2 * I))) ^ 2) *
      n34_e_iPhi q.1 (y₀ + s * cexp (-(q.2 * I)))‖ ≤ C)

/-- The far parts near the point `a > 0` of the positive axis. -/
theorem n34_e_far_local_axis {a δ₀ R : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (hδ₀ : 0 < δ₀)
    (hδ₀' : δ₀ < π / 2) :
    ∃ C > 0, ∃ S : ℝ, ∀ᶠ q : ℂ × ℝ in 𝓝 ((a : ℂ), δ₀), n34_e_farP R C S q := by
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  obtain ⟨k1, k2, k3⟩ := n29_c_valid (n34_e_inv_re_pos ha')
  set c := n29_c (a : ℂ)
  obtain ⟨C₁, hC₁, s₁, hs₁, hf⟩ := n34_e_far_axis hR ha hδ₀ hδ₀' k1 k2 k3
  set C₀ := ‖n29_Psi (a : ℂ) c 0‖ + 1
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hP0 : ContinuousAt (fun q : ℂ × ℝ ↦ ‖n29_Psi q.1 c 0‖) ((a : ℂ), δ₀) :=
    ((n29_continuousAt_Psi ha' k1 k2 k3 (n33_m_good_zero ha')).comp
      (f := fun q : ℂ × ℝ ↦ (q.1, (0 : ℂ))) (x := ((a : ℂ), δ₀)) (by fun_prop)).norm
  have ev0 : ∀ᶠ q : ℂ × ℝ in 𝓝 ((a : ℂ), δ₀), ‖n29_Psi q.1 c 0‖ < C₀ :=
    hP0.eventually (gt_mem_nhds (by simp [C₀]))
  have ev1 : ∀ᶠ q : ℂ × ℝ in 𝓝 ((a : ℂ), δ₀), 0 < q.1.re :=
    continuousAt_const.eventually_lt (continuous_re.comp continuous_fst).continuousAt ha'
  have ev2 : ∀ᶠ q : ℂ × ℝ in 𝓝 ((a : ℂ), δ₀), c < (q.1⁻¹).re :=
    continuousAt_const.eventually_lt (continuous_re.continuousAt.comp
      ((continuousAt_inv₀ hane).comp (f := fun q : ℂ × ℝ ↦ q.1) (x := ((a : ℂ), δ₀))
        continuous_fst.continuousAt)) k3
  refine ⟨C₁ + C₀ ^ 2 * C₁, by positivity, s₁ + 1, ?_⟩
  filter_upwards [ev0, ev1, ev2, hf] with q h0 h1 h2 h3 y₀ hy hg s
  set e := cexp (-(q.2 * I))
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hiP : ∀ s : ℝ, n34_e_iPhi q.1 (y₀ + s * e) = n29_Psi q.1 c (y₀ + s * e) := fun s ↦
    n34_e_iPhi_eq_Psi h1 k1 k2 h2 (hg s)
  constructor
  · intro hs
    rw [hiP]
    have := (h3 y₀ hy s (by linarith)).2
    have : 0 ≤ C₀ ^ 2 * C₁ := by positivity
    linarith
  · intro hs
    rw [hiP]
    set g : ℝ → ℝ := fun s ↦ ‖cexp (π * I * (y₀ + s * e) ^ 2) * n29_Psi q.1 c (y₀ + s * e)‖
    have hgc : ∀ s, ContinuousAt g s := by
      intro s
      have hP := (n29_continuousAt_Psi h1 k1 k2 h2 (hg s)).comp
        (f := fun s : ℝ ↦ (q.1, y₀ + s * e)) (x := s) (by fun_prop)
      exact (((by fun_prop : Continuous fun s : ℝ ↦
        cexp (π * I * (y₀ + s * e) ^ 2)).continuousAt).mul hP).norm
    have hy' : ‖-y₀‖ ≤ R := by rwa [norm_neg]
    have hfar : ∀ s', s₁ < s' → n29_good q.1 (-(y₀ + s' * e)) → g s' ≤ C₀ ^ 2 * C₁ := by
      intro s' hs' hg'
      have hinv := n33_m_Psi_inversion h1 k1 k2 h2 (hg s') hg'
      have e1 : -(y₀ + s' * e) = -y₀ + ((-s' : ℝ) : ℂ) * e := by push_cast; ring
      have hlow := (h3 (-y₀) hy' (-s') (by linarith)).1
      rw [← e1] at hlow
      have hkey : g s' * ‖n29_Psi q.1 c (-(y₀ + s' * e))‖ = ‖n29_Psi q.1 c 0‖ ^ 2 := by
        simp only [g]
        rw [← norm_mul, mul_assoc, hinv, ← mul_assoc, mul_comm (cexp _), mul_assoc,
          ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, norm_pow]
      have hpos : 0 < C₁⁻¹ := inv_pos.2 hC₁
      have hg0 : 0 ≤ g s' := norm_nonneg _
      have h7 : g s' * C₁⁻¹ ≤ C₀ ^ 2 := by
        calc g s' * C₁⁻¹ ≤ g s' * ‖n29_Psi q.1 c (-(y₀ + s' * e))‖ :=
              mul_le_mul_of_nonneg_left hlow hg0
          _ = ‖n29_Psi q.1 c 0‖ ^ 2 := hkey
          _ ≤ C₀ ^ 2 := by gcongr
      have := mul_le_mul_of_nonneg_right h7 hC₁.le
      rwa [mul_assoc, inv_mul_cancel₀ hC₁.ne', mul_one] at this
    have hgs : g s ≤ C₀ ^ 2 * C₁ := by
      refine n33_m_le_of_frequently (hgc s) ?_
      rw [frequently_iff]
      intro U hU
      have hV : U ∩ Ioi s₁ ∈ 𝓝 s := inter_mem hU (Ioi_mem_nhds (by linarith))
      obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
      obtain ⟨s', hs'b, hs'g⟩ := ((n33_m_bad_countable q.1 y₀ he).dense_compl ℝ).inter_open_nonempty
        _ isOpen_ball ⟨s, mem_ball_self hε⟩
      have hs'V := hεV hs'b
      simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hs'g
      exact ⟨s', hs'V.1, hfar s' hs'V.2 hs'g⟩
    change g s ≤ _
    linarith

/-- **The far parts near an admissible `(x₀, δ₀)`**, for all `‖y₀‖ ≤ R`. -/
theorem n34_e_far_local {x₀ : ℂ} {δ₀ R : ℝ} (hR : 0 ≤ R) (hx₀ : x₀ ∈ slitPlane) (hδ₀ : 0 < δ₀)
    (hδ₀' : δ₀ < π / 2 - |arg (z9_b x₀)|) :
    ∃ C > 0, ∃ S : ℝ, ∀ᶠ q : ℂ × ℝ in 𝓝 (x₀, δ₀), n34_e_farP R C S q := by
  rcases lt_trichotomy x₀.im 0 with hxi | hxi | hxi
  · obtain ⟨C, hC, S, hev⟩ := n34_e_far_lower R hxi hδ₀ hδ₀'
    refine ⟨C, hC, S, ?_⟩
    have ev : ∀ᶠ q : ℂ × ℝ in 𝓝 (x₀, δ₀), q.1.im < 0 :=
      (continuous_im.comp continuous_fst).continuousAt.eventually_lt
        (g := fun _ : ℂ × ℝ ↦ (0 : ℝ)) continuousAt_const hxi
    filter_upwards [hev, ev] with q h1 h2 y₀ hy _ s
    have hi : ∀ y, n34_e_iPhi q.1 y = n34_e_R q.1⁻¹ y := fun y ↦ by
      rw [n34_e_iPhi, if_neg (by linarith), if_pos h2]
    rw [hi]; exact h1 y₀ hy s
  · have hre : 0 < x₀.re := by
      rcases hx₀ with h | h
      · exact h
      · exact absurd hxi h
    have hx : x₀ = ((x₀.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hxi])
    have hδ2 : δ₀ < π / 2 := by linarith [abs_nonneg (arg (z9_b x₀))]
    obtain ⟨C, hC, S, hev⟩ := n34_e_far_local_axis hR hre hδ₀ hδ2
    rw [← hx] at hev
    exact ⟨C, hC, S, hev⟩
  · obtain ⟨C, hC, S, hev⟩ := n34_e_far_upper R hxi hδ₀ hδ₀'
    refine ⟨C, hC, S, ?_⟩
    have ev : ∀ᶠ q : ℂ × ℝ in 𝓝 (x₀, δ₀), 0 < q.1.im :=
      continuousAt_const.eventually_lt (f := fun _ : ℂ × ℝ ↦ (0 : ℝ))
        (continuous_im.comp continuous_fst).continuousAt hxi
    filter_upwards [hev, ev] with q h1 h2 y₀ hy _ s
    have hi : ∀ y, n34_e_iPhi q.1 y = n34_e_R q.1 y := fun y ↦ by
      rw [n34_e_iPhi, if_pos h2]
    rw [hi]; exact h1 y₀ hy s

/-! ### The kernel -/

lemma n34_e_continuousAt_line (t : ℂ × ℝ × ℂ) (s : ℝ) :
    ContinuousAt (fun p : (ℂ × ℝ × ℂ) × ℝ ↦ p.1.2.2 + p.2 * cexp (-(p.1.2.1 * I))) (t, s) := by
  fun_prop

/-- **Lemma E′, the kernel**: for a compact family of `(x, δ, y₀, w̃)` with `x ∈ ℂ \ (−∞, 0]`,
`0 < δ < π/2 − |arg b|`, `w̃ ≠ 0` and no point of `L` with `e^{2πy/b} = −w̃`,
`|1/(1 + e^{2πy/b}/w̃)| ≤ K` on `L`. -/
theorem n34_e_kernel {W : Set ((ℂ × ℝ × ℂ) × ℂ)} (hW : IsCompact W)
    (hadm : ∀ p ∈ W, p.1.1 ∈ slitPlane ∧ 0 < p.1.2.1 ∧ p.1.2.1 < π / 2 - |arg (z9_b p.1.1)|)
    (hw : ∀ p ∈ W, p.2 ≠ 0 ∧ ∀ s : ℝ,
      1 + cexp (2 * π * (p.1.2.2 + s * cexp (-(p.1.2.1 * I))) / z9_b p.1.1) / p.2 ≠ 0) :
    ∃ K > 0, ∀ p ∈ W, ∀ s : ℝ,
      ‖(1 + cexp (2 * π * (p.1.2.2 + s * cexp (-(p.1.2.1 * I))) / z9_b p.1.1) / p.2)⁻¹‖ ≤ K := by
  have hpi := Real.pi_pos
  rcases W.eq_empty_or_nonempty with hW0 | hWne
  · exact ⟨1, one_pos, fun p hp ↦ by simp [hW0] at hp⟩
  have hb : ∀ p ∈ W, ContinuousAt (fun p : (ℂ × ℝ × ℂ) × ℂ ↦ z9_b p.1.1) p := fun p hp ↦
    n34_e_continuousAt_b (hadm p hp).1 (f := fun p : (ℂ × ℝ × ℂ) × ℂ ↦ p.1.1)
      (by fun_prop) rfl
  have hbne : ∀ p ∈ W, z9_b p.1.1 ≠ 0 := fun p hp ↦ n33_b_ne (hadm p hp).1
  -- `γ = min Re(e^{−iδ}/b) > 0`
  set f1 : (ℂ × ℝ × ℂ) × ℂ → ℝ := fun p ↦ (cexp (-(p.1.2.1 * I)) / z9_b p.1.1).re
  have hf1 : ContinuousOn f1 W := fun p hp ↦ (continuous_re.continuousAt.comp
    ((by fun_prop : ContinuousAt (fun p : (ℂ × ℝ × ℂ) × ℂ ↦ cexp (-(p.1.2.1 * I))) p).div
      (hb p hp) (hbne p hp))).continuousWithinAt
  obtain ⟨p₁, hp₁, hmin⟩ := hW.exists_isMinOn hWne hf1
  set γ := f1 p₁
  have hγ : 0 < γ := by
    obtain ⟨h1, h2, h3⟩ := hadm p₁ hp₁
    exact (n33_dir_pos (n33_b_ne h1) h2 h3).2
  -- the constant part of `Re Z`, `Z = 2πy/b − log w̃`
  set f2 : (ℂ × ℝ × ℂ) × ℂ → ℂ := fun p ↦
    ((2 * π * (p.1.2.2 / z9_b p.1.1)).re - Real.log ‖p.2‖ : ℝ)
  have hf2 : ContinuousOn f2 W := by
    intro p hp
    refine (continuous_ofReal.continuousAt.comp (ContinuousAt.sub ?_ ?_)).continuousWithinAt
    · exact continuous_re.continuousAt.comp (continuousAt_const.mul
        ((by fun_prop : ContinuousAt (fun p : (ℂ × ℝ × ℂ) × ℂ ↦ p.1.2.2) p).div (hb p hp)
          (hbne p hp)))
    · exact (continuous_norm.continuousAt.comp (by fun_prop :
        ContinuousAt (fun p : (ℂ × ℝ × ℂ) × ℂ ↦ p.2) p)).log (norm_ne_zero_iff.2 (hw p hp).1)
  obtain ⟨M, hM⟩ := hW.exists_bound_of_continuousOn hf2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p₁ hp₁)
  set S₀ := (M + 1) / (2 * π * γ)
  have hS₀ : 0 ≤ S₀ := by positivity
  -- the compact part
  set F : ((ℂ × ℝ × ℂ) × ℂ) × ℝ → ℂ := fun q ↦
    1 + cexp (2 * π * (q.1.1.2.2 + q.2 * cexp (-(q.1.1.2.1 * I))) / z9_b q.1.1.1) / q.1.2
  have hS : IsCompact (W ×ˢ Icc (-S₀) S₀) := hW.prod isCompact_Icc
  have hFc : ContinuousOn (fun q ↦ ‖F q‖) (W ×ˢ Icc (-S₀) S₀) := by
    intro q hq
    have hbq : ContinuousAt (fun q : ((ℂ × ℝ × ℂ) × ℂ) × ℝ ↦ z9_b q.1.1.1) q :=
      (hb q.1 hq.1).comp (f := fun q : ((ℂ × ℝ × ℂ) × ℂ) × ℝ ↦ q.1) (by fun_prop)
    refine (continuous_norm.continuousAt.comp (continuousAt_const.add ?_)).continuousWithinAt
    refine ContinuousAt.div (ContinuousAt.cexp ?_) (by fun_prop) (hw q.1 hq.1).1
    exact (by fun_prop : ContinuousAt (fun q : ((ℂ × ℝ × ℂ) × ℂ) × ℝ ↦
      2 * π * (q.1.1.2.2 + q.2 * cexp (-(q.1.1.2.1 * I)))) q).div hbq (hbne q.1 hq.1)
  have hSne : (W ×ˢ Icc (-S₀) S₀).Nonempty := ⟨(p₁, 0), hp₁, by linarith, hS₀⟩
  obtain ⟨q₀, hq₀, hqmin⟩ := hS.exists_isMinOn hSne hFc
  have hm : 0 < ‖F q₀‖ := norm_pos_iff.2 ((hw q₀.1 hq₀.1).2 q₀.2)
  set m := min (1 / 2) ‖F q₀‖
  have hm0 : 0 < m := lt_min (by norm_num) hm
  refine ⟨m⁻¹, inv_pos.2 hm0, fun p hp s ↦ ?_⟩
  rw [norm_inv]
  refine inv_anti₀ hm0 ?_
  rcases le_or_gt |s| S₀ with hs | hs
  · exact (min_le_right _ _).trans (isMinOn_iff.1 hqmin (p, s) ⟨hp, abs_le.1 hs⟩)
  · refine (min_le_left _ _).trans ?_
    obtain ⟨hw0, -⟩ := hw p hp
    set y := p.1.2.2 + s * cexp (-(p.1.2.1 * I))
    set Z := 2 * π * y / z9_b p.1.1 - Complex.log p.2
    have hZ : cexp (2 * π * y / z9_b p.1.1) / p.2 = cexp Z := by
      rw [Complex.exp_sub, Complex.exp_log hw0]
    rw [hZ]
    apply n33_m_one_add_exp_ge
    have hZre : Z.re = (f2 p).re + 2 * π * s * f1 p := by
      simp only [Z, f2, f1, y, sub_re, Complex.log_re, ofReal_re]
      rw [show 2 * π * (p.1.2.2 + s * cexp (-(p.1.2.1 * I))) / z9_b p.1.1 =
        2 * π * (p.1.2.2 / z9_b p.1.1) + ((2 * π * s : ℝ) : ℂ) * (cexp (-(p.1.2.1 * I)) /
          z9_b p.1.1) by push_cast; ring, add_re, re_ofReal_mul]
      ring
    rw [hZre]
    have h1 : |(f2 p).re| ≤ M := (abs_re_le_norm _).trans (hM p hp)
    have h2 : γ ≤ f1 p := isMinOn_iff.1 hmin p hp
    have hRS : M + 1 = 2 * π * γ * S₀ := by simp only [S₀]; field_simp
    obtain ⟨h1a, h1b⟩ := abs_le.1 h1
    rcases le_or_gt 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0] at hs
      have h3 : 2 * π * s * γ ≤ 2 * π * s * f1 p :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : 2 * π * γ * S₀ < 2 * π * γ * s := mul_lt_mul_of_pos_left hs (by positivity)
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · rw [abs_of_neg hs0] at hs
      have h3 : 2 * π * s * f1 p ≤ 2 * π * s * γ :=
        mul_le_mul_of_nonpos_left h2 (by nlinarith)
      have h4 : 2 * π * γ * S₀ < 2 * π * γ * (-s) := mul_lt_mul_of_pos_left hs (by positivity)
      rw [abs_of_neg (by nlinarith)]; nlinarith

/-! ### Lemma E′ -/

/-- The two bounds of Lemma E′ for a compact family of triples. -/
theorem n34_e_bounds {𝒦 : Set (ℂ × ℝ × ℂ)} (h𝒦 : IsCompact 𝒦)
    (hadm : ∀ t ∈ 𝒦, t.1 ∈ slitPlane ∧ 0 < t.2.1 ∧ t.2.1 < π / 2 - |arg (z9_b t.1)| ∧
      ∀ s : ℝ, n29_good t.1 (t.2.2 + s * cexp (-(t.2.1 * I)))) :
    ∃ C > 0, ∀ t ∈ 𝒦, ∀ s : ℝ,
      (s ≤ 0 → ‖n34_e_iPhi t.1 (t.2.2 + s * cexp (-(t.2.1 * I)))‖ ≤ C) ∧
      (0 ≤ s → ‖cexp (π * I * (t.2.2 + s * cexp (-(t.2.1 * I))) ^ 2) *
        n34_e_iPhi t.1 (t.2.2 + s * cexp (-(t.2.1 * I)))‖ ≤ C) := by
  -- a bound `R` for `‖y₀‖`
  obtain ⟨R₀, hR₀⟩ := h𝒦.exists_bound_of_continuousOn
    (f := fun t : ℂ × ℝ × ℂ ↦ t.2.2) (by fun_prop)
  set R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hyR : ∀ t ∈ 𝒦, ‖t.2.2‖ ≤ R := fun t ht ↦ (hR₀ t ht).trans (le_max_left _ _)
  -- the far parts: a finite cover of the projection `P` of `𝒦`
  set P := (fun t : ℂ × ℝ × ℂ ↦ (t.1, t.2.1)) '' 𝒦
  have hP : IsCompact P := h𝒦.image (by fun_prop)
  have hloc : ∀ q ∈ P, ∃ C > 0, ∃ S : ℝ, ∀ᶠ q' in 𝓝 q, n34_e_farP R C S q' := by
    rintro q ⟨t, ht, rfl⟩
    obtain ⟨h1, h2, h3, -⟩ := hadm t ht
    exact n34_e_far_local hR h1 h2 h3
  choose! Cf hCf Sf hSf using hloc
  obtain ⟨T, hTP, hcov⟩ := hP.elim_nhds_subcover (fun q ↦ {q' | n34_e_farP R (Cf q) (Sf q) q'})
    fun q hq ↦ hSf q hq
  set C₁ := ∑ q ∈ T, Cf q
  set S := ∑ q ∈ T, |Sf q|
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun q hq ↦ (hCf q (hTP q hq)).le
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun q _ ↦ abs_nonneg _
  have hfar : ∀ t ∈ 𝒦, ∀ s : ℝ,
      (s ≤ -S → ‖n34_e_iPhi t.1 (t.2.2 + s * cexp (-(t.2.1 * I)))‖ ≤ C₁) ∧
      (S ≤ s → ‖cexp (π * I * (t.2.2 + s * cexp (-(t.2.1 * I))) ^ 2) *
        n34_e_iPhi t.1 (t.2.2 + s * cexp (-(t.2.1 * I)))‖ ≤ C₁) := by
    intro t ht s
    obtain ⟨q, hq, hq'⟩ := mem_iUnion₂.1 (hcov ⟨t, ht, rfl⟩)
    have hC : Cf q ≤ C₁ := Finset.single_le_sum (fun q hq ↦ (hCf q (hTP q hq)).le) hq
    have hSq : |Sf q| ≤ S := Finset.single_le_sum (f := fun q ↦ |Sf q|)
      (fun q _ ↦ abs_nonneg _) hq
    have hS1 := le_abs_self (Sf q)
    obtain ⟨-, -, -, hg⟩ := hadm t ht
    have h := hq' t.2.2 (hyR t ht) hg s
    exact ⟨fun hs ↦ (h.1 (by linarith)).trans hC, fun hs ↦ (h.2 (by linarith)).trans hC⟩
  -- the compact part `|s| ≤ S`
  set N := 𝒦 ×ˢ Icc (-S) S
  have hN : IsCompact N := h𝒦.prod isCompact_Icc
  have hcont : ContinuousOn (fun p : (ℂ × ℝ × ℂ) × ℝ ↦
      n34_e_iPhi p.1.1 (p.1.2.2 + p.2 * cexp (-(p.1.2.1 * I)))) N := by
    intro p hp
    obtain ⟨h1, -, -, hg⟩ := hadm p.1 hp.1
    exact ((n34_e_continuousAt_iPhi h1 (hg p.2)).comp
      (f := fun p : (ℂ × ℝ × ℂ) × ℝ ↦ (p.1.1, p.1.2.2 + p.2 * cexp (-(p.1.2.1 * I))))
      (x := p) (by fun_prop)).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hN.exists_bound_of_continuousOn hcont
  set M := max M₀ 0
  set G := Real.exp (π * (R + S) ^ 2)
  have hG1 : 1 ≤ G := Real.one_le_exp (by positivity)
  have hnear : ∀ t ∈ 𝒦, ∀ s : ℝ, -S ≤ s → s ≤ S →
      ‖n34_e_iPhi t.1 (t.2.2 + s * cexp (-(t.2.1 * I)))‖ ≤ M := fun t ht s h1 h2 ↦
    (hM₀ (t, s) ⟨ht, h1, h2⟩).trans (le_max_left _ _)
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨C₁ + M * G + 1, by positivity, fun t ht s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩⟩
  · rcases le_or_gt s (-S) with hs' | hs'
    · have := (hfar t ht s).1 hs'
      have : 0 ≤ M * G := by positivity
      linarith
    · have := hnear t ht s hs'.le (by linarith)
      have : M ≤ M * G := le_mul_of_one_le_right hM hG1
      linarith
  · rcases le_or_gt S s with hs' | hs'
    · have := (hfar t ht s).2 hs'
      have : 0 ≤ M * G := by positivity
      linarith
    · have h6 := hnear t ht s (by linarith) hs'.le
      have h7 : ‖cexp (π * I * (t.2.2 + s * cexp (-(t.2.1 * I))) ^ 2)‖ ≤ G := by
        refine (n34_e_norm_exp_sq_le _ _ _).trans (Real.exp_le_exp.2 ?_)
        have : ‖t.2.2‖ + |s| ≤ R + S := by
          rw [abs_of_nonneg hs]; linarith [hyR t ht]
        have : 0 ≤ ‖t.2.2‖ + |s| := by positivity
        have hpi := Real.pi_pos
        gcongr
      rw [norm_mul]
      have : ‖cexp (π * I * (t.2.2 + s * cexp (-(t.2.1 * I))) ^ 2)‖ *
          ‖n34_e_iPhi t.1 (t.2.2 + s * cexp (-(t.2.1 * I)))‖ ≤ G * M :=
        mul_le_mul h7 h6 (norm_nonneg _) (by positivity)
      nlinarith

/-- **Lemma E′ of v35 (bounds on a shifted line).** Let `𝒦` be a compact set of triples
`(x, δ, y₀)` with `x ∈ ℂ \ (−∞, 0]`, `0 < δ < π/2 − |arg b|` (`b = √x`) and `y₀ ∈ ℂ`, such that
for every triple the line `L = y₀ + e^{−iδ}ℝ` contains no zero `−i((m + ½)/b + (n + ½)b)` of
`Φ_b`. Write `y = y₀ + s·e^{−iδ}`. Then there is `C` with `|1/Φ_b(y)| ≤ C` for `s ≤ 0` and
`|e^{πiy²}/Φ_b(y)| ≤ C` for `s ≥ 0`, for all triples in `𝒦`. If in addition `W` is a compact
set of `(x, δ, y₀, w̃)` with `(x, δ, y₀) ∈ 𝒦`, `w̃ ≠ 0`, and `L` contains no point with
`e^{2πy/b} = −w̃`, then also `|1/(1 + e^{2πy/b}/w̃)| ≤ C` on `L` for all of `W`.

Scope: everything is covered: all `x` in the cut plane (`slitPlane`), compact families of
lines, both bounds and the kernel bound. `1/Φ_b` is `n34_e_iPhi`: the product formula at the
modulus `x` (`Im x > 0`) or `1/x` (`Im x < 0`, `Φ_b = Φ_{1/b}`), with the value given by the
inversion relation at the common zeros of numerator and denominator (where it is the
continuous function, `n34_e_continuousAt_iPhi`), and the continuation `Ψ` by Faddeev's
integral on the positive axis (equal to it for `Re x > 0`, `n34_e_iPhi_eq_Psi`). The kernel
family is a compact set `W` of quadruples (the text: `w̃` in a compact subset of `ℂ \ {0}`, the
case `W = 𝒦 × W₀`; the application takes `w̃ = e^{2πic₀/x}` depending on the line). The
constant is one `C` for all three bounds.
[formalises: v35 Lemma E′] -/
theorem n34_lemmaE {𝒦 : Set (ℂ × ℝ × ℂ)} (h𝒦 : IsCompact 𝒦)
    (hadm : ∀ t ∈ 𝒦, t.1 ∈ slitPlane ∧ 0 < t.2.1 ∧ t.2.1 < π / 2 - |arg (z9_b t.1)| ∧
      ∀ s : ℝ, n29_good t.1 (t.2.2 + s * cexp (-(t.2.1 * I))))
    {W : Set ((ℂ × ℝ × ℂ) × ℂ)} (hW : IsCompact W) (hW𝒦 : ∀ p ∈ W, p.1 ∈ 𝒦)
    (hw : ∀ p ∈ W, p.2 ≠ 0 ∧ ∀ s : ℝ,
      1 + cexp (2 * π * (p.1.2.2 + s * cexp (-(p.1.2.1 * I))) / z9_b p.1.1) / p.2 ≠ 0) :
    ∃ C > 0, (∀ t ∈ 𝒦, ∀ s : ℝ,
      (s ≤ 0 → ‖n34_e_iPhi t.1 (t.2.2 + s * cexp (-(t.2.1 * I)))‖ ≤ C) ∧
      (0 ≤ s → ‖cexp (π * I * (t.2.2 + s * cexp (-(t.2.1 * I))) ^ 2) *
        n34_e_iPhi t.1 (t.2.2 + s * cexp (-(t.2.1 * I)))‖ ≤ C)) ∧
    ∀ p ∈ W, ∀ s : ℝ,
      ‖(1 + cexp (2 * π * (p.1.2.2 + s * cexp (-(p.1.2.1 * I))) / z9_b p.1.1) / p.2)⁻¹‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := n34_e_bounds h𝒦 hadm
  obtain ⟨K, hK, hk⟩ := n34_e_kernel hW (fun p hp ↦ by
    obtain ⟨h1, h2, h3, -⟩ := hadm p.1 (hW𝒦 p hp); exact ⟨h1, h2, h3⟩) hw
  refine ⟨max C K, lt_max_of_lt_left hC, fun t ht s ↦ ?_, fun p hp s ↦
    (hk p hp s).trans (le_max_right _ _)⟩
  exact ⟨fun hs ↦ ((hb t ht s).1 hs).trans (le_max_left _ _),
    fun hs ↦ ((hb t ht s).2 hs).trans (le_max_left _ _)⟩

end MockTheta.N34
