module

public import MockTheta.N63EBounds
public import QSeries.Analytic.Faddeev
import Mathlib.Tactic

/-!
# The endpoint asymptotics of the kernel integral on `ℓ_θ`

Real `X`, `x = 1/X`, `b = √x`, `0 < θ ≤ π/4`, `e = e^{−iθ}`, `γ = log 2/(2π)`,
`F_m = n63_e_F x m` (`f_m(w)/(1 + e^{Xw})`), `η = n63_e_eta θ m₀ m₁ > 0`.

* `n63_e_D_bound`: the pointwise bound of `N63EBounds.lean` in final form: for `X ≥ X₀`,
  `m₀ ≤ m ≤ m₁` and all real `s`,
  `|2πb·e^{iπX/24}·F_m(se/X)·e − e^{(m − iγ)se}/(1 + e^{se})·e| ≤ (K/X)·e^{−η|s|/4}`;
* `n63_e_core`: **the endpoint asymptotics**,
  `|2πb·e^{iπX/24}·X·∫_{ℓ_θ} F_m(w) dw − π/sin(π(m − iγ))| ≤ C/X` uniformly in `m₀ ≤ m ≤ m₁`
  and real `X ≥ X₀` (substitution `w = s·e/X` and the logistic integral
  `∫_{ℓ_θ} e^{μs}/(1 + e^s) ds = π/sin πμ`, `QSeries.Analytic.integral_logistic_line`).
-/

@[expose] public section

open Complex Set MeasureTheory Filter QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N45 MockTheta.N46 MockTheta.N49
  MockTheta.N53

/-- **The pointwise bound** in the variable `s = Xw`. -/
theorem n63_e_D_bound {θ m₀ m₁ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4)
    (hL : 0 < m₀ * Real.cos θ - n45_gamma * Real.sin θ)
    (hR : 0 < (1 - m₁) * Real.cos θ + n45_gamma * Real.sin θ) :
    ∃ X₀ K : ℝ, 4 ≤ X₀ ∧ 0 < K ∧ ∀ X : ℝ, X₀ ≤ X → ∀ m : ℝ, m₀ ≤ m → m ≤ m₁ → ∀ s : ℝ,
      ‖((2 * π * Real.sqrt X⁻¹ : ℝ) : ℂ) * cexp (π * I * X / 24) *
          (n63_e_F X⁻¹ m (((s / X : ℝ) : ℂ) * cexp (-(θ * I))) * cexp (-(θ * I))) -
        logisticKer ((m : ℂ) - n45_gamma * I) ((s : ℂ) * cexp (-(θ * I))) * cexp (-(θ * I))‖ ≤
      K / X * Real.exp (-(n63_e_eta θ m₀ m₁ / 4 * |s|)) := by
  have hpi := Real.pi_pos
  obtain ⟨CB, hCB, hloc⟩ := n63_e_local
  set η := n63_e_eta θ m₀ m₁ with hηdef
  have hη : 0 < η := lt_min hL hR
  clear_value η
  set s₀ := min (1 / 2 : ℝ) (η / 4) with hs₀def
  have hs₀ : 0 < s₀ := lt_min (by norm_num) (by positivity)
  set K₁ := 1.075 * (CB + 96 / η ^ 2) with hK₁def
  set B := 1.075 * Real.exp (63 * π + 2) + 1.075 with hBdef
  set K₂ := B * (4 / (η * s₀)) with hK₂def
  refine ⟨max 4 (2 / η), K₁ + K₂, le_max_left _ _, by positivity, ?_⟩
  intro X hX m hm0 hm1 s
  have hX4 : 4 ≤ X := (le_max_left _ _).trans hX
  have hXη : 2 ≤ η * X := by
    have := (le_max_right _ _).trans hX
    rw [div_le_iff₀ hη] at this; linarith
  have hX0 : 0 < X := by linarith
  obtain ⟨hx, hx4⟩ := n63_e_x_of_X hX4
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
  have habs := abs_nonneg s
  set e := cexp (-(θ * I)) with hedef
  set w : ℂ := ((s / X : ℝ) : ℂ) * e with hw
  set k := (1 + cexp ((s : ℂ) * e))⁻¹ with hkdef
  set V := cexp (((m : ℂ) - n45_gamma * I) * ((s : ℂ) * e)) with hV
  set P : ℂ := ((2 * π * Real.sqrt X⁻¹ : ℝ) : ℂ) with hP
  set c := cexp (π * I * X / 24) with hc
  have hnc : ‖c‖ = 1 := by
    rw [hc, Complex.norm_exp]
    simp
  have hkarg : ((X⁻¹⁻¹ : ℝ) : ℂ) * w = (s : ℂ) * e := by
    rw [hw, inv_inv]; push_cast; field_simp
  have hF : n63_e_F X⁻¹ m w = n53_p345_f X⁻¹ m w * k := by rw [n63_e_F, hkarg]
  have hlogi : logisticKer ((m : ℂ) - n45_gamma * I) ((s : ℂ) * e) = V * k := by
    rw [logisticKer, div_eq_mul_inv]
  have hVk := n63_e_ker_bound hθ0 hθ hm0 hm1 s
  rw [← hV, ← hkdef, ← hηdef] at hVk
  have hnw : ‖w‖ = |s| / X := by
    rw [hw, norm_mul, n63_e_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hX0]
  rw [show P * c * (n63_e_F X⁻¹ m w * e) - logisticKer ((m : ℂ) - n45_gamma * I) ((s : ℂ) * e) * e
      = (P * c * n63_e_F X⁻¹ m w - V * k) * e by rw [hlogi]; ring, norm_mul, n63_e_norm_e,
    mul_one]
  -- exponential bookkeeping
  have hy : 0 ≤ η / 4 * |s| := by positivity
  have hsq := n63_e_sq_le_exp hη s
  have hab := n63_e_abs_le_exp hη s
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hE0 : 0 < Real.exp (-(η / 4 * |s|)) := Real.exp_pos _
  rcases le_or_gt |s| (s₀ * X) with hnear | hfar
  · -- near `w = 0`
    have hw2 : ‖w‖ ≤ 1 / 2 := by
      rw [hnw, div_le_iff₀ hX0]
      have := mul_le_mul_of_nonneg_right (min_le_left (1 / 2 : ℝ) (η / 4)) hX0.le
      linarith
    have hL1 := hloc X⁻¹ hx hx4 m w hw2
    rw [← hP] at hL1
    set A := cexp (((m / X⁻¹ : ℝ) : ℂ) * w) * cexp (n63_e_G w / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)))
      with hAdef
    set H := n63_e_G w + (π : ℂ) ^ 2 / 12 + Real.log 2 * w with hHdef
    set E := I * X / (2 * π) * H with hEdef
    have hA : c * A = V * cexp E := by
      rw [hc, hAdef, hV, hEdef, hHdef, hw]; exact n63_e_alg hX0.ne' m s e _
    have hH := n63_e_taylor hw2
    rw [← hHdef] at hH
    have hEn : ‖E‖ ≤ s ^ 2 / X := by
      have hn1 : ‖I * X / (2 * π)‖ = X / (2 * π) := by
        rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hX0.le,
          one_mul, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [hEdef, norm_mul, hn1]
      calc X / (2 * π) * ‖H‖ ≤ X / (2 * π) * (3 * ‖w‖ ^ 2) := by gcongr
        _ = 3 / (2 * π) * s ^ 2 / X := by rw [hnw, div_pow, sq_abs]; field_simp
        _ ≤ s ^ 2 / X := by
          have h3 : 3 / (2 * π) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
          apply div_le_div_of_nonneg_right _ hX0.le
          have := mul_le_mul_of_nonneg_right h3 (sq_nonneg s)
          linarith
    have hEη : ‖E‖ ≤ η / 4 * |s| := by
      refine hEn.trans ?_
      rw [div_le_iff₀ hX0, ← sq_abs]
      have hmin := min_le_right (1 / 2 : ℝ) (η / 4)
      calc |s| ^ 2 = |s| * |s| := sq _
        _ ≤ |s| * (s₀ * X) := mul_le_mul_of_nonneg_left hnear habs
        _ ≤ |s| * (η / 4 * X) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmin hX0.le) habs
        _ = η / 4 * |s| * X := by ring
    clear_value A H E V k c P w e
    have hsplit : P * c * n63_e_F X⁻¹ m w - V * k =
        c * (P * n53_p345_f X⁻¹ m w - A) * k + V * k * (cexp E - 1) := by
      rw [hF]; linear_combination k * hA
    have hnA : ‖A‖ = ‖V‖ * ‖cexp E‖ := by
      have := congrArg norm hA
      rwa [norm_mul c A, norm_mul V, hnc, one_mul] at this
    have hexpE : ‖cexp E‖ ≤ Real.exp (η / 4 * |s|) := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.2 ((Complex.re_le_norm E).trans hEη)
    have hexpE1 : ‖cexp E - 1‖ ≤ 3 * Real.exp (η / 4 * |s|) * (s ^ 2 / X) := by
      refine (n49_norm_exp_sub_one hEη).trans ?_
      have h1 : 1 ≤ Real.exp (η / 4 * |s|) := Real.one_le_exp hy
      calc (Real.exp (η / 4 * |s|) + 2) * ‖E‖ ≤ (3 * Real.exp (η / 4 * |s|)) * (s ^ 2 / X) :=
            mul_le_mul (by linarith) hEn (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hVk' : ‖V‖ * ‖k‖ ≤ 1.075 * Real.exp (-(η * |s|)) := by rw [← norm_mul]; exact hVk
    have hx1 : X⁻¹ = 1 / X := by rw [one_div]
    have hfin : Real.exp (-(η * |s|)) * Real.exp (η / 4 * |s|) ≤ Real.exp (-(η / 4 * |s|)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [mul_nonneg hη.le habs])
    have hfin2 : Real.exp (-(η * |s|)) * Real.exp (η / 4 * |s|) * Real.exp (η / 4 * |s|) ≤
        Real.exp (-(η / 4 * |s|)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [mul_nonneg hη.le habs])
    rw [hsplit]
    calc ‖c * (P * n53_p345_f X⁻¹ m w - A) * k + V * k * (cexp E - 1)‖ ≤
        ‖c * (P * n53_p345_f X⁻¹ m w - A) * k‖ + ‖V * k * (cexp E - 1)‖ := norm_add_le _ _
      _ = ‖P * n53_p345_f X⁻¹ m w - A‖ * ‖k‖ + ‖V‖ * ‖k‖ * ‖cexp E - 1‖ := by
          rw [norm_mul, norm_mul, hnc, one_mul, norm_mul, norm_mul]
      _ ≤ CB * X⁻¹ * (‖V‖ * ‖cexp E‖) * ‖k‖ + ‖V‖ * ‖k‖ * ‖cexp E - 1‖ := by
          gcongr; rw [← hnA]; exact hL1
      _ = CB * X⁻¹ * (‖V‖ * ‖k‖) * ‖cexp E‖ + ‖V‖ * ‖k‖ * ‖cexp E - 1‖ := by ring
      _ ≤ CB * X⁻¹ * (1.075 * Real.exp (-(η * |s|))) * Real.exp (η / 4 * |s|) +
          1.075 * Real.exp (-(η * |s|)) * (3 * Real.exp (η / 4 * |s|) * (s ^ 2 / X)) := by
          gcongr
      _ ≤ CB * X⁻¹ * 1.075 * Real.exp (-(η / 4 * |s|)) +
          1.075 * (3 * (32 / η ^ 2)) / X * Real.exp (-(η / 4 * |s|)) := by
          have e1 : CB * X⁻¹ * (1.075 * Real.exp (-(η * |s|))) * Real.exp (η / 4 * |s|) =
              CB * X⁻¹ * 1.075 * (Real.exp (-(η * |s|)) * Real.exp (η / 4 * |s|)) := by ring
          have e2 : 1.075 * Real.exp (-(η * |s|)) * (3 * Real.exp (η / 4 * |s|) * (s ^ 2 / X)) =
              1.075 * 3 / X * (Real.exp (-(η * |s|)) * Real.exp (η / 4 * |s|) * s ^ 2) := by
            ring
          rw [e1, e2]
          have h3 : Real.exp (-(η * |s|)) * Real.exp (η / 4 * |s|) * s ^ 2 ≤
              32 / η ^ 2 * Real.exp (-(η / 4 * |s|)) := by
            calc Real.exp (-(η * |s|)) * Real.exp (η / 4 * |s|) * s ^ 2 ≤
                Real.exp (-(η * |s|)) * Real.exp (η / 4 * |s|) *
                  (32 / η ^ 2 * Real.exp (η / 4 * |s|)) := by gcongr
              _ = 32 / η ^ 2 * (Real.exp (-(η * |s|)) * Real.exp (η / 4 * |s|) *
                  Real.exp (η / 4 * |s|)) := by ring
              _ ≤ _ := by gcongr
          have h4 : 0 ≤ CB * X⁻¹ * 1.075 := by positivity
          have h5 : 0 ≤ 1.075 * 3 / X := by positivity
          calc CB * X⁻¹ * 1.075 * (Real.exp (-(η * |s|)) * Real.exp (η / 4 * |s|)) +
              1.075 * 3 / X * (Real.exp (-(η * |s|)) * Real.exp (η / 4 * |s|) * s ^ 2) ≤
              CB * X⁻¹ * 1.075 * Real.exp (-(η / 4 * |s|)) +
                1.075 * 3 / X * (32 / η ^ 2 * Real.exp (-(η / 4 * |s|))) := by gcongr
            _ = _ := by ring
      _ = K₁ / X * Real.exp (-(η / 4 * |s|)) := by
          simp only [K₁]; field_simp; ring
      _ ≤ (K₁ + K₂) / X * Real.exp (-(η / 4 * |s|)) := by gcongr; linarith
  · -- far from `w = 0`
    have hU : ‖P * c * n63_e_F X⁻¹ m w‖ ≤
        1.075 * Real.exp (63 * π + 2) * Real.exp (-(η / 2 * |s|)) := by
      rw [mul_comm P c, mul_assoc, norm_mul, hnc, one_mul]
      have := n63_e_F_line_bound hθ0 hθ hL hm0 hm1 hX4 (by rw [← hηdef]; exact hXη) s
      rwa [← hηdef] at this
    have hVk2 : ‖V * k‖ ≤ 1.075 * Real.exp (-(η / 2 * |s|)) :=
      hVk.trans (by gcongr; linarith [mul_nonneg hη.le habs])
    have h1 : 1 ≤ |s| / (s₀ * X) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hfin : Real.exp (-(η / 2 * |s|)) * Real.exp (η / 4 * |s|) = Real.exp (-(η / 4 * |s|)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hB0 : 0 ≤ B := by rw [hBdef]; positivity
    have hsX : 0 < s₀ * X := by positivity
    clear_value V k c P w e B K₂ K₁ s₀
    calc ‖P * c * n63_e_F X⁻¹ m w - V * k‖ ≤ ‖P * c * n63_e_F X⁻¹ m w‖ + ‖V * k‖ :=
          norm_sub_le _ _
      _ ≤ B * Real.exp (-(η / 2 * |s|)) := by rw [hBdef]; linarith
      _ ≤ B * (|s| / (s₀ * X) * Real.exp (-(η / 2 * |s|))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le h1) hB0
      _ ≤ B * (4 / η * Real.exp (η / 4 * |s|) / (s₀ * X) * Real.exp (-(η / 2 * |s|))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hab hsX.le) (Real.exp_pos _).le) hB0
      _ = K₂ / X * Real.exp (-(η / 4 * |s|)) := by
          rw [← hfin, hK₂def]; field_simp
      _ ≤ (K₁ + K₂) / X * Real.exp (-(η / 4 * |s|)) := by
          gcongr; linarith [hK₁]

lemma n63_e_re_mu_e (μ : ℂ) (θ : ℝ) :
    (μ * cexp (-(θ * I))).re = μ.re * Real.cos θ + μ.im * Real.sin θ := by
  rw [Complex.mul_re, n63_e_u_re, n63_e_u_im]; ring

/-- **The endpoint asymptotics on `ℓ_θ`**: for `0 < θ ≤ π/4` and `m₀ ≤ m₁` with
`m₀ cos θ − γ sin θ > 0` and `(1 − m₁) cos θ + γ sin θ > 0` there are `X₀ ≥ 4` and `C` with
`|2πb·e^{iπX/24}·X·∫_{ℓ_θ} F_m(w) dw − π/sin(π(m − iγ))| ≤ C/X` for all real `X ≥ X₀` and
`m₀ ≤ m ≤ m₁` (`x = 1/X`, `b = √x`). -/
theorem n63_e_core {θ m₀ m₁ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4)
    (hL : 0 < m₀ * Real.cos θ - n45_gamma * Real.sin θ)
    (hR : 0 < (1 - m₁) * Real.cos θ + n45_gamma * Real.sin θ) :
    ∃ X₀ C : ℝ, 4 ≤ X₀ ∧ 0 < C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ m : ℝ, m₀ ≤ m → m ≤ m₁ →
      ‖((2 * π * Real.sqrt X⁻¹ : ℝ) : ℂ) * cexp (π * I * X / 24) * X *
          (∫ r : ℝ, n63_e_F X⁻¹ m (r * cexp (-(θ * I))) * cexp (-(θ * I))) -
        π / Complex.sin (π * ((m : ℂ) - n45_gamma * I))‖ ≤ C / X := by
  obtain ⟨X₀, K, hX₀, hK, hD⟩ := n63_e_D_bound hθ0 hθ hL hR
  set η := n63_e_eta θ m₀ m₁
  have hη : 0 < η := lt_min hL hR
  have hη4 : 0 < η / 4 := by positivity
  refine ⟨X₀, K * (2 / (η / 4)), hX₀, by positivity, fun X hX m hm0 hm1 ↦ ?_⟩
  have hX4 : 4 ≤ X := hX₀.trans hX
  have hX0 : 0 < X := by linarith
  obtain ⟨hx, hx4⟩ := n63_e_x_of_X hX4
  have hc := n46_cos_pos hθ0 hθ
  have hsn := n46_sin_pos hθ0 hθ
  set e := cexp (-(θ * I))
  set μ : ℂ := (m : ℂ) - n45_gamma * I with hμ
  have hμre : μ.re = m := by simp [μ]
  have hμim : μ.im = -n45_gamma := by simp [μ]
  -- the logistic integral
  have he : 0 < e.re := by rw [n63_e_u_re]; exact hc
  have h1 : 0 < (μ * e).re := by
    rw [n63_e_re_mu_e, hμre, hμim]; nlinarith
  have h2 : ((μ - 1) * e).re < 0 := by
    rw [n63_e_re_mu_e, Complex.sub_re, Complex.sub_im, hμre, hμim]
    simp only [Complex.one_re, Complex.one_im, sub_zero]
    nlinarith
  obtain ⟨hli, hlv⟩ := integral_logistic_line he h1 h2
  -- the line integral of `F`
  have hint := (n63_e_rotate hx hx4 m hθ0 hθ hθ0 hθ).1
  set g : ℝ → ℂ := fun r ↦ n63_e_F X⁻¹ m (r * e) * e with hg
  have hcomp : Integrable (fun s : ℝ ↦ g (s / X)) := hint.comp_div hX0.ne'
  have hsub := Measure.integral_comp_div g X
  rw [abs_of_pos hX0, Complex.real_smul] at hsub
  set P : ℂ := ((2 * π * Real.sqrt X⁻¹ : ℝ) : ℂ)
  set c := cexp (π * I * X / 24)
  have hrep : P * c * X * (∫ r : ℝ, g r) - π / Complex.sin (π * μ) =
      ∫ s : ℝ, (P * c * g (s / X) - logisticKer μ ((s : ℂ) * e) * e) := by
    rw [integral_sub (hcomp.const_mul _) hli, integral_const_mul, hsub, hlv]
    ring
  rw [hrep]
  have hbound : ∀ s : ℝ, ‖P * c * g (s / X) - logisticKer μ ((s : ℂ) * e) * e‖ ≤
      K / X * Real.exp (-(η / 4 * |s|)) := fun s ↦ hD X hX m hm0 hm1 s
  calc ‖∫ s : ℝ, (P * c * g (s / X) - logisticKer μ ((s : ℂ) * e) * e)‖ ≤
      ∫ s : ℝ, K / X * Real.exp (-(η / 4 * |s|)) :=
        norm_integral_le_of_norm_le ((integrable_exp_neg_mul_abs hη4).const_mul _)
          (Eventually.of_forall hbound)
    _ = K * (2 / (η / 4)) / X := by
        rw [integral_const_mul, integral_exp_neg_mul_abs hη4]; ring

end MockTheta.N63
