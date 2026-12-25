module

public import MockTheta.N67APsi
import Mathlib.Tactic

/-!
# v17 Proposition 2 for `Im x ≠ 0`: moving the line of the kernel integral across the poles

Notation of `MockTheta.N67APsi`: `b = z9_b x`, `e = e^{−iδ}`, the lines
`L_λ = −iλb + eℝ` (`N62.n62_s_pt x δ λ r`), `1/Φ_b = n34_e_iPhi x` (product formulas) and
`f_u = n67_a_f x u`. This is `MockTheta.N62SShift` without the hypothesis `Re x > 0`: the
inputs about `1/Φ_b` are taken on the whole cut plane (holomorphy `N39.n39_iPhi_diff`, continuity
`N34.n34_e_continuousAt_iPhi`, the far bounds `N34.n34_e_far_local`).

* `n67_a_good_strip`: no zero of `Φ_b` on the strip between `L_0` and `L_N` when `N|t| ≤ 1`;
* `n67_a_f_bound`: Lemma E of v17 (a Gaussian bound for `f_u` far out on the strip);
* `n67_a_tendsto_res`: the residue `−(b/2π)·e^{−πiy_n² + 2πuy_n}·(1/Φ_b)(y_n)` at the kernel pole
  `y_n = −i(n + ½)b`;
* `n67_a_shift_y`: `∫_{L_0} f_u = ∫_{L_N} f_u − 2πi·Σ_{n<N} Res_{y_n} f_u`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N67

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N39 MockTheta.N43
  MockTheta.N62 QSeries.Analytic

variable {x : ℂ} {δ : ℝ}

/-- **No zero of `Φ_b` on the strip** between `L_0` and `L_N` when `N|t| ≤ 1`. -/
theorem n67_a_good_strip (h : n67_a_adm x δ) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1) {l : ℝ}
    (hlN : l ≤ N) (r : ℝ) : n29_good x (n62_s_pt x δ l r) := by
  intro m n hmn
  have hb := n67_a_b_ne h
  have hbn : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  have hpi := Real.pi_pos
  have h1 : (n62_s_pt x δ l r * cexp (δ * I)).im =
      (-(I * ((m + 1 / 2) / z9_b x + (n + 1 / 2) * z9_b x)) * cexp (δ * I)).im := by rw [hmn]
  rw [n62_s_im_pt_mul] at h1
  have e : (-(I * ((m + 1 / 2) / z9_b x + (n + 1 / 2) * z9_b x)) * cexp (δ * I)).im =
      -((m + 1 / 2) * (cexp (δ * I) / z9_b x).re + (n + 1 / 2) * (z9_b x * cexp (δ * I)).re) := by
    have : -(I * ((m + 1 / 2) / z9_b x + (n + 1 / 2) * z9_b x)) * cexp (δ * I) =
        -(I * (((m : ℝ) + 1 / 2 : ℝ) * (cexp (δ * I) / z9_b x) +
          ((n : ℝ) + 1 / 2 : ℝ) * (z9_b x * cexp (δ * I)))) := by push_cast; ring
    rw [this]; simp [mul_re]
  rw [e, n67_a_re_b_mul h, n67_a_re_div_b h] at h1
  have hcg := n67_a_cos_gam_pos h
  have hca := n67_a_cos_alpha h
  have hcg1 := Real.cos_le_one (arg x / 2 + δ)
  have hnx := n67_a_norm_b_sq h
  rw [n62_s_norm_t] at hN
  -- `(l − n − ½)|b|²cos γ = (m + ½)cos α`
  have key : (l - n - 1 / 2) * (‖z9_b x‖ * Real.cos (arg x / 2 + δ)) * ‖z9_b x‖ =
      (m + 1 / 2) * Real.cos (arg x / 2 - δ) := by
    field_simp at h1 ⊢; linarith
  have hm : (1 / 2 : ℝ) ≤ m + 1 / 2 := by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlhs : (l - n - 1 / 2) * (‖z9_b x‖ * Real.cos (arg x / 2 + δ)) * ‖z9_b x‖ ≤
      N * ‖x‖ := by
    rw [← hnx]
    have hcgb : ‖z9_b x‖ * Real.cos (arg x / 2 + δ) * ‖z9_b x‖ ≤ ‖z9_b x‖ ^ 2 := by nlinarith
    rcases le_or_gt (l - n - 1 / 2) 0 with hneg | hpos
    · have : (l - n - 1 / 2) * (‖z9_b x‖ * Real.cos (arg x / 2 + δ)) * ‖z9_b x‖ ≤ 0 := by
        have := mul_nonneg (mul_nonneg hbn.le hcg.le) hbn.le
        nlinarith
      have : (0 : ℝ) ≤ N * ‖z9_b x‖ ^ 2 := by positivity
      linarith
    · calc _ = (l - n - 1 / 2) * (‖z9_b x‖ * Real.cos (arg x / 2 + δ) * ‖z9_b x‖) := by ring
        _ ≤ (l - n - 1 / 2) * ‖z9_b x‖ ^ 2 := mul_le_mul_of_nonneg_left hcgb hpos.le
        _ ≤ N * ‖z9_b x‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
  have hNx : (N : ℝ) * ‖x‖ ≤ 1 / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hrhs : 13 / (25 * π) ≤ (m + 1 / 2) * Real.cos (arg x / 2 - δ) := by
    have hca' : 26 / (25 * π) ≤ Real.cos (arg x / 2 - δ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hc0 : 0 ≤ Real.cos (arg x / 2 - δ) := le_trans (by positivity) hca'
    nlinarith
  have : 13 / (25 * π) ≤ 1 / (2 * π) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at this
  nlinarith

/-! ### The kernel poles -/

lemma n67_a_ker_zero (h : n67_a_adm x δ) {y : ℂ} (hy : 1 + cexp (2 * π * y / z9_b x) = 0) :
    ∃ k : ℤ, y = I * z9_b x * (k + 1 / 2) := by
  have hb := n67_a_b_ne h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h1 : cexp (2 * π * y / z9_b x - π * I) = 1 := by
    rw [Complex.exp_sub, eq_neg_of_add_eq_zero_right hy, Complex.exp_pi_mul_I]; norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
  refine ⟨k, ?_⟩
  have : 2 * π * y / z9_b x = π * I * (2 * k + 1) := by linear_combination hk
  field_simp at this
  linear_combination this / 2

/-- On the strip the only kernel poles are the points `−i(n + ½)b`, `r = 0`. -/
lemma n67_a_ker_strip (h : n67_a_adm x δ) {l r : ℝ}
    (hy : 1 + cexp (2 * π * n62_s_pt x δ l r / z9_b x) = 0) :
    r = 0 ∧ ∃ k : ℤ, l = -(k + 1 / 2) := by
  obtain ⟨k, hk⟩ := n67_a_ker_zero h hy
  have hpos : 0 < (z9_b x * cexp (δ * I)).re := by
    rw [n67_a_re_b_mul h]
    exact mul_pos (norm_pos_iff.2 (n67_a_b_ne h)) (n67_a_cos_gam_pos h)
  have h1 : (n62_s_pt x δ l r * cexp (δ * I)).im =
      ((I * z9_b x * (k + 1 / 2)) * cexp (δ * I)).im := by rw [hk]
  rw [n62_s_im_pt_mul] at h1
  have e : ((I * z9_b x * (k + 1 / 2)) * cexp (δ * I)).im =
      ((k : ℝ) + 1 / 2) * (z9_b x * cexp (δ * I)).re := by
    rw [show (I * z9_b x * (k + 1 / 2)) * cexp (δ * I) =
      I * (((k : ℝ) + 1 / 2 : ℝ) * (z9_b x * cexp (δ * I))) by push_cast; ring]
    simp [mul_re]
  rw [e] at h1
  have hl : l = -(k + 1 / 2) := by
    have := mul_right_cancel₀ hpos.ne' (show l * _ = -((k : ℝ) + 1 / 2) * _ by linarith)
    linarith
  refine ⟨?_, k, hl⟩
  have h2 : (r : ℂ) * cexp (-(δ * I)) = 0 := by
    have := hk; rw [n62_s_pt, hl] at this; push_cast at this; linear_combination this
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact_mod_cast h3
  · exact absurd h3 (Complex.exp_ne_zero _)

/-- `f_u` is holomorphic at every `y` that is neither a pole of `Ψ` nor a kernel pole. -/
lemma n67_a_f_diff (h : n67_a_adm x δ) (u : ℂ) {y : ℂ} (hg : n29_good x y)
    (hk : 1 + cexp (2 * π * y / z9_b x) ≠ 0) : DifferentiableAt ℂ (n67_a_f x u) y := by
  have hP : DifferentiableAt ℂ (fun v ↦ n34_e_iPhi x v) y :=
    (n39_iPhi_diff (n67_a_slit h) hg).comp (f := fun v : ℂ ↦ (x, v)) (x := y) (by fun_prop)
  unfold n67_a_f
  exact ((by fun_prop : DifferentiableAt ℂ (fun v ↦ cexp (-(π * I * v ^ 2) + 2 * π * u * v)) y).mul
    hP).div (by fun_prop) hk

/-! ### Lemma E: a Gaussian bound for `f_u` on the strip -/

/-- **Lemma E of v17** (the ends): on the strip between `L_0` and `L_N`,
`|f_u(y)| ≤ C·e^{−κr² + L|r|}` for `|r| ≥ R₀`, `y = −iλb + r·e^{−iδ}`, `0 ≤ λ ≤ N`. -/
theorem n67_a_f_bound (h : n67_a_adm x δ) (u : ℂ) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1) :
    ∃ C κ L R₀ : ℝ, 0 < κ ∧ ∀ l : ℝ, 0 ≤ l → l ≤ N → ∀ r : ℝ, R₀ ≤ |r| →
      ‖n67_a_f x u (n62_s_pt x δ l r)‖ ≤ C * Real.exp (-(κ * r ^ 2) + L * |r|) := by
  obtain ⟨-, hx4, hδ, hδ', -⟩ := id h
  have hb := n67_a_b_ne h
  have hbn : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set R : ℝ := N * ‖z9_b x‖
  have hR : 0 ≤ R := by positivity
  obtain ⟨C₁, hC₁, S, hev⟩ := n34_e_far_local hR (n67_a_slit h) hδ (n67_a_dadm h)
  have hfar := hev.self_of_nhds
  set cg := Real.cos (arg x / 2 + δ)
  have hcg := n67_a_cos_gam_pos h
  set R₁ : ℝ := (N + 1) * ‖z9_b x‖ / cg
  have hs2 : 0 < Real.sin (2 * δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by have := abs_nonneg (arg x / 2); linarith)
  refine ⟨2 * C₁ * Real.exp (2 * π * R ^ 2 + 2 * π * ‖u‖ * R), π * Real.sin (2 * δ),
    4 * π * R + 2 * π * ‖u‖, max S R₁, by positivity, fun l hl0 hlN r hr ↦ ?_⟩
  set y₀ : ℂ := -(I * l * z9_b x)
  have hy₀ : ‖y₀‖ ≤ R := by
    simp only [y₀, norm_neg, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hl0, R]
    exact mul_le_mul_of_nonneg_right hlN hbn.le
  have hpt : n62_s_pt x δ l r = y₀ + r * cexp (-(δ * I)) := rfl
  have hgood : ∀ s : ℝ, n29_good x (y₀ + s * cexp (-(δ * I))) := fun s ↦
    n67_a_good_strip h hN hlN s
  obtain ⟨hL, hRt⟩ := hfar y₀ hy₀ hgood r
  set y := y₀ + r * cexp (-(δ * I))
  rw [hpt]
  -- elementary bounds
  have hG : ‖cexp (-(π * I * y ^ 2))‖ ≤
      Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have : (-(π * I * y ^ 2)).re = π * (y ^ 2).im := by simp [mul_re]
    rw [this]
    exact mul_le_mul_of_nonneg_left (n62_s_im_sq_le hy₀ r) hpi.le
  have hU : ‖cexp (2 * π * u * y)‖ ≤ Real.exp (2 * π * ‖u‖ * (R + |r|)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have h1 := Complex.re_le_norm (2 * π * u * y)
    have h2 : ‖y‖ ≤ R + |r| := by
      calc ‖y‖ ≤ ‖y₀‖ + ‖(r : ℂ) * cexp (-(δ * I))‖ := norm_add_le _ _
        _ ≤ R + |r| := by
          rw [norm_mul, n29_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]; linarith
    have h3 : ‖2 * π * u * y‖ = 2 * π * ‖u‖ * ‖y‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hpi]
    rw [h3] at h1
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * π * ‖u‖)
    linarith
  have hre : (2 * π * y / z9_b x).re =
      2 * π * ((y₀ / z9_b x).re + r * (cg / ‖z9_b x‖)) := by
    rw [show 2 * π * y / z9_b x = 2 * π * (y₀ / z9_b x + r * (cexp (-(δ * I)) / z9_b x)) by
      simp only [y]; ring]
    rw [← n67_a_re_e_div_b h]
    simp [mul_re]
  have hy0b : |(y₀ / z9_b x).re| ≤ N := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, div_le_iff₀ hbn]; exact hy₀
  have hR₁ : R₁ * (cg / ‖z9_b x‖) = N + 1 := by
    simp only [R₁]; field_simp; exact div_self hcg.ne'
  have hrR₁ : R₁ ≤ |r| := le_trans (le_max_right _ _) hr
  have hrS : S ≤ |r| := le_trans (le_max_left _ _) hr
  have hcgb : 0 < cg / ‖z9_b x‖ := div_pos hcg hbn
  have hexpo : -(π * I * y ^ 2) + 2 * π * u * y = -(π * I * y ^ 2) + 2 * π * u * y := rfl
  rcases le_or_gt 0 r with hr0 | hr0
  · -- right end: `|e^{πiy²}Ψ| ≤ C₁`, `|1 + e^{2πy/b}| ≥ 1`
    rw [abs_of_nonneg hr0] at hrR₁ hrS hr
    have hK : 1 ≤ ‖1 + cexp (2 * π * y / z9_b x)‖ := by
      have hre2 : 2 * π ≤ (2 * π * y / z9_b x).re := by
        rw [hre]
        have : (N + 1 : ℝ) ≤ r * (cg / ‖z9_b x‖) := by
          rw [← hR₁]; exact mul_le_mul_of_nonneg_right hrR₁ hcgb.le
        have := neg_abs_le (y₀ / z9_b x).re
        nlinarith
      have h1 : 2 ≤ ‖cexp (2 * π * y / z9_b x)‖ := by
        rw [Complex.norm_exp]
        calc (2 : ℝ) ≤ 2 * π + 1 := by linarith
          _ ≤ Real.exp (2 * π) := Real.add_one_le_exp _
          _ ≤ _ := Real.exp_le_exp.2 hre2
      have := norm_sub_norm_le (cexp (2 * π * y / z9_b x)) (-1)
      rw [sub_neg_eq_add, norm_neg, norm_one, add_comm] at this
      linarith
    have hP := hRt hrS
    have hsplit : n67_a_f x u y = cexp (-(π * I * y ^ 2)) * cexp (2 * π * u * y) *
        (cexp (-(π * I * y ^ 2)) * (cexp (π * I * y ^ 2) * n34_e_iPhi x y)) /
          (1 + cexp (2 * π * y / z9_b x)) := by
      unfold n67_a_f
      rw [Complex.exp_add]
      have : cexp (-(π * I * y ^ 2)) * cexp (π * I * y ^ 2) = 1 := by
        rw [← Complex.exp_add]; simp
      linear_combination (cexp (-(π * I * y ^ 2)) * cexp (2 * π * u * y) *
        n34_e_iPhi x y / (1 + cexp (2 * π * y / z9_b x))) * this.symm
    rw [hsplit, norm_div, norm_mul, norm_mul, norm_mul]
    have hK0 : 0 < ‖1 + cexp (2 * π * y / z9_b x)‖ := by linarith
    rw [div_le_iff₀ hK0]
    have hGn := norm_nonneg (cexp (-(π * I * y ^ 2)))
    have hUn := norm_nonneg (cexp (2 * π * u * y))
    calc _ ≤ Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) *
          Real.exp (2 * π * ‖u‖ * (R + |r|)) *
          (Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) * C₁) := by
          gcongr
      _ ≤ 2 * C₁ * Real.exp (2 * π * R ^ 2 + 2 * π * ‖u‖ * R) *
          Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + (4 * π * R + 2 * π * ‖u‖) * |r|) * 1 := by
          rw [mul_one]
          have e1 : Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) *
              Real.exp (2 * π * ‖u‖ * (R + |r|)) *
              (Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) * C₁) =
              C₁ * (Real.exp (2 * π * R ^ 2 + 2 * π * ‖u‖ * R) *
              Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + (4 * π * R + 2 * π * ‖u‖) * |r|) *
              Real.exp (-(π * Real.sin (2 * δ) * r ^ 2))) := by
            have e2 : Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) *
                Real.exp (2 * π * ‖u‖ * (R + |r|)) *
                Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) =
                Real.exp (2 * π * R ^ 2 + 2 * π * ‖u‖ * R) *
                Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + (4 * π * R + 2 * π * ‖u‖) * |r|) *
                Real.exp (-(π * Real.sin (2 * δ) * r ^ 2)) := by
              simp only [← Real.exp_add]; ring_nf
            rw [← e2]; ring
          rw [e1]
          have : Real.exp (-(π * Real.sin (2 * δ) * r ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.2 (by
              have := mul_nonneg (mul_nonneg hpi.le hs2.le) (sq_nonneg r); linarith)
          have hp : 0 ≤ Real.exp (2 * π * R ^ 2 + 2 * π * ‖u‖ * R) *
              Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + (4 * π * R + 2 * π * ‖u‖) * |r|) :=
            by positivity
          have h5 := mul_le_mul_of_nonneg_left this hp
          have h6 := mul_le_mul_of_nonneg_left h5 hC₁.le
          nlinarith
      _ ≤ _ := by gcongr
  · -- left end: `|Ψ| ≤ C₁`, `|1 + e^{2πy/b}| ≥ ½`
    rw [abs_of_neg hr0] at hrR₁ hrS hr
    have hK : 1 / 2 ≤ ‖1 + cexp (2 * π * y / z9_b x)‖ := by
      have hre2 : (2 * π * y / z9_b x).re ≤ -(2 * π) := by
        rw [hre]
        have : (N + 1 : ℝ) ≤ -r * (cg / ‖z9_b x‖) := by
          rw [← hR₁]; exact mul_le_mul_of_nonneg_right hrR₁ hcgb.le
        have := le_abs_self (y₀ / z9_b x).re
        nlinarith
      have h1 : ‖cexp (2 * π * y / z9_b x)‖ ≤ 1 / 2 := by
        rw [Complex.norm_exp]
        calc _ ≤ Real.exp (-(2 * π)) := Real.exp_le_exp.2 hre2
          _ ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
          _ ≤ 1 / 2 := by
            have := Real.exp_one_gt_d9
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
      have := norm_sub_norm_le (1 : ℂ) (-cexp (2 * π * y / z9_b x))
      rw [sub_neg_eq_add, norm_neg, norm_one] at this
      linarith
    have hP := hL (by linarith)
    unfold n67_a_f
    rw [Complex.exp_add, norm_div, norm_mul, norm_mul]
    have hK0 : 0 < ‖1 + cexp (2 * π * y / z9_b x)‖ := by linarith
    rw [div_le_iff₀ hK0]
    calc _ ≤ Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) *
          Real.exp (2 * π * ‖u‖ * (R + |r|)) * C₁ := by gcongr
      _ ≤ 2 * C₁ * Real.exp (2 * π * R ^ 2 + 2 * π * ‖u‖ * R) *
          Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + (4 * π * R + 2 * π * ‖u‖) * |r|) *
            (1 / 2) := by
          have e1 : Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) *
              Real.exp (2 * π * ‖u‖ * (R + |r|)) =
              Real.exp (2 * π * R ^ 2 + 2 * π * ‖u‖ * R) *
              Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + (4 * π * R + 2 * π * ‖u‖) * |r|) *
              Real.exp (-(π * R ^ 2) - 2 * π * R * |r|) := by
            simp only [← Real.exp_add]; ring_nf
          rw [e1]
          have : Real.exp (-(π * R ^ 2) - 2 * π * R * |r|) ≤ 1 :=
            Real.exp_le_one_iff.2 (by
              have := mul_nonneg (mul_nonneg hpi.le hR) (abs_nonneg r)
              have := mul_nonneg hpi.le (sq_nonneg R); linarith)
          have hp : 0 ≤ Real.exp (2 * π * R ^ 2 + 2 * π * ‖u‖ * R) *
              Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + (4 * π * R + 2 * π * ‖u‖) * |r|) :=
            by positivity
          have h5 := mul_le_mul_of_nonneg_left this hp
          have h6 := mul_le_mul_of_nonneg_left h5 hC₁.le
          nlinarith
      _ ≤ _ := by gcongr

/-! ### The residues at the kernel poles -/

/-- The residue `Res_{y_n} f_u = −(b/2π)·e^{−πiy_n² + 2πuy_n}·Ψ(y_n)`, `y_n = −i(n + ½)b`. -/
def n67_a_res (x : ℂ) (δ : ℝ) (u : ℂ) (n : ℕ) : ℂ :=
  cexp (-(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) + 2 * π * u * n62_s_pt x δ (n + 1 / 2) 0) *
    n34_e_iPhi x (n62_s_pt x δ (n + 1 / 2) 0) * (-(z9_b x / (2 * π)))

lemma n67_a_exp_pole (h : n67_a_adm x δ) (n : ℕ) :
    cexp (2 * π * n62_s_pt x δ (n + 1 / 2) 0 / z9_b x) = -1 := by
  have hb := n67_a_b_ne h
  have e : 2 * π * n62_s_pt x δ (n + 1 / 2) 0 / z9_b x = π * I + (-(n + 1) : ℤ) * (2 * π * I) := by
    rw [n62_s_pt]; push_cast; field_simp; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]; ring

theorem n67_a_tendsto_res (h : n67_a_adm x δ) (u : ℂ) (n : ℕ)
    (hg : n29_good x (n62_s_pt x δ (n + 1 / 2) 0)) :
    Tendsto (fun y ↦ (y - n62_s_pt x δ (n + 1 / 2) 0) * n67_a_f x u y)
      (𝓝[≠] (n62_s_pt x δ (n + 1 / 2) 0)) (𝓝 (n67_a_res x δ u n)) := by
  set a := n62_s_pt x δ (n + 1 / 2) 0
  have hb := n67_a_b_ne h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  set k : ℂ → ℂ := fun y ↦ 1 + cexp (2 * π * y / z9_b x)
  have hd : HasDerivAt k (cexp (2 * π * a / z9_b x) * (2 * π / z9_b x)) a := by
    have : HasDerivAt (fun y : ℂ ↦ 2 * π * y / z9_b x) (2 * π / z9_b x) a := by
      simpa using ((hasDerivAt_id a).const_mul (2 * π : ℂ)).div_const (z9_b x)
    exact this.cexp.const_add 1
  rw [n67_a_exp_pole h] at hd
  have hka : k a = 0 := by simp only [k]; rw [n67_a_exp_pole h]; ring
  have hsl := hasDerivAt_iff_tendsto_slope.1 hd
  have hne : (-1 * (2 * π / z9_b x)) ≠ 0 := by simp [hb, hpi]
  have hinv := hsl.inv₀ hne
  have hA : ContinuousAt (fun y ↦ cexp (-(π * I * y ^ 2) + 2 * π * u * y) * n34_e_iPhi x y) a :=
    (by fun_prop : ContinuousAt (fun y ↦ cexp (-(π * I * y ^ 2) + 2 * π * u * y)) a).mul
      ((n34_e_continuousAt_iPhi (n67_a_slit h) hg).comp
        (f := fun v : ℂ ↦ (x, v)) (x := a) (by fun_prop))
  have hlim := (hA.tendsto.mono_left nhdsWithin_le_nhds).mul hinv
  have hval : cexp (-(π * I * a ^ 2) + 2 * π * u * a) * n34_e_iPhi x a *
      (-1 * (2 * π / z9_b x))⁻¹ = n67_a_res x δ u n := by
    unfold n67_a_res; congr 1; field_simp
  rw [hval] at hlim
  refine hlim.congr' (Eventually.of_forall fun y ↦ ?_)
  simp only [slope_def_field, hka, sub_zero, n67_a_f, k]
  rw [div_eq_mul_inv _ (1 + _), inv_div]; ring

/-- **Moving the line across the poles**: with `J_λ = ∫ f_u(−iλb + r·e)·e dr`,
`J_0 = J_N − 2πi·Σ_{n<N} Res_{y_n} f_u` when `N|t| ≤ 1`. -/
theorem n67_a_shift_y (h : n67_a_adm x δ) (u : ℂ) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1) :
    (∫ r : ℝ, n67_a_f x u (n62_s_pt x δ 0 r) * cexp (-(δ * I))) =
      (∫ r : ℝ, n67_a_f x u (n62_s_pt x δ N r) * cexp (-(δ * I))) -
        2 * π * I * ∑ n ∈ Finset.range N, n67_a_res x δ u n := by
  obtain ⟨C, κ, L, R₀, hκ, hB⟩ := n67_a_f_bound h u hN
  set e := cexp (-(δ * I))
  have hb := n67_a_b_ne h
  have hwe : 0 < (I * z9_b x / e).im := by
    have : I * z9_b x / e = I * (z9_b x * cexp (δ * I)) := by
      simp only [e]; rw [div_eq_iff (Complex.exp_ne_zero _), mul_assoc, mul_assoc,
        ← Complex.exp_add]; simp
    rw [this, show (I * (z9_b x * cexp (δ * I))).im = (z9_b x * cexp (δ * I)).re by simp,
      n67_a_re_b_mul h]
    exact mul_pos (norm_pos_iff.2 hb) (n67_a_cos_gam_pos h)
  -- one strip
  have step : ∀ n : ℕ, n < N →
      (∫ r : ℝ, n67_a_f x u (n62_s_pt x δ (n + 1) r) * e) -
        (∫ r : ℝ, n67_a_f x u (n62_s_pt x δ n r) * e) = 2 * π * I * n67_a_res x δ u n := by
    intro n hn
    have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
    set g := n62_s_pt x δ (n + 1) 0
    have hpt : ∀ r t : ℝ, g + r * e + t * (I * z9_b x) = n62_s_pt x δ (n + 1 - t) r := by
      intro r t; simp only [g, n62_s_pt, e]; push_cast; ring
    have hpole : g + ((0 : ℝ) : ℂ) * e + ((1 / 2 : ℝ) : ℂ) * (I * z9_b x) =
        n62_s_pt x δ (n + 1 / 2) 0 := by rw [hpt]; congr 1; ring
    have hgood : ∀ r t : ℝ, t ∈ Icc (0 : ℝ) 1 → n29_good x (n62_s_pt x δ (n + 1 - t) r) :=
      fun r t ht ↦ n67_a_good_strip h hN (by linarith [ht.1]) r
    have key := integral_line_sub_strip (f := n67_a_f x u) (g := g) (e := e) (w := I * z9_b x)
      (c := n67_a_res x δ u n) (T := 1) (rp := 0) (tp := 1 / 2) (C := C) (κ := κ) (L := L)
      (R₀ := R₀) hwe (by norm_num) (by norm_num) hκ
      (fun r t ht hne ↦ by
        rw [hpt] at hne ⊢
        refine n67_a_f_diff h u (hgood r t ht) fun hk ↦ hne ?_
        obtain ⟨hr, k, hl⟩ := n67_a_ker_strip h hk
        have hk1 : (n : ℝ) ≤ -(k + 1 / 2) := by rw [← hl]; linarith [ht.2]
        have hk2 : -(k + 1 / 2) ≤ (n : ℝ) + 1 := by rw [← hl]; linarith [ht.1]
        have hkn : k = -(n : ℤ) - 1 := by
          have a1 : (k : ℝ) < -n := by linarith
          have a2 : (-(n : ℝ) - 2) < k := by linarith
          have b1 : k < -(n : ℤ) := by exact_mod_cast a1
          have b2 : -(n : ℤ) - 2 < k := by exact_mod_cast a2
          omega
        rw [hpole, hr]; congr 1
        rw [hkn] at hl; push_cast at hl; linarith)
      (by
        rw [hpole]
        have hgp : n29_good x (n62_s_pt x δ (n + 1 / 2) 0) :=
          n67_a_good_strip h hN (by linarith) 0
        have ev1 : ∀ᶠ y in 𝓝 (n62_s_pt x δ (n + 1 / 2) 0), n29_good x y :=
          ((by fun_prop : Continuous fun y : ℂ ↦ (x, y)).tendsto _).eventually
            (n34_e_good_eventually (n67_a_slit h) hgp)
        have ev2 : ∀ᶠ y in 𝓝 (n62_s_pt x δ (n + 1 / 2) 0),
            ‖y - n62_s_pt x δ (n + 1 / 2) 0‖ < ‖z9_b x‖ :=
          by filter_upwards [Metric.ball_mem_nhds _ (norm_pos_iff.2 hb)] with y hy
             rwa [Metric.mem_ball, dist_eq_norm] at hy
        filter_upwards [nhdsWithin_le_nhds (ev1.and ev2), self_mem_nhdsWithin] with y hy hy0
        refine n67_a_f_diff h u hy.1 fun hk ↦ hy0 (Set.mem_singleton_iff.2 ?_)
        obtain ⟨k, hk⟩ := n67_a_ker_zero h hk
        have hd : y - n62_s_pt x δ (n + 1 / 2) 0 = I * z9_b x * ((k + n + 1 : ℤ) : ℂ) := by
          rw [hk, n62_s_pt]; push_cast; ring
        have h2 := hy.2
        rw [hd, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_intCast] at h2
        have h3 : |((k + n + 1 : ℤ) : ℝ)| < 1 := by
          have := norm_pos_iff.2 hb; nlinarith
        have h4 : k + n + 1 = 0 := by
          rw [abs_lt] at h3
          have a1 : k + n + 1 < 1 := by exact_mod_cast h3.2
          have a2 : -1 < k + n + 1 := by exact_mod_cast h3.1
          omega
        rw [hk, n62_s_pt]
        have : (k : ℂ) = -(n : ℂ) - 1 := by
          have : ((k + n + 1 : ℤ) : ℂ) = 0 := by rw [h4]; simp
          push_cast at this; linear_combination this
        rw [this]; push_cast; ring)
      (by rw [hpole]; exact n67_a_tendsto_res h u n (n67_a_good_strip h hN (by linarith) 0))
      (fun r hr t ht ↦ by
        rw [hpt]; exact hB _ (by linarith [ht.2]) (by linarith [ht.1]) r hr)
    obtain ⟨-, -, hk⟩ := key
    have e1 : ∀ r : ℝ, g + r * e = n62_s_pt x δ (n + 1) r := fun r ↦ by
      simpa using hpt r 0
    have e2 : ∀ r : ℝ, g + ((1 : ℝ) : ℂ) * (I * z9_b x) + r * e = n62_s_pt x δ n r := fun r ↦ by
      rw [show g + ((1 : ℝ) : ℂ) * (I * z9_b x) + r * e = g + r * e + ((1 : ℝ) : ℂ) * (I * z9_b x)
        by ring, hpt]; congr 1; ring
    simp only [e1, e2] at hk
    exact hk
  -- iterate
  have hsum : ∀ M : ℕ, M ≤ N →
      (∫ r : ℝ, n67_a_f x u (n62_s_pt x δ M r) * e) -
        (∫ r : ℝ, n67_a_f x u (n62_s_pt x δ 0 r) * e) =
          2 * π * I * ∑ n ∈ Finset.range M, n67_a_res x δ u n := by
    intro M
    induction M with
    | zero => intro; simp
    | succ M ih =>
      intro hM
      have := step M (by omega)
      rw [Finset.sum_range_succ, mul_add, ← ih (by omega), ← this]
      push_cast; ring
  have := hsum N le_rfl
  linear_combination -this

end MockTheta.N67
