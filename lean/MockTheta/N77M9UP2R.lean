module

public import MockTheta.N69AProp2R
public import MockTheta.N77M9UProp2R
import Mathlib.Tactic

/-!
# Copy of `MockTheta.N69AProp2R` for contours with `|α| < 90°`

The lemmas of `MockTheta.N69AProp2R` with the admissibility condition `|α| ≤ 70°` dropped
(`n77_m9_uRadm`), for v276 Lemma P375 (1) on the patches of Lemma P377 (3).
Names: `n62_s_X ↦ n77_m9_RX`, `n67_a_X ↦ n77_m9_IX`, `n69_a_X ↦ n77_m9_JX`.

This is the copy of the real-`x` part of `MockTheta.N77M9V…` (names `n77_m9_uX` for
`n77_m9_vX`) for every real `x > 0`: `Ψ` is `n77_m9_uPsi` (`MockTheta.N77M9UDefs`) with
`c = min(½, Re(1/x)/2)`, so the conditions `½ < Re(1/x)` and `Re x < 1` are dropped.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N62 MockTheta.N69

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N43 MockTheta.N62
  QSeries.Analytic

variable {x : ℂ} {δ : ℝ}

/-- **No zero of `Φ_b` on the strip** between `L_0` and `L_N` when `(N − ½)|t|cos γ < π cos α`. -/
theorem n77_m9_uJr_good_strip (h : n77_m9_uRadm x δ) {N : ℕ} (hN : n69_a_cond x δ N) {l : ℝ}
    (hlN : l ≤ N) (r : ℝ) : n29_good x (n62_s_pt x δ l r) := by
  intro m n hmn
  have hb := n77_m9_uRb_ne h
  have hbn : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  have hpi := Real.pi_pos
  have h1 : (n62_s_pt x δ l r * cexp (δ * I)).im =
      (-(I * ((m + 1 / 2) / z9_b x + (n + 1 / 2) * z9_b x)) * cexp (δ * I)).im := by rw [hmn]
  rw [n77_m9_uRim_pt_mul] at h1
  have e : (-(I * ((m + 1 / 2) / z9_b x + (n + 1 / 2) * z9_b x)) * cexp (δ * I)).im =
      -((m + 1 / 2) * (cexp (δ * I) / z9_b x).re + (n + 1 / 2) * (z9_b x * cexp (δ * I)).re) := by
    have : -(I * ((m + 1 / 2) / z9_b x + (n + 1 / 2) * z9_b x)) * cexp (δ * I) =
        -(I * (((m : ℝ) + 1 / 2 : ℝ) * (cexp (δ * I) / z9_b x) +
          ((n : ℝ) + 1 / 2 : ℝ) * (z9_b x * cexp (δ * I)))) := by push_cast; ring
    rw [this]; simp [mul_re]
  rw [e, n77_m9_uRre_b_mul h, n77_m9_uRre_div_b h] at h1
  have hcg := n77_m9_uRcos_gam_pos h
  have hca := n77_m9_uRcos_alpha h
  have hnx := n77_m9_uRnorm_b_sq h
  have key : (l - n - 1 / 2) * (‖z9_b x‖ * Real.cos (arg x / 2 + δ)) * ‖z9_b x‖ =
      (m + 1 / 2) * Real.cos (arg x / 2 - δ) := by
    field_simp at h1 ⊢; linarith
  have hca0 : 0 < Real.cos (arg x / 2 - δ) := by nlinarith
  refine n69_a_strip_tail hcg hca0 hN hlN (m := m) (n := n) ?_
  rw [← key, ← hnx]; ring

/-- **Lemma E of v17** (the ends): on the strip between `L_0` and `L_N`,
`|f_u(y)| ≤ C·e^{−κr² + L|r|}` for `|r| ≥ R₀`, `y = −iλb + r·e^{−iδ}`, `0 ≤ λ ≤ N`. -/
theorem n77_m9_uJr_f_bound (h : n77_m9_uRadm x δ) (u : ℂ) {N : ℕ} (hN : n69_a_cond x δ N) :
    ∃ C κ L R₀ : ℝ, 0 < κ ∧ ∀ l : ℝ, 0 ≤ l → l ≤ N → ∀ r : ℝ, R₀ ≤ |r| →
      ‖n77_m9_uf x u (n62_s_pt x δ l r)‖ ≤ C * Real.exp (-(κ * r ^ 2) + L * |r|) := by
  obtain ⟨hx, hcx, hx4, hδ, hδ', -⟩ := id h
  have hb := n77_m9_uRb_ne h
  have hbn : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set R : ℝ := N * ‖z9_b x‖
  have hR : 0 ≤ R := by positivity
  obtain ⟨C₁, hC₁, S, hev⟩ := n34_e_far_local hR (n77_m9_uRslit h) hδ (n77_m9_uRdadm h)
  have hfar := hev.self_of_nhds
  set cg := Real.cos (arg x / 2 + δ)
  have hcg := n77_m9_uRcos_gam_pos h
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
    n77_m9_uJr_good_strip h hN hlN s
  have hiP := fun s : ℝ ↦ n34_e_iPhi_eq_Psi (c := n77_m9_cc x) hx (n77_m9_cc_pos hx)
      (n77_m9_cc_lt_one x) (n77_m9_cc_lt hx)
    (hgood s)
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
    exact mul_le_mul_of_nonneg_left (n77_m9_uRim_sq_le hy₀ r) hpi.le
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
    rw [← n77_m9_uRre_e_div_b h]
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
    rw [hiP] at hP
    have hsplit : n77_m9_uf x u y = cexp (-(π * I * y ^ 2)) * cexp (2 * π * u * y) *
        (cexp (-(π * I * y ^ 2)) * (cexp (π * I * y ^ 2) * n29_Psi x (n77_m9_cc x) y)) /
          (1 + cexp (2 * π * y / z9_b x)) := by
      unfold n77_m9_uf n77_m9_uPsi
      rw [Complex.exp_add]
      have : cexp (-(π * I * y ^ 2)) * cexp (π * I * y ^ 2) = 1 := by
        rw [← Complex.exp_add]; simp
      linear_combination (cexp (-(π * I * y ^ 2)) * cexp (2 * π * u * y) *
        n29_Psi x (n77_m9_cc x) y / (1 + cexp (2 * π * y / z9_b x))) * this.symm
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
    rw [hiP] at hP
    unfold n77_m9_uf n77_m9_uPsi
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

/-- **Moving the line across the poles**: with `J_λ = ∫ f_u(−iλb + r·e)·e dr`,
`J_0 = J_N − 2πi·Σ_{n<N} Res_{y_n} f_u` when `(N − ½)|t|cos γ < π cos α`. -/
theorem n77_m9_uJr_shift_y (h : n77_m9_uRadm x δ) (u : ℂ) {N : ℕ} (hN : n69_a_cond x δ N) :
    (∫ r : ℝ, n77_m9_uf x u (n62_s_pt x δ 0 r) * cexp (-(δ * I))) =
      (∫ r : ℝ, n77_m9_uf x u (n62_s_pt x δ N r) * cexp (-(δ * I))) -
        2 * π * I * ∑ n ∈ Finset.range N, n77_m9_ures x δ u n := by
  obtain ⟨C, κ, L, R₀, hκ, hB⟩ := n77_m9_uJr_f_bound h u hN
  set e := cexp (-(δ * I))
  have hb := n77_m9_uRb_ne h
  have hwe : 0 < (I * z9_b x / e).im := by
    have : I * z9_b x / e = I * (z9_b x * cexp (δ * I)) := by
      simp only [e]; rw [div_eq_iff (Complex.exp_ne_zero _), mul_assoc, mul_assoc,
        ← Complex.exp_add]; simp
    rw [this, show (I * (z9_b x * cexp (δ * I))).im = (z9_b x * cexp (δ * I)).re by simp,
      n77_m9_uRre_b_mul h]
    exact mul_pos (norm_pos_iff.2 hb) (n77_m9_uRcos_gam_pos h)
  -- one strip
  have step : ∀ n : ℕ, n < N →
      (∫ r : ℝ, n77_m9_uf x u (n62_s_pt x δ (n + 1) r) * e) -
        (∫ r : ℝ, n77_m9_uf x u (n62_s_pt x δ n r) * e) = 2 * π * I * n77_m9_ures x δ u n := by
    intro n hn
    have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
    set g := n62_s_pt x δ (n + 1) 0
    have hpt : ∀ r t : ℝ, g + r * e + t * (I * z9_b x) = n62_s_pt x δ (n + 1 - t) r := by
      intro r t; simp only [g, n62_s_pt, e]; push_cast; ring
    have hpole : g + ((0 : ℝ) : ℂ) * e + ((1 / 2 : ℝ) : ℂ) * (I * z9_b x) =
        n62_s_pt x δ (n + 1 / 2) 0 := by rw [hpt]; congr 1; ring
    have hgood : ∀ r t : ℝ, t ∈ Icc (0 : ℝ) 1 → n29_good x (n62_s_pt x δ (n + 1 - t) r) :=
      fun r t ht ↦ n77_m9_uJr_good_strip h hN (by linarith [ht.1]) r
    have key := integral_line_sub_strip (f := n77_m9_uf x u) (g := g) (e := e) (w := I * z9_b x)
      (c := n77_m9_ures x δ u n) (T := 1) (rp := 0) (tp := 1 / 2) (C := C) (κ := κ) (L := L)
      (R₀ := R₀) hwe (by norm_num) (by norm_num) hκ
      (fun r t ht hne ↦ by
        rw [hpt] at hne ⊢
        refine n77_m9_uRf_diff h u (hgood r t ht) fun hk ↦ hne ?_
        obtain ⟨hr, k, hl⟩ := n77_m9_uRker_strip h hk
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
          n77_m9_uJr_good_strip h hN (by linarith) 0
        have ev1 : ∀ᶠ y in 𝓝 (n62_s_pt x δ (n + 1 / 2) 0), n29_good x y :=
          ((by fun_prop : Continuous fun y : ℂ ↦ (x, y)).tendsto _).eventually
            (n34_e_good_eventually (n77_m9_uRslit h) hgp)
        have ev2 : ∀ᶠ y in 𝓝 (n62_s_pt x δ (n + 1 / 2) 0),
            ‖y - n62_s_pt x δ (n + 1 / 2) 0‖ < ‖z9_b x‖ :=
          by filter_upwards [Metric.ball_mem_nhds _ (norm_pos_iff.2 hb)] with y hy
             rwa [Metric.mem_ball, dist_eq_norm] at hy
        filter_upwards [nhdsWithin_le_nhds (ev1.and ev2), self_mem_nhdsWithin] with y hy hy0
        refine n77_m9_uRf_diff h u hy.1 fun hk ↦ hy0 (Set.mem_singleton_iff.2 ?_)
        obtain ⟨k, hk⟩ := n77_m9_uRker_zero h hk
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
      (by rw [hpole]; exact n77_m9_uRtendsto_res h u n (n77_m9_uJr_good_strip h hN (by linarith) 0))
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
      (∫ r : ℝ, n77_m9_uf x u (n62_s_pt x δ M r) * e) -
        (∫ r : ℝ, n77_m9_uf x u (n62_s_pt x δ 0 r) * e) =
          2 * π * I * ∑ n ∈ Finset.range M, n77_m9_ures x δ u n := by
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

/-- `Ψ(y_n)·Π_{j<n}(1 + e^{t(j+1)}) = Ψ(−ib/2)`. -/
lemma n77_m9_uJr_Psi_pole (h : n77_m9_uRadm x δ) {N : ℕ} (hN : n69_a_cond x δ N) {n : ℕ}
    (hn : n < N) :
    n77_m9_uPsi x (n62_s_pt x δ (n + 1 / 2) 0) *
      ∏ j ∈ Finset.range n, (1 + cexp (n62_s_t x * ((j : ℂ) + 1))) =
        n77_m9_uPsi x (-(I * z9_b x / 2)) := by
  have hb2 := n29_b_sq h.1
  have hit := n77_m9_uPsi_shift_iter (c := n77_m9_cc x) h.1 (n77_m9_cc_pos h.1) (n77_m9_cc_lt_one x)
    (n77_m9_cc_lt h.1) (y := -(I * z9_b x / 2)) n (fun j hj ↦ by
      have := n77_m9_uJr_good_strip h hN (l := j + 1 / 2) (by
        have : (j : ℝ) + 1 ≤ N := by exact_mod_cast (show j + 1 ≤ N by omega)
        linarith) 0
      rwa [n77_m9_uRpt_half] at this)
  rw [n77_m9_uRpt_half]
  unfold n77_m9_uPsi
  rw [← hit]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 2
  unfold n29_w n62_s_t
  linear_combination (π * I) * hb2

/-- **The residues, `ψ₁*`**: `P·(−2πi)·Res_{y_n} f_{1/(2b)} = (−1)ⁿτₙ(t)`. -/
theorem n77_m9_uJr_res_tau (h : n77_m9_uRadm x δ) {N : ℕ} (hN : n69_a_cond x δ N) {n : ℕ}
    (hn : n < N) :
    n33_P x * (-(2 * π * I) * n77_m9_ures x δ (1 / (2 * z9_b x)) n) =
      (-1) ^ n * n43_tau n (n62_s_t x) := by
  have hb := n77_m9_uRb_ne h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hP := n77_m9_uJr_Psi_pole h hN hn
  have hhalf := n77_m9_uPsi_half h.1
  rw [n77_m9_uRprod_exp] at hP
  set T := n62_s_t x
  set c := cexp (T * ((n : ℂ) * (n + 1) / 2))
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  set a := cexp (T / 8)
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have e1 : cexp (-(T * ((n : ℂ) * (n + 1) / 2))) = c⁻¹ := by rw [Complex.exp_neg]
  have e2 : cexp (-(T / 8)) = a⁻¹ := by rw [Complex.exp_neg]
  have e3 : cexp (-(π * I / 2)) = -I := by
    rw [show -(π * I / 2) = -(π / 2 * I) by ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have e4 : cexp (-(π * I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have e5 : n43_tau n T = c⁻¹ * c⁻¹ / (2 * n43_poch T n) := by
    rw [n43_tau, ← e1, ← Complex.exp_add]; congr 2; ring
  have hC0 : n62_s_C0 x ≠ 0 := by
    have hs : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    unfold n62_s_C0
    exact div_ne_zero (Complex.exp_ne_zero _) hs
  have hPb : n33_P x * z9_b x ≠ 0 := by
    rw [n62_s_P_mul_b (n77_m9_uRx_ne h)]
    exact mul_ne_zero hC0 ha
  have hy0 : n77_m9_uPsi x (-(I * z9_b x / 2)) = a / 2 / (n33_P x * z9_b x) := by
    rw [eq_div_iff hPb, ← hhalf]; ring
  have hpoch : n43_poch T n ≠ 0 := by
    intro h0
    rw [h0, mul_zero, mul_zero, hy0] at hP
    exact div_ne_zero (div_ne_zero ha two_ne_zero) hPb hP.symm
  have hPsi : n77_m9_uPsi x (n62_s_pt x δ (n + 1 / 2) 0) =
      n77_m9_uPsi x (-(I * z9_b x / 2)) / (c * n43_poch T n) :=
    eq_div_of_mul_eq (mul_ne_zero hc hpoch) hP
  rw [n77_m9_ures, n77_m9_uRE_pole h, e1, e2, e3, e4, hPsi, hy0, e5]
  have hP0 : n33_P x ≠ 0 := left_ne_zero_of_mul hPb
  field_simp
  ring_nf
  rw [I_sq]; ring

/-- **The residues, `ψ₀*`**: `P·q^{1/2}·(−2πi)·Res_{y_n} f_{b + 1/(2b)} = (−1)ⁿτ⁰ₙ(t)`. -/
theorem n77_m9_uJr_res_tau0 (h : n77_m9_uRadm x δ) {N : ℕ} (hN : n69_a_cond x δ N) {n : ℕ}
    (hn : n < N) :
    n33_P x * QSeries.Modular.qOf (x / 2) *
        (-(2 * π * I) * n77_m9_ures x δ (z9_b x + 1 / (2 * z9_b x)) n) =
      (-1) ^ n * n43_tau0 n (n62_s_t x) := by
  have hb2 := n29_b_sq h.1
  have hr : n77_m9_ures x δ (z9_b x + 1 / (2 * z9_b x)) n =
      cexp (2 * π * z9_b x * n62_s_pt x δ (n + 1 / 2) 0) *
        n77_m9_ures x δ (1 / (2 * z9_b x)) n := by
    unfold n77_m9_ures
    rw [show -(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
        2 * π * (z9_b x + 1 / (2 * z9_b x)) * n62_s_pt x δ (n + 1 / 2) 0 =
        (-(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
          2 * π * (1 / (2 * z9_b x)) * n62_s_pt x δ (n + 1 / 2) 0) +
        2 * π * z9_b x * n62_s_pt x δ (n + 1 / 2) 0 by ring, Complex.exp_add]
    ring
  have hE : QSeries.Modular.qOf (x / 2) * cexp (2 * π * z9_b x * n62_s_pt x δ (n + 1 / 2) 0) =
      cexp (n62_s_t x * n) := by
    rw [QSeries.Modular.qOf, ← Complex.exp_add]
    congr 1
    rw [n62_s_pt, n62_s_t]; push_cast; ring_nf; rw [hb2]; ring
  have h1 := n77_m9_uJr_res_tau h hN hn
  have e : n43_tau0 n (n62_s_t x) = cexp (n62_s_t x * n) * n43_tau n (n62_s_t x) := by
    rw [n43_tau0, n43_tau, mul_div_assoc', ← Complex.exp_add]; congr 2; ring
  rw [hr, e, ← hE]
  linear_combination (QSeries.Modular.qOf (x / 2) *
    cexp (2 * π * z9_b x * n62_s_pt x δ (n + 1 / 2) 0)) * h1

/-- The factors `1 + e^{ωⱼ}`, `ωⱼ = w + t(j − ½)`, do not vanish on the line when
`(N − ½)|t|cos γ < π cos α`. -/
lemma n77_m9_uJr_fac_ne2 (h : n77_m9_uRadm x δ) {N : ℕ} (hN : n69_a_cond x δ N) (r : ℝ) {j : ℕ}
    (hj : j < N) :
    1 + cexp (n29_w x (n62_s_pt x δ 0 r) + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) ≠ 0 := by
  have hca := n77_m9_uRcos_alpha h
  have hpi := Real.pi_pos
  exact n69_a_fac_ne_gen (n77_m9_uRcos_gam_pos h).le (by nlinarith) hN (n77_m9_uRw_line h r) hj

/-- **The transformation on the line**: `f_u(y − iNb) = e^{−2πiuNb}·f_u(y)·D_N(2πby)` for
`y = r·e^{−iδ}` (with `(N − ½)|t|cos γ < π cos α`). -/
theorem n77_m9_uJr_f_shift (h : n77_m9_uRadm x δ) {N : ℕ} (hN : n69_a_cond x δ N) (u : ℂ) (r : ℝ) :
    n77_m9_uf x u (n62_s_pt x δ N r) = cexp (-(2 * π * I * u * N * z9_b x)) *
      n77_m9_uf x u (n62_s_pt x δ 0 r) * n43_D (n62_s_t x) (n29_w x (n62_s_pt x δ 0 r)) N := by
  have hb := n77_m9_uRb_ne h
  have hb2 := n29_b_sq h.1
  set y := n62_s_pt x δ 0 r
  set w := n29_w x y
  set T := n62_s_t x
  have hyN : ∀ l : ℕ, n62_s_pt x δ l r = y - I * l * z9_b x := fun l ↦ by
    simp only [y, n62_s_pt]; push_cast; ring
  have hit := n77_m9_uPsi_shift_iter (c := n77_m9_cc x) h.1 (n77_m9_cc_pos h.1) (n77_m9_cc_lt_one x)
    (n77_m9_cc_lt h.1) (y := y) N (fun j hj ↦ by
      rw [← hyN]; exact n77_m9_uJr_good_strip h hN (by exact_mod_cast hj) r)
  have hfac : ∀ j : ℕ, n29_w x y - π * I * x * (2 * j + 1) = w + T * ((j : ℂ) + 1 - 1 / 2) :=
    fun j ↦ by simp only [w, T, n62_s_t]; ring
  simp only [hfac] at hit
  set PP := ∏ j ∈ Finset.range N, (1 + cexp (w + T * ((j : ℂ) + 1 - 1 / 2)))
  have hPP : PP ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj ↦
    n77_m9_uJr_fac_ne2 h hN r (Finset.mem_range.1 hj)
  have hD : n43_D T w N * PP = cexp (-(N * w + T * N ^ 2 / 2)) :=
    n77_m9_uRD_mul T w N fun j hj ↦ n77_m9_uJr_fac_ne2 h hN r hj
  have hE : cexp (-(π * I * (y - I * N * z9_b x) ^ 2) + 2 * π * u * (y - I * N * z9_b x)) =
      cexp (-(π * I * y ^ 2) + 2 * π * u * y) * cexp (-(N * w + T * N ^ 2 / 2)) *
        cexp (-(2 * π * I * u * N * z9_b x)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [w, T, n29_w, n62_s_t]
    have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
    ring_nf
    rw [hI3, I_sq, hb2]; ring
  have hK : cexp (2 * π * (y - I * N * z9_b x) / z9_b x) = cexp (2 * π * y / z9_b x) := by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-N, ?_⟩
    field_simp; push_cast; ring
  clear_value PP
  rw [hyN N]
  unfold n77_m9_uf n77_m9_uPsi at *
  rw [hE, hK, ← hD]
  have hPsi : n29_Psi x (n77_m9_cc x) (y - I * N * z9_b x) = n29_Psi x (n77_m9_cc x) y / PP :=
    eq_div_of_mul_eq hPP hit
  rw [hPsi]
  field_simp

/-- **v17 Proposition 2 (the shift identity), `ψ₁*`**: for `(N − ½)|t|cos γ < π cos α`,
`P·J(1/(2b)) = Σ_{n<N} (−1)ⁿτₙ(t) + R_N`, `R_N = (−1)^N·e^{t/8}·∫_Γ H(s)·D_N(w) ds`. -/
theorem n77_m9_uJr_prop2 (h : n77_m9_uRadm x δ) {N : ℕ} (hN : n69_a_cond x δ N) :
    n33_P x * n29_FJ δ x (1 / (2 * z9_b x)) =
      ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau n (n62_s_t x) +
        (-1) ^ N * cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_uH x (r * n62_s_eg x δ) *
          n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
  have hb := n77_m9_uRb_ne h
  set u := 1 / (2 * z9_b x)
  have hJ := n77_m9_uRFJ_eq h u
  have hpt0 : ∀ r : ℝ, (r : ℂ) * cexp (-(δ * I)) = n62_s_pt x δ 0 r := fun r ↦ by
    simp [n62_s_pt]
  simp_rw [hpt0] at hJ
  have hs := n77_m9_uJr_shift_y h u hN
  have hsign : cexp (-(2 * π * I * u * N * z9_b x)) = (-1) ^ N := by
    rw [show -(2 * π * I * u * N * z9_b x) = N * (-(π * I)) by simp only [u]; field_simp,
      Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hN' : ∀ r : ℝ, n77_m9_uf x u (n62_s_pt x δ N r) * cexp (-(δ * I)) =
      (-1) ^ N * (n77_m9_uf x u (n62_s_pt x δ 0 r) *
        n43_D (n62_s_t x) (n29_w x (n62_s_pt x δ 0 r)) N * cexp (-(δ * I))) := fun r ↦ by
    rw [n77_m9_uJr_f_shift h hN u r, hsign]; ring
  simp_rw [hN'] at hs
  rw [integral_const_mul] at hs
  rw [hJ, hs, n77_m9_uRcov h (fun y ↦ n77_m9_uf x u y * n43_D (n62_s_t x) (n29_w x y) N)]
  have hres : n33_P x * (2 * π * I * ∑ n ∈ Finset.range N, n77_m9_ures x δ u n) =
      -∑ n ∈ Finset.range N, (-1) ^ n * n43_tau n (n62_s_t x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← n77_m9_uJr_res_tau h hN (Finset.mem_range.1 hn)]; ring
  have hint : n33_P x * ∫ r : ℝ, n77_m9_uf x u (z9_b x * (r * n62_s_eg x δ)) *
        n43_D (n62_s_t x) (n29_w x (z9_b x * (r * n62_s_eg x δ))) N *
          (z9_b x * n62_s_eg x δ) =
      cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_uH x (r * n62_s_eg x δ) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    rw [n77_m9_uRw_s h]
    have := n77_m9_uRPbf h (r * n62_s_eg x δ)
    linear_combination (n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N *
      n62_s_eg x δ) * this
  linear_combination -hres + (-1) ^ N * hint

/-- **v17 Proposition 2, `ψ₀*`**: `P·q^{1/2}·J(b + 1/(2b)) = Σ_{n<N} (−1)ⁿτ⁰ₙ(t) + R⁰_N`,
`R⁰_N = (−1)^N·e^{t/8 − t/2}·q^{−N}·∫_Γ H₀(s)·D_N(w) ds`. -/
theorem n77_m9_uJr_prop2_zero (h : n77_m9_uRadm x δ) {N : ℕ} (hN : n69_a_cond x δ N) :
    n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ δ x (z9_b x + 1 / (2 * z9_b x)) =
      ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) +
        (-1) ^ N * cexp (n62_s_t x / 8 - n62_s_t x / 2) * cexp (n62_s_t x * N) *
          ∫ r : ℝ, n77_m9_uH0 x (r * n62_s_eg x δ) *
            n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
  have hb := n77_m9_uRb_ne h
  have hb2 := n29_b_sq h.1
  set u := z9_b x + 1 / (2 * z9_b x)
  set Q := QSeries.Modular.qOf (x / 2)
  have hJ := n77_m9_uRFJ_eq h u
  have hpt0 : ∀ r : ℝ, (r : ℂ) * cexp (-(δ * I)) = n62_s_pt x δ 0 r := fun r ↦ by
    simp [n62_s_pt]
  simp_rw [hpt0] at hJ
  have hs := n77_m9_uJr_shift_y h u hN
  have hsign : cexp (-(2 * π * I * u * N * z9_b x)) = (-1) ^ N * cexp (n62_s_t x * N) := by
    rw [show -(2 * π * I * u * N * z9_b x) = N * (-(π * I)) + n62_s_t x * N by
      simp only [u, n62_s_t]
      rw [show 2 * π * I * (z9_b x + 1 / (2 * z9_b x)) * N * z9_b x =
        2 * π * I * (z9_b x ^ 2) * N + 2 * π * I * (1 / (2 * z9_b x)) * N * z9_b x by ring, hb2]
      field_simp; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hN' : ∀ r : ℝ, n77_m9_uf x u (n62_s_pt x δ N r) * cexp (-(δ * I)) =
      ((-1) ^ N * cexp (n62_s_t x * N)) * (n77_m9_uf x u (n62_s_pt x δ 0 r) *
        n43_D (n62_s_t x) (n29_w x (n62_s_pt x δ 0 r)) N * cexp (-(δ * I))) := fun r ↦ by
    rw [n77_m9_uJr_f_shift h hN u r, hsign]; ring
  simp_rw [hN'] at hs
  rw [integral_const_mul] at hs
  rw [hJ, hs, n77_m9_uRcov h (fun y ↦ n77_m9_uf x u y * n43_D (n62_s_t x) (n29_w x y) N)]
  have hres : n33_P x * Q * (2 * π * I * ∑ n ∈ Finset.range N, n77_m9_ures x δ u n) =
      -∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← n77_m9_uJr_res_tau0 h hN (Finset.mem_range.1 hn)]; ring
  have hint : n33_P x * Q * ∫ r : ℝ, n77_m9_uf x u (z9_b x * (r * n62_s_eg x δ)) *
        n43_D (n62_s_t x) (n29_w x (z9_b x * (r * n62_s_eg x δ))) N *
          (z9_b x * n62_s_eg x δ) =
      cexp (n62_s_t x / 8 - n62_s_t x / 2) * ∫ r : ℝ, n77_m9_uH0 x (r * n62_s_eg x δ) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    rw [n77_m9_uRw_s h]
    have := n77_m9_uRPbf0 h (r * n62_s_eg x δ)
    linear_combination (n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N *
      n62_s_eg x δ) * this
  linear_combination -hres + ((-1) ^ N * cexp (n62_s_t x * N)) * hint

end MockTheta.N77
