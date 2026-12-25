module

public import MockTheta.N77EH2CModel
import Mathlib.Tactic

/-!
# v225, Lemma P286, steps 5–6: the polygon `𝔓`

With `P` a primitive of the model `𝔐 = n71_e_model τ φ` on the convex open set `{u : û ∈ D_φ}`
(`n77_e_hgp2c_prim`), the two near integrals (`[a, x₀] + it/2` and `Λ_R[x₀, P⁺] + it/2`) are
`P(P⁺ + it/2) − P(a + it/2)`, the integral over the two lifts of `[0, v]` is
`P(u₊(v)) − P(u₋(v))` (`n77_e_liftI`), and the remaining four pieces (the two vertical pieces at
`a` and `P⁺`, the lifts `u₋([w, v])`, `u₊([v, Ξ⁺])`) are bounded by length times
`sup |𝔐| ≤ C·|e^{A₁/τ}|e^{−γ/|τ|}` (`n77_e_hgp2c_model_le0`: on the lifted segments `g = γ`
exactly; on the vertical pieces `g ≥ γ − K·t/2`, `t ≤ |τ|`).

* `n77_e_hgp2c_ftc_ray`: the fundamental theorem along `y ↦ u(yε) + c`;
* `n77_e_hgp2c_seg`: the length estimate along `l ↦ u(±(2ξ(l))^{1/2})`, `ξ(l) = ξ₀ + l(ξ₁ − ξ₀)`;
* `n77_e_hgp2c_polygon`: the estimate of steps 5–6 of the text.
-/

@[expose] public section

open Complex Set Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N75 MockTheta.N76

/-- `√x ≤ 0.979` for `x ≤ 0.958`. -/
lemma n77_e_hgp2c_sqrt_le {x : ℝ} (hx : x ≤ 0.958) : √x ≤ 0.979 := by
  refine (Real.sqrt_le_sqrt hx).trans ?_
  rw [show (0.979 : ℝ) = √(0.979 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by norm_num)

/-- `|ε·w^{1/2}| ≤ 0.979` for `|ε| = 1`, `|w| ≤ 0.958`. -/
lemma n77_e_hgp2c_norm_sqrt {sg w : ℂ} (hsg : ‖sg‖ = 1) (hw : ‖w‖ ≤ 0.958) :
    ‖sg * w ^ (1 / 2 : ℂ)‖ ≤ 0.979 := by
  rw [norm_mul, hsg, one_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_real, ← Real.sqrt_eq_rpow]
  exact n77_e_hgp2c_sqrt_le hw

/-- `f(u(𝗌)) = ξ` for `𝗌 = ε(2ξ)^{1/2}`, `ε² = 1`, `𝗌` in the disc. -/
lemma n77_e_hgp2c_fi_sq {ρ : ℝ} (M : n77_e_MorseInv ρ) {sg ξ : ℂ} (hsg : sg ^ 2 = 1)
    (hs : sg * (2 * ξ) ^ (1 / 2 : ℂ) ∈ ball (0 : ℂ) (√(2 * ρ))) :
    n71_fi (M.u (sg * (2 * ξ) ^ (1 / 2 : ℂ))) = ξ := by
  rw [M.eq _ hs, mul_pow, hsg, one_mul,
    show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by push_cast; ring, Complex.cpow_nat_inv_pow _ two_ne_zero]
  ring

/-- `Re(e^{−iφ}ξ) = cos φ·Re ξ + sin φ·Im ξ`. -/
lemma n77_e_hgp2c_rot_re (φ : ℝ) (ξ : ℂ) :
    (cexp (-((φ : ℝ) : ℂ) * I) * ξ).re = Real.cos φ * ξ.re + Real.sin φ * ξ.im := by
  rw [show -((φ : ℝ) : ℂ) * I = ((-φ : ℝ) : ℂ) * I by push_cast; ring]
  simp only [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

/-- If `cos φ > 0` and `Re(e^{−iφ}ξ) ≥ γ > 0`, then `2ξ` is in the slit plane and
`|2ξ| ≥ 2γ`. -/
lemma n77_e_hgp2c_slit2 {φ γ : ℝ} (hc : 0 < Real.cos φ) (hγ : 0 < γ) {ξ : ℂ}
    (h : γ ≤ (cexp (-((φ : ℝ) : ℂ) * I) * ξ).re) :
    2 * ξ ∈ slitPlane ∧ 2 * γ ≤ ‖2 * ξ‖ := by
  have hn : ‖cexp (-((φ : ℝ) : ℂ) * I)‖ = 1 := by
    rw [show -((φ : ℝ) : ℂ) * I = ((-φ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  refine ⟨?_, ?_⟩
  · rw [mem_slitPlane_iff]
    by_contra hh
    push_neg at hh
    have hr : (2 * ξ).re = 2 * ξ.re := by simp
    have hi : (2 * ξ).im = 2 * ξ.im := by simp
    rw [hr, hi] at hh
    rw [n77_e_hgp2c_rot_re] at h
    have h1 : ξ.im = 0 := by linarith [hh.2]
    rw [h1, mul_zero, add_zero] at h
    nlinarith [hh.1]
  · have h1 := Complex.re_le_norm (cexp (-((φ : ℝ) : ℂ) * I) * ξ)
    rw [norm_mul, hn, one_mul] at h1
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
    linarith

/-- `Re(e^{−iφ}(ξ₀ + l(ξ₁ − ξ₀))) = (1 − l)Re(e^{−iφ}ξ₀) + l·Re(e^{−iφ}ξ₁)`. -/
lemma n77_e_hgp2c_rot_lin (e ξ₀ ξ₁ : ℂ) (l : ℝ) :
    (e * (ξ₀ + l * (ξ₁ - ξ₀))).re = (1 - l) * (e * ξ₀).re + l * (e * ξ₁).re := by
  have : e * (ξ₀ + l * (ξ₁ - ξ₀)) = e * ξ₀ + (l : ℂ) * (e * ξ₁ - e * ξ₀) := by ring
  rw [this, add_re, re_ofReal_mul, sub_re]
  ring

/-- `|ξ₀ + l(ξ₁ − ξ₀)| ≤ max` for `0 ≤ l ≤ 1`. -/
lemma n77_e_hgp2c_norm_comb {ξ₀ ξ₁ : ℂ} {R : ℝ} (h0 : ‖ξ₀‖ ≤ R) (h1 : ‖ξ₁‖ ≤ R) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) : ‖ξ₀ + l * (ξ₁ - ξ₀)‖ ≤ R := by
  have e : ξ₀ + l * (ξ₁ - ξ₀) = ((1 - l : ℝ) : ℂ) * ξ₀ + (l : ℂ) * ξ₁ := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hl.1,
    Real.norm_of_nonneg (by linarith [hl.2])]
  nlinarith [hl.1, hl.2]

/-- **The fundamental theorem along `y ↦ u(yε) + c`.** -/
lemma n77_e_hgp2c_ftc_ray {ρ : ℝ} (M : n77_e_MorseInv ρ) {G P : ℂ → ℂ} {U : Set ℂ}
    (hP : ∀ z ∈ U, HasDerivAt P (G z) z) (hG : ContinuousOn G U) {ε c : ℂ} (hε : ‖ε‖ = 1)
    {y₀ y₁ : ℝ} (hb : ∀ y ∈ [[y₀, y₁]], |y| < √(2 * ρ))
    (hU : ∀ y ∈ [[y₀, y₁]], M.u (y * ε) + c ∈ U) :
    ∫ y in y₀..y₁, G (M.u (y * ε) + c) * deriv M.u (y * ε) * ε =
      P (M.u (y₁ * ε) + c) - P (M.u (y₀ * ε) + c) := by
  have hball : ∀ y ∈ [[y₀, y₁]], (y : ℂ) * ε ∈ ball (0 : ℂ) (√(2 * ρ)) := fun y hy ↦ by
    rw [mem_ball_zero_iff, norm_mul, hε, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hb y hy
  have hdu : ∀ s ∈ ball (0 : ℂ) (√(2 * ρ)), HasDerivAt M.u (deriv M.u s) s := fun s hs ↦
    ((M.diff s hs).differentiableAt (isOpen_ball.mem_nhds hs)).hasDerivAt
  have hdc : ContinuousOn (deriv M.u) (ball (0 : ℂ) (√(2 * ρ))) :=
    ((M.diff.analyticOnNhd isOpen_ball).deriv).continuousOn
  have hz : ∀ y ∈ [[y₀, y₁]], HasDerivAt (fun y : ℝ ↦ M.u (y * ε) + c)
      (deriv M.u (y * ε) * ε) y := by
    intro y hy
    have hin : HasDerivAt (fun w : ℂ ↦ w * ε) ε (y : ℂ) := by
      simpa using (hasDerivAt_id (y : ℂ)).mul_const ε
    exact (((hdu _ (hball y hy)).comp (y : ℂ) hin).add_const c).comp_ofReal
  have hpath : ContinuousOn (fun y : ℝ ↦ (y : ℂ) * ε) [[y₀, y₁]] := by fun_prop
  have hi : ContinuousOn (fun y : ℝ ↦ G (M.u (y * ε) + c) * (deriv M.u (y * ε) * ε))
      [[y₀, y₁]] :=
    (hG.comp (fun y hy ↦ (hz y hy).continuousAt.continuousWithinAt) hU).mul
      ((hdc.comp hpath hball).mul continuousOn_const)
  have h := QSeries.Analytic.integral_eq_prim_sub hP hz hU hi
  simpa only [mul_assoc] using h

/-- **The length estimate along `l ↦ u(ε(2ξ(l))^{1/2})`**, `ξ(l) = ξ₀ + l(ξ₁ − ξ₀)`,
`0 ≤ l ≤ 1`, if `2ξ(l)` stays in the slit plane with `0.0014 ≤ |2ξ(l)| ≤ 0.958`,
`|ξ₁ − ξ₀| ≤ 1` and `|G| ≤ B` on the path. -/
lemma n77_e_hgp2c_seg {ρ : ℝ} (M : n77_e_MorseInv ρ) (hr : 0.979 < √(2 * ρ)) {D : ℝ}
    (hD0 : 0 ≤ D) (hD : ∀ s ∈ closedBall (0 : ℂ) 0.979, ‖deriv M.u s‖ ≤ D)
    {G P : ℂ → ℂ} {U : Set ℂ} (hP : ∀ z ∈ U, HasDerivAt P (G z) z)
    {sg ξ₀ ξ₁ : ℂ} (hsg : ‖sg‖ = 1) (h01 : ‖ξ₁ - ξ₀‖ ≤ 1) {B : ℝ}
    (hξ : ∀ l ∈ Icc (0 : ℝ) 1, 2 * (ξ₀ + l * (ξ₁ - ξ₀)) ∈ slitPlane ∧
      0.0014 ≤ ‖2 * (ξ₀ + l * (ξ₁ - ξ₀))‖ ∧ ‖2 * (ξ₀ + l * (ξ₁ - ξ₀))‖ ≤ 0.958 ∧
      M.u (sg * (2 * (ξ₀ + l * (ξ₁ - ξ₀))) ^ (1 / 2 : ℂ)) ∈ U ∧
      ‖G (M.u (sg * (2 * (ξ₀ + l * (ξ₁ - ξ₀))) ^ (1 / 2 : ℂ)))‖ ≤ B) :
    ‖P (M.u (sg * (2 * ξ₁) ^ (1 / 2 : ℂ))) - P (M.u (sg * (2 * ξ₀) ^ (1 / 2 : ℂ)))‖ ≤
      B * (34 * D) := by
  set k : ℝ → ℂ := fun l ↦ sg * (2 * (ξ₀ + l * (ξ₁ - ξ₀))) ^ (1 / 2 : ℂ) with hk
  set k' : ℝ → ℂ := fun l ↦ sg * ((1 / 2 : ℂ) * (2 * (ξ₀ + l * (ξ₁ - ξ₀))) ^ ((1 / 2 : ℂ) - 1) *
    (2 * (ξ₁ - ξ₀))) with hk'
  have hkd : ∀ l ∈ Icc (0 : ℝ) 1, HasDerivAt k (k' l) l := by
    intro l hl
    have hin : HasDerivAt (fun w : ℂ ↦ 2 * (ξ₀ + w * (ξ₁ - ξ₀))) (2 * (ξ₁ - ξ₀)) (l : ℂ) := by
      simpa using (((hasDerivAt_id (l : ℂ)).mul_const (ξ₁ - ξ₀)).const_add ξ₀).const_mul 2
    exact ((hin.cpow_const (c := (1 / 2 : ℂ)) (hξ l hl).1).const_mul sg).comp_ofReal
  have hkn : ∀ l ∈ Icc (0 : ℝ) 1, k l ∈ closedBall (0 : ℂ) 0.979 := fun l hl ↦
    mem_closedBall_zero_iff.2 (n77_e_hgp2c_norm_sqrt hsg (hξ l hl).2.2.1)
  have hkb : ∀ l ∈ Icc (0 : ℝ) 1, k l ∈ ball (0 : ℂ) (√(2 * ρ)) := fun l hl ↦
    closedBall_subset_ball hr (hkn l hl)
  have hk'n : ∀ l ∈ Icc (0 : ℝ) 1, ‖k' l‖ ≤ 34 := by
    intro l hl
    obtain ⟨-, h04, -, -, -⟩ := hξ l hl
    simp only [hk']
    generalize 2 * (ξ₀ + ↑l * (ξ₁ - ξ₀)) = w at h04 ⊢
    rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by norm_num]
    simp only [norm_mul, V189.norm_cpow_neg_half, hsg]
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp, show ‖(2 : ℂ)‖ = 2 by simp]
    have hs : (0.03 : ℝ) ≤ √‖w‖ := by
      rw [show (0.03 : ℝ) = √(0.03 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by linarith)
    have hinv : (√‖w‖)⁻¹ ≤ 34 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have key := mul_le_mul hinv h01 (norm_nonneg _) (by norm_num)
    linarith
  have hdu : ∀ s ∈ ball (0 : ℂ) (√(2 * ρ)), HasDerivAt M.u (deriv M.u s) s := fun s hs ↦
    ((M.diff s hs).differentiableAt (isOpen_ball.mem_nhds hs)).hasDerivAt
  have h := QSeries.Analytic.norm_prim_sub_le_of_path hP (z := fun l ↦ M.u (k l))
    (z' := fun l ↦ deriv M.u (k l) * k' l) (a := 0) (b := 1) (B := B * (34 * D)) zero_le_one
    (fun l hl ↦ (hdu _ (hkb l hl)).comp l (hkd l hl)) (fun l hl ↦ (hξ l hl).2.2.2.1)
    (fun l hl ↦ by
      have hB := (hξ l hl).2.2.2.2
      have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
      rw [norm_mul, norm_mul]
      exact mul_le_mul hB (mul_le_mul (hD _ (hkn l hl)) (hk'n l hl) (norm_nonneg _) hD0 |>.trans
        (by linarith)) (by positivity) hB0)
  have e1 : ξ₀ + ((1 : ℝ) : ℂ) * (ξ₁ - ξ₀) = ξ₁ := by push_cast; ring
  have e0 : ξ₀ + ((0 : ℝ) : ℂ) * (ξ₁ - ξ₀) = ξ₀ := by push_cast; ring
  simp only [hk, e1, e0, sub_zero, mul_one] at h
  exact h

/-- **Steps 5–6 of the proof of Lemma P286: the polygon.** -/
theorem n77_e_hgp2c_polygon {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) :
    ∃ C : ℝ, ∀ t σ a : ℝ, 0 < t → t ≤ 1 / 1000 → 0.35 ≤ σ → σ ≤ 20 → a ≤ -(π / 6) →
    n71_gp_g σ a = n76_ss_gam σ → ‖n71_fi a‖ ≤ 0.4790 → M.u (-(2 * n71_fi a) ^ (1 / 2 : ℂ)) = a →
    0 < Real.cos (n76_ss_th - Real.arctan σ) → ‖n77_e_Xp σ‖ ≤ 0.4790 →
    0 ≤ (M.u (n77_e_yp σ * n77_e_eh)).im →
    (∀ s ∈ Icc (0 : ℝ) (t / 2), n77_e_good σ ((a : ℂ) + (s : ℂ) * I)) →
    (∀ l ∈ Icc (0 : ℝ) 1, n77_e_good σ
      (M.u (-(2 * (n71_fi a + l * (n77_e_v σ - n71_fi a))) ^ (1 / 2 : ℂ)))) →
    (∀ y ∈ Icc (-√(2 * n76_ss_gam σ)) √(2 * n76_ss_gam σ),
      n77_e_good σ (M.u (y * cexp ((Real.arctan σ / 2 : ℝ) * I)))) →
    (∀ l ∈ Icc (0 : ℝ) 1, n77_e_good σ
      (M.u ((2 * (n77_e_v σ + l * (n77_e_Xp σ - n77_e_v σ))) ^ (1 / 2 : ℂ)))) →
    (∀ s ∈ Icc (0 : ℝ) (t / 2), n77_e_good σ (M.u (n77_e_yp σ * n77_e_eh) + (s : ℂ) * I)) →
    (∀ x ∈ Icc a (-(π / 6)), n77_e_good σ ((x : ℂ) + (t / 2 : ℝ) * I)) →
    (∀ y ∈ Icc (0 : ℝ) (n77_e_yp σ),
      n77_e_good σ (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I)) →
    ‖(∫ x in a..(-(π / 6)),
        n71_e_model (n71_tau t σ) (Real.arctan σ) ((x : ℂ) + (t / 2 : ℝ) * I)) +
      (∫ y in (0 : ℝ)..(n77_e_yp σ),
        n71_e_model (n71_tau t σ) (Real.arctan σ) (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I) *
          deriv M.u (y * n77_e_eh) * n77_e_eh) - n77_e_liftI M t σ‖ ≤
      C * (‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖))) := by
  obtain ⟨C₀, hC₀, hM⟩ := n77_e_hgp2c_model_le0
  obtain ⟨K, hK0, hK⟩ := n77_e_hgp2c_g_lip
  obtain ⟨hr, D, hD0, hD⟩ := n77_e_hgp2c_deriv_le hρ M
  refine ⟨2 * (C₀ * Real.exp K) + 2 * (C₀ * (34 * D)), ?_⟩
  intro t σ a ht ht1 hσ0 hσ8 ha hga hfa hMa hcos hXp _ hV1 hS1 hL hS2 hV2 hN1 hN2
  have hσ : 0 < σ := by linarith
  obtain ⟨hφ0, hφ1, hsφ⟩ := n77_e_hgp2c_phi hσ
  have hcφ : 0 < Real.cos (Real.arctan σ) := Real.cos_arctan_pos σ
  have hτn := n77_e_hgp2c_norm_tau_pos ht σ
  have htτ := (n77_e_norm_tau_bounds ht hσ.le hσ8).1
  have hγ0 := n77_e_hgam_pos σ
  have hγ02 := n77_e_gam_ge σ
  have hγ1 := n77_e_hgam_le hσ0 hσ8
  obtain ⟨P, hP⟩ := n77_e_hgp2c_prim ht hσ
  have hMc := (n77_e_hgp2c_model_diff ht hσ).continuousOn
  have hgU : ∀ u, n77_e_good σ u →
      u ∈ {u : ℂ | u + π / 2 ∈ N52.n52_rot_Dphi (Real.arctan σ)} :=
    fun u h ↦ (n77_e_good_spec hσ0 h).1
  have hE0 : 0 ≤ ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖)) := by
    positivity
  -- the bound where `g ≥ γ`
  have hB : ∀ u, n77_e_good σ u → n76_ss_gam σ ≤ n71_gp_g σ u →
      ‖n71_e_model (n71_tau t σ) (Real.arctan σ) u‖ ≤
        C₀ * (‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖))) := by
    intro u hu hg
    refine (hM t σ u ht (by linarith) hσ0 hσ8 hu).trans ?_
    rw [mul_assoc]
    gcongr
  -- the vertical pieces
  have hvert : ∀ u₀ : ℂ, (∀ s ∈ Icc (0 : ℝ) (t / 2), n77_e_good σ (u₀ + (s : ℂ) * I)) →
      n71_gp_g σ u₀ = n76_ss_gam σ →
      ‖P (u₀ + (t / 2 : ℝ) * I) - P u₀‖ ≤ C₀ * Real.exp K *
        (‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖))) := by
    intro u₀ hgood hg0
    have hu₀ : n77_e_good σ u₀ := by
      simpa using hgood 0 ⟨le_rfl, by positivity⟩
    have hbd : ∀ s ∈ Icc (0 : ℝ) (t / 2),
        ‖n71_e_model (n71_tau t σ) (Real.arctan σ) (u₀ + (s : ℂ) * I) * I‖ ≤
          C₀ * Real.exp K *
            (‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖))) := by
      intro s hs
      rw [norm_mul, Complex.norm_I, mul_one]
      refine (hM t σ _ ht (by linarith) hσ0 hσ8 (hgood s hs)).trans ?_
      have hl := hK σ u₀ (n77_e_hgp2c_good_R hu₀) _ (n77_e_hgp2c_good_R (hgood s hs))
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs.1, hg0] at hl
      have hkey : -(n71_gp_g σ (u₀ + (s : ℂ) * I) / ‖n71_tau t σ‖) ≤
          -(n76_ss_gam σ / ‖n71_tau t σ‖) + K := by
        have e : -(n71_gp_g σ (u₀ + (s : ℂ) * I) / ‖n71_tau t σ‖) -
            (-(n76_ss_gam σ / ‖n71_tau t σ‖) + K) =
            ((n76_ss_gam σ - n71_gp_g σ (u₀ + (s : ℂ) * I)) - K * ‖n71_tau t σ‖) /
              ‖n71_tau t σ‖ := by
          field_simp; ring
        have : (n76_ss_gam σ - n71_gp_g σ (u₀ + (s : ℂ) * I)) - K * ‖n71_tau t σ‖ ≤ 0 := by
          have : K * s ≤ K * ‖n71_tau t σ‖ := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hK0
          linarith
        have := div_nonpos_of_nonpos_of_nonneg this hτn.le
        linarith
      calc C₀ * ‖cexp (V211.A1 / n71_tau t σ)‖ *
            Real.exp (-(n71_gp_g σ (u₀ + (s : ℂ) * I) / ‖n71_tau t σ‖)) ≤
          C₀ * ‖cexp (V211.A1 / n71_tau t σ)‖ *
            Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖) + K) := by gcongr
        _ = _ := by rw [Real.exp_add]; ring
    have h := QSeries.Analytic.norm_prim_sub_le_of_path hP (z := fun s : ℝ ↦ u₀ + (s : ℂ) * I)
      (z' := fun _ ↦ I) (a := 0) (b := t / 2) (by positivity)
      (fun s _ ↦ by
        simpa using (((hasDerivAt_id (s : ℂ)).mul_const I).const_add u₀).comp_ofReal)
      (fun s hs ↦ hgU _ (hgood s hs)) hbd
    simp only [ofReal_zero, zero_mul, add_zero, sub_zero] at h
    refine h.trans ?_
    have : 0 ≤ C₀ * Real.exp K *
        (‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖))) := by
      positivity
    nlinarith
  -- notation-free facts on `Ξ⁺`, `v`
  have hXpn : ‖n77_e_Xp σ‖ = n76_ss_gam σ / Real.cos (n76_ss_th - Real.arctan σ) := by
    rw [n77_e_Xp, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (by positivity)]
  have hvn : ‖n77_e_v σ‖ = n76_ss_gam σ := by
    rw [n77_e_v, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hγ0.le]
  have hyp : n77_e_yp σ ≤ 0.979 := by
    rw [n77_e_yp]; exact n77_e_hgp2c_sqrt_le (by rw [← hXpn]; linarith)
  have hsq : √(2 * n76_ss_gam σ) ≤ 0.979 := n77_e_hgp2c_sqrt_le (by linarith)
  have hvre : (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n77_e_v σ).re = n76_ss_gam σ := by
    rw [n77_e_v, mul_left_comm, ← Complex.exp_add, show -((Real.arctan σ : ℝ) : ℂ) * I +
      ((Real.arctan σ : ℝ) : ℂ) * I = 0 by ring, Complex.exp_zero, mul_one, ofReal_re]
  have hXre : (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n77_e_Xp σ).re = n76_ss_gam σ := by
    rw [n77_e_Xp, mul_left_comm, ← Complex.exp_add, show -((Real.arctan σ : ℝ) : ℂ) * I +
      (n76_ss_th : ℂ) * I = ((n76_ss_th - Real.arctan σ : ℝ) : ℂ) * I by push_cast; ring,
      re_ofReal_mul, exp_ofReal_mul_I_re]
    field_simp
  have hare : (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n71_fi a).re = n76_ss_gam σ := hga
  have hε2 : ‖cexp ((Real.arctan σ / 2 : ℝ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have heh : ‖n77_e_eh‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  -- the square roots at the corners
  have hcv : (2 * n77_e_v σ) ^ (1 / 2 : ℂ) =
      ((√(2 * n76_ss_gam σ) : ℝ) : ℂ) * cexp ((Real.arctan σ / 2 : ℝ) * I) :=
    n71_e2_cpow_two_mul (Complex.exp_ne_zero _)
      (n71_e2_cpow_half (by linarith [Real.pi_pos]) (by linarith)) hγ0.le
  have hcX : (2 * n77_e_Xp σ) ^ (1 / 2 : ℂ) = ((n77_e_yp σ : ℝ) : ℂ) * n77_e_eh :=
    n71_e2_cpow_two_mul (Complex.exp_ne_zero _)
      (n71_e2_cpow_half (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)) (by positivity)
  -- the line pieces: `Re(e^{−iφ}ξ(l)) = γ`
  have hline : ∀ ξ₀ ξ₁ : ℂ, (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * ξ₀).re = n76_ss_gam σ →
      (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * ξ₁).re = n76_ss_gam σ → ‖ξ₀‖ ≤ 0.4790 →
      ‖ξ₁‖ ≤ 0.4790 → ∀ l ∈ Icc (0 : ℝ) 1,
      2 * (ξ₀ + l * (ξ₁ - ξ₀)) ∈ slitPlane ∧ 0.0014 ≤ ‖2 * (ξ₀ + l * (ξ₁ - ξ₀))‖ ∧
        ‖2 * (ξ₀ + l * (ξ₁ - ξ₀))‖ ≤ 0.958 ∧
        (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * (ξ₀ + l * (ξ₁ - ξ₀))).re = n76_ss_gam σ := by
    intro ξ₀ ξ₁ h0 h1 n0 n1 l hl
    have hre : (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * (ξ₀ + l * (ξ₁ - ξ₀))).re =
        n76_ss_gam σ := by rw [n77_e_hgp2c_rot_lin, h0, h1]; ring
    obtain ⟨hs, hn⟩ := n77_e_hgp2c_slit2 hcφ hγ0 hre.ge
    have hc := n77_e_hgp2c_norm_comb n0 n1 hl
    refine ⟨hs, by linarith, ?_, hre⟩
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]; linarith
  -- the lifted segments
  have hseg : ∀ sg ξ₀ ξ₁ : ℂ, sg ^ 2 = 1 →
      (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * ξ₀).re = n76_ss_gam σ →
      (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * ξ₁).re = n76_ss_gam σ → ‖ξ₀‖ ≤ 0.4790 →
      ‖ξ₁‖ ≤ 0.4790 →
      (∀ l ∈ Icc (0 : ℝ) 1, n77_e_good σ
        (M.u (sg * (2 * (ξ₀ + l * (ξ₁ - ξ₀))) ^ (1 / 2 : ℂ)))) →
      ‖P (M.u (sg * (2 * ξ₁) ^ (1 / 2 : ℂ))) - P (M.u (sg * (2 * ξ₀) ^ (1 / 2 : ℂ)))‖ ≤
        C₀ * (‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖))) *
          (34 * D) := by
    intro sg ξ₀ ξ₁ hsg h0 h1 n0 n1 hgood
    have hsgn : ‖sg‖ = 1 := by
      have := congrArg norm hsg
      rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    have h01 : ‖ξ₁ - ξ₀‖ ≤ 1 := (norm_sub_le _ _).trans (by linarith)
    refine n77_e_hgp2c_seg M hr hD0 hD hP hsgn h01 fun l hl ↦ ?_
    obtain ⟨hs, h04, h75, hre⟩ := hline ξ₀ ξ₁ h0 h1 n0 n1 l hl
    refine ⟨hs, h04, h75, hgU _ (hgood l hl), hB _ (hgood l hl) ?_⟩
    have hball : sg * (2 * (ξ₀ + l * (ξ₁ - ξ₀))) ^ (1 / 2 : ℂ) ∈ ball (0 : ℂ) (√(2 * ρ)) :=
      mem_ball_zero_iff.2 ((n77_e_hgp2c_norm_sqrt hsgn h75).trans_lt hr)
    rw [n71_gp_g, n77_e_hgp2c_fi_sq M hsg hball, hre]
  -- the four bounded pieces
  have X1 := hvert _ hV2 (by
    rw [n71_gp_g, ← hcX, show (2 * n77_e_Xp σ) ^ (1 / 2 : ℂ) =
      1 * (2 * n77_e_Xp σ) ^ (1 / 2 : ℂ) by ring, n77_e_hgp2c_fi_sq M (by norm_num)
      (mem_ball_zero_iff.2 ((n77_e_hgp2c_norm_sqrt (by simp) (by
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]; linarith)).trans_lt hr)), hXre])
  have X4 := hvert _ hV1 hga
  have X2 := hseg 1 (n77_e_v σ) (n77_e_Xp σ) (by norm_num) hvre hXre (by linarith) hXp
    (fun l hl ↦ by rw [one_mul]; exact hS2 l hl)
  have X3 := hseg (-1) (n71_fi a) (n77_e_v σ) (by norm_num) hare hvre hfa (by linarith)
    (fun l hl ↦ by rw [neg_one_mul]; exact hS1 l hl)
  rw [one_mul, one_mul, hcv, hcX] at X2
  rw [neg_one_mul, neg_one_mul, hMa, hcv] at X3
  -- the three integrals
  have I1 : (∫ x in a..(-(π / 6)),
      n71_e_model (n71_tau t σ) (Real.arctan σ) ((x : ℂ) + (t / 2 : ℝ) * I)) =
      P (((-(π / 6) : ℝ) : ℂ) + (t / 2 : ℝ) * I) - P ((a : ℂ) + (t / 2 : ℝ) * I) := by
    have hzs : ∀ x ∈ [[a, -(π / 6)]], (x : ℂ) + ((t / 2 : ℝ) : ℂ) * I ∈
        {u : ℂ | u + π / 2 ∈ N52.n52_rot_Dphi (Real.arctan σ)} := fun x hx ↦ by
      rw [uIcc_of_le ha] at hx; exact hgU _ (hN1 x hx)
    have h := QSeries.Analytic.integral_eq_prim_sub hP
      (z := fun x : ℝ ↦ (x : ℂ) + ((t / 2 : ℝ) : ℂ) * I) (z' := fun _ ↦ 1)
      (fun x _ ↦ by
        simpa using ((hasDerivAt_id (x : ℂ)).add_const (((t / 2 : ℝ) : ℂ) * I)).comp_ofReal) hzs
      ((hMc.comp (by fun_prop) hzs).mul continuousOn_const)
    simpa only [mul_one] using h
  have I2 : (∫ y in (0 : ℝ)..(n77_e_yp σ),
      n71_e_model (n71_tau t σ) (Real.arctan σ) (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I) *
        deriv M.u (y * n77_e_eh) * n77_e_eh) =
      P (M.u (n77_e_yp σ * n77_e_eh) + (t / 2 : ℝ) * I) -
        P (((-(π / 6) : ℝ) : ℂ) + (t / 2 : ℝ) * I) := by
    have hy0 : 0 ≤ n77_e_yp σ := Real.sqrt_nonneg _
    have h := n77_e_hgp2c_ftc_ray M hP hMc heh (c := ((t / 2 : ℝ) : ℂ) * I)
      (y₀ := 0) (y₁ := n77_e_yp σ)
      (fun y hy ↦ by
        rw [uIcc_of_le hy0] at hy
        rw [abs_of_nonneg hy.1]; linarith [hy.2])
      (fun y hy ↦ by rw [uIcc_of_le hy0] at hy; exact hgU _ (hN2 y hy))
    rw [h, ofReal_zero, zero_mul, M.zero]
  have IL : n77_e_liftI M t σ =
      P (M.u (((√(2 * n76_ss_gam σ) : ℝ) : ℂ) * cexp ((Real.arctan σ / 2 : ℝ) * I))) -
        P (M.u (-(((√(2 * n76_ss_gam σ) : ℝ) : ℂ) * cexp ((Real.arctan σ / 2 : ℝ) * I)))) := by
    have hle : -√(2 * n76_ss_gam σ) ≤ √(2 * n76_ss_gam σ) := by
      linarith [Real.sqrt_nonneg (2 * n76_ss_gam σ)]
    have h := n77_e_hgp2c_ftc_ray M hP hMc hε2 (c := 0)
      (y₀ := -√(2 * n76_ss_gam σ)) (y₁ := √(2 * n76_ss_gam σ))
      (fun y hy ↦ by
        rw [uIcc_of_le hle] at hy
        exact (abs_le.2 hy).trans_lt (hsq.trans_lt hr))
      (fun y hy ↦ by rw [uIcc_of_le hle] at hy; rw [add_zero]; exact hgU _ (hL y hy))
    simp only [add_zero] at h
    rw [n77_e_liftI, h, ofReal_neg, neg_mul]
  rw [I1, I2, IL]
  have e : P (((-(π / 6) : ℝ) : ℂ) + (t / 2 : ℝ) * I) - P ((a : ℂ) + (t / 2 : ℝ) * I) +
      (P (M.u (n77_e_yp σ * n77_e_eh) + (t / 2 : ℝ) * I) -
        P (((-(π / 6) : ℝ) : ℂ) + (t / 2 : ℝ) * I)) -
      (P (M.u (((√(2 * n76_ss_gam σ) : ℝ) : ℂ) * cexp ((Real.arctan σ / 2 : ℝ) * I))) -
        P (M.u (-(((√(2 * n76_ss_gam σ) : ℝ) : ℂ) * cexp ((Real.arctan σ / 2 : ℝ) * I))))) =
      (P (M.u (n77_e_yp σ * n77_e_eh) + (t / 2 : ℝ) * I) -
        P (M.u (n77_e_yp σ * n77_e_eh))) +
      (P (M.u (n77_e_yp σ * n77_e_eh)) -
        P (M.u (((√(2 * n76_ss_gam σ) : ℝ) : ℂ) * cexp ((Real.arctan σ / 2 : ℝ) * I)))) +
      (P (M.u (-(((√(2 * n76_ss_gam σ) : ℝ) : ℂ) * cexp ((Real.arctan σ / 2 : ℝ) * I)))) -
        P (a : ℂ)) -
      (P ((a : ℂ) + (t / 2 : ℝ) * I) - P (a : ℂ)) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
  have := add_le_add (add_le_add (add_le_add X1 X2) X3) X4
  linarith
end MockTheta.N77
