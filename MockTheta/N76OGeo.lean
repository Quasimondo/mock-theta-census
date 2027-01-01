module

public import MockTheta.N76ORay
public import QSeries.Analytic.SectorPLExp
public import QSeries.Analytic.StarPrimitive
public import QSeries.Analytic.SegPrimitiveRay
import Mathlib.Tactic

/-!
# v229 Lemma P297, step 2: the geometry of `𝔏` and `ℭ`

Notation: `x₀ = −π/6`, `e = e^{iπ/12}` (`n76_gp_eth`), `𝔏 = x₀ + eℝ`, `ω = e^{iψ₀}`.

* `n76_o_U = {u : Re u < 3π/2 or Im u > 0}`: in the variable `û = u + π/2` the complement of the
  quadrant `{Re û ≥ 2π, Im û ≤ 0}`, which contains all poles `û = 2πk − 2jτi` (`k ≥ 1`) of `𝔐`
  (Lemma P289 (a) of v227). It is open and star-convex with respect to `i`, so the filled-in
  `𝔐 = n76_Mt τ` has a primitive on it (`n76_o_prim`); segment integrals in `n76_o_U` are
  differences of the primitive (`n76_o_segInt`).
* `n76_o_line_U`: a line `p + dℝ` with `Re d/Im d ≥ 0` lies in `n76_o_U` if it crosses the real
  axis left of `3π/2`.
* The location of `P_±` (Lemma P296 (b)): `P_± − x₀ = a_±e + b_±ω` with `a₊ > 0`, `b₊ > 0`,
  `a₋ < 0`, `b₋ > 0` (`n76_o_coef`, Cramer's rule `n76_o_cfa`, `n76_o_cfb`), so that
  `v = x₀ + a₊e = P₊ − b₊ω` lies on the upper half of `𝔏` and on the line of `Γ₊`, and
  `w = x₀ + a₋e = P₋ − b₋ω` on the lower half of `𝔏` and on `Γ₋` (the vertices of the two sectors
  of the text).
* `n76_o_Lbd`: `|𝔐(x₀ + λe)| ≤ K·e^{−0.05|λ|/ρ}` on `𝔏` (Lemmas P292, P293 of v228, as in
  `n76_lp_Lbound`); growth `A·e^{B(1+‖u‖)²}` of `𝔐` in `Im u ≥ δ > 0` (`n76_o_growth_up`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189
  MockTheta.N71 MockTheta.N75 QSeries.Analytic

/-- `{u : Re u < 3π/2 ∨ Im u > 0}`. -/
def n76_o_U : Set ℂ := {u | u.re < 3 * π / 2 ∨ 0 < u.im}

lemma n76_o_U_open : IsOpen n76_o_U :=
  (isOpen_lt continuous_re continuous_const).union (isOpen_lt continuous_const continuous_im)

lemma n76_o_U_star : StarConvex ℝ I n76_o_U := by
  intro z hz a b ha hb hab
  have hpi := Real.pi_pos
  rcases hz with h | h
  · left
    simp only [Complex.add_re, Complex.smul_re, Complex.I_re, smul_eq_mul, mul_zero, zero_add]
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · rw [← hb0]; simp; linarith
    · nlinarith
  · right
    simp only [Complex.add_im, Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one]
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · rw [← ha0] at hab ⊢; simp at hab; rw [hab]; simp; exact h
    · nlinarith

/-- The poles of `𝔐` are not in `n76_o_U`. -/
lemma n76_o_not_pole {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) (hs : 0 ≤ Real.sin φ)
    {u : ℂ} (hu : u ∈ n76_o_U) : ¬ n76_ia_pole (ρ * cexp (φ * I)) u := by
  rintro ⟨k, j, hk, hku⟩
  have hpi := Real.pi_pos
  have hre : (u + π / 2).re = 2 * π * k + 2 * j * ρ * Real.sin φ := by
    rw [hku, n76_gc_eexp]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_re, sub_im, add_re, add_im,
      re_ofNat, im_ofNat, natCast_re, natCast_im, intCast_re, intCast_im]
    ring
  have him : (u + π / 2).im = -(2 * j * ρ * Real.cos φ) := by
    rw [hku, n76_gc_eexp]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_re, sub_im, add_re, add_im,
      re_ofNat, im_ofNat, natCast_re, natCast_im, intCast_re, intCast_im]
    ring
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 ≤ 2 * (j : ℝ) * ρ * Real.sin φ := by positivity
  have h2 : 0 ≤ 2 * (j : ℝ) * ρ * Real.cos φ := by positivity
  simp only [add_re, add_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im] at hre him
  rcases hu with h | h
  · nlinarith
  · simp at him; linarith

lemma n76_o_Mt_an {ρ φ : ℝ} (hρ : 0 < ρ) (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2) {u : ℂ}
    (hu : u ∈ n76_o_U) : DifferentiableAt ℂ (n76_Mt (ρ * cexp (φ * I))) u := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hτr : 0 < (ρ * cexp (φ * I) : ℂ).re := by rw [n76_gc_tau_re rfl]; positivity
  exact ((n76_P289a hτr).2.2.1 u (n76_o_not_pole hρ hc hs hu)).2.1.differentiableAt

/-- The primitive of `𝔐` on `n76_o_U`. -/
lemma n76_o_prim {ρ φ : ℝ} (hρ : 0 < ρ) (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2) :
    ∃ F : ℂ → ℂ, ∀ z ∈ n76_o_U, HasDerivAt F (n76_Mt (ρ * cexp (φ * I)) z) z :=
  exists_primitive_of_starConvex n76_o_U_open n76_o_U_star fun z hz ↦
    (n76_o_Mt_an hρ hφ1 hφ2 hz).differentiableWithinAt

/-- Segment integrals in `n76_o_U`. -/
lemma n76_o_segInt {f F : ℂ → ℂ} (hF : ∀ z ∈ n76_o_U, HasDerivAt F (f z) z)
    (hf : ∀ z ∈ n76_o_U, ContinuousAt f z) {a c : ℂ}
    (hs : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → a + t * (c - a) ∈ n76_o_U) :
    segInt f a c = F c - F a := by
  rw [segInt]
  have h := integral_eq_prim_sub (f := f) (F := F) (U := n76_o_U) hF
    (z := fun t : ℝ ↦ a + t * (c - a)) (z' := fun _ ↦ c - a) (a := 0) (b := 1)
    (fun t _ ↦ by
      have := ((hasDerivAt_id (t : ℂ)).mul_const (c - a)).const_add a
      simpa using this.comp_ofReal)
    (fun t ht ↦ hs t (by rwa [uIcc_of_le zero_le_one] at ht))
    (fun t ht ↦ (ContinuousAt.comp (x := t) (hf _ (hs t (by rwa [uIcc_of_le zero_le_one] at ht)))
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ a + (t : ℂ) * (c - a)) t)).continuousWithinAt.mul
      continuousWithinAt_const)
  simpa using h

/-- A line `p + dℝ` with `Re d/Im d ≥ 0` crossing `ℝ` left of `3π/2` lies in `n76_o_U`. -/
lemma n76_o_line_U {p d : ℂ} (hd : d.im ≠ 0) (hk : 0 ≤ d.re / d.im)
    (hX : p.re - p.im * (d.re / d.im) < 3 * π / 2) (r : ℝ) : p + r * d ∈ n76_o_U := by
  by_cases h : 0 < (p + r * d).im
  · exact Or.inr h
  left
  push_neg at h
  have e : (p + r * d).re = p.re - p.im * (d.re / d.im) + (p + r * d).im * (d.re / d.im) := by
    simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul]
    field_simp
    ring
  rw [e]
  nlinarith

/-! ### The directions -/

lemma n76_o_om_re : n76_nl_om.re = Real.cos n76_nl_psi := exp_ofReal_mul_I_re _
lemma n76_o_om_im : n76_nl_om.im = Real.sin n76_nl_psi := exp_ofReal_mul_I_im _

lemma n76_o_cos_pos : 0 < Real.cos n76_nl_psi := by
  have := n76_nl_psi_lt; have := n76_nl_psi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

lemma n76_o_sin_eq : Real.sin n76_nl_psi = 5 / 2 * Real.cos n76_nl_psi := by
  rw [n76_nl_psi, Real.sin_arctan, Real.cos_arctan]; ring

lemma n76_o_om_k : n76_nl_om.re / n76_nl_om.im = 2 / 5 := by
  rw [n76_o_om_re, n76_o_om_im, n76_o_sin_eq]
  field_simp [n76_o_cos_pos.ne']

lemma n76_o_e_re : n76_gp_eth.re = Real.cos (π / 12) := exp_ofReal_mul_I_re _
lemma n76_o_e_im : n76_gp_eth.im = Real.sin (π / 12) := exp_ofReal_mul_I_im _

lemma n76_o_trig12 : 0.9657 ≤ Real.cos (π / 12) ∧ Real.cos (π / 12) ≤ 1 ∧
    0.2573 ≤ Real.sin (π / 12) ∧ Real.sin (π / 12) ≤ 0.2619 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hp : 0 < π / 12 := by positivity
  refine ⟨?_, Real.cos_le_one _, ?_, ?_⟩
  · have := Real.one_sub_sq_div_two_le_cos (x := π / 12)
    nlinarith
  · have := Real.sin_gt_sub_cube hp
    have h3 : (π / 12) ^ 3 / 6 ≤ 0.0031 := by
      have : π / 12 ≤ 0.2619 := by linarith
      have : (π / 12) ^ 3 ≤ 0.2619 ^ 3 := by gcongr
      norm_num at this ⊢; linarith
    linarith
  · have := Real.sin_le hp.le; linarith

/-! ### Coefficients of `P_± − x₀` -/

/-- The coefficient of `e` (Cramer's rule). -/
def n76_o_cfa (z : ℂ) : ℝ :=
  (z.re * n76_nl_om.im - z.im * n76_nl_om.re) /
    (n76_gp_eth.re * n76_nl_om.im - n76_gp_eth.im * n76_nl_om.re)

/-- The coefficient of `ω`. -/
def n76_o_cfb (z : ℂ) : ℝ :=
  (n76_gp_eth.re * z.im - n76_gp_eth.im * z.re) /
    (n76_gp_eth.re * n76_nl_om.im - n76_gp_eth.im * n76_nl_om.re)

lemma n76_o_D_pos : 0 < n76_gp_eth.re * n76_nl_om.im - n76_gp_eth.im * n76_nl_om.re := by
  rw [n76_o_e_re, n76_o_e_im, n76_o_om_re, n76_o_om_im, n76_o_sin_eq]
  obtain ⟨h1, -, -, h4⟩ := n76_o_trig12
  have := n76_o_cos_pos
  nlinarith

lemma n76_o_decomp (z : ℂ) :
    z = (n76_o_cfa z : ℂ) * n76_gp_eth + (n76_o_cfb z : ℂ) * n76_nl_om := by
  have hD : n76_nl_om.im * n76_gp_eth.re - n76_nl_om.re * n76_gp_eth.im ≠ 0 := by
    have := n76_o_D_pos; intro h; linarith
  apply Complex.ext <;> simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, n76_o_cfa,
    n76_o_cfb] <;> field_simp <;> ring

/-- The location of `P_±` from Lemma P296 (b). -/
lemma n76_o_coef (hb : ‖n76_o_Pp + π / 2 - (1.929986432176 + 0.374690687491 * I)‖ ≤ 1e-6 ∧
      ‖n76_o_Pm + π / 2 - (0.151106926803 - 0.168042783355 * I)‖ ≤ 1e-6) :
    0 < n76_o_cfa (n76_o_Pp + π / 6) ∧ n76_o_cfa (n76_o_Pp + π / 6) ≤ 1.2 ∧
    0 < n76_o_cfb (n76_o_Pp + π / 6) ∧
    n76_o_cfa (n76_o_Pm + π / 6) < 0 ∧ -1.2 ≤ n76_o_cfa (n76_o_Pm + π / 6) ∧
    0 < n76_o_cfb (n76_o_Pm + π / 6) ∧
    (n76_o_Pp.re - n76_o_Pp.im * (2 / 5) < 3 * π / 2) ∧
    (n76_o_Pm.re - n76_o_Pm.im * (2 / 5) < 3 * π / 2) := by
  obtain ⟨hp, hm⟩ := hb
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have r1 := (abs_re_le_norm _).trans hp
  have i1 := (abs_im_le_norm _).trans hp
  have r2 := (abs_re_le_norm _).trans hm
  have i2 := (abs_im_le_norm _).trans hm
  simp only [sub_re, add_re, sub_im, add_im, mul_re, mul_im, I_re, I_im, div_ofNat_re,
    div_ofNat_im, ofReal_re, ofReal_im] at r1 i1 r2 i2
  norm_num at r1 i1 r2 i2
  rw [abs_le] at r1 i1 r2 i2
  have hD := n76_o_D_pos
  obtain ⟨c1, c2, s1, s2⟩ := n76_o_trig12
  have hc := n76_o_cos_pos
  have hD' : n76_gp_eth.re * n76_nl_om.im - n76_gp_eth.im * n76_nl_om.re =
      Real.cos n76_nl_psi * (5 / 2 * Real.cos (π / 12) - Real.sin (π / 12)) := by
    rw [n76_o_e_re, n76_o_e_im, n76_o_om_re, n76_o_om_im, n76_o_sin_eq]; ring
  have hre : ∀ z : ℂ, (z + π / 6).re = z.re + π / 6 := fun z ↦ by simp
  have him : ∀ z : ℂ, (z + π / 6).im = z.im := fun z ↦ by simp
  have hA : ∀ z : ℂ, n76_o_cfa z = (5 / 2 * z.re - z.im) /
      (5 / 2 * Real.cos (π / 12) - Real.sin (π / 12)) := fun z ↦ by
    rw [n76_o_cfa, hD', n76_o_om_re, n76_o_om_im, n76_o_sin_eq]
    field_simp
  have hB : ∀ z : ℂ, n76_o_cfb z = (Real.cos (π / 12) * z.im - Real.sin (π / 12) * z.re) /
      (n76_gp_eth.re * n76_nl_om.im - n76_gp_eth.im * n76_nl_om.re) := fun z ↦ by
    rw [n76_o_cfb, n76_o_e_re, n76_o_e_im]
  have hden : 2.1 ≤ 5 / 2 * Real.cos (π / 12) - Real.sin (π / 12) := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA, hre, him]; exact div_pos (by linarith) (by linarith)
  · rw [hA, hre, him, div_le_iff₀ (by linarith)]; nlinarith
  · rw [hB, hre, him]; exact div_pos (by nlinarith) hD
  · rw [hA, hre, him]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · rw [hA, hre, him, le_div_iff₀ (by linarith)]; nlinarith
  · rw [hB, hre, him]; exact div_pos (by nlinarith) hD
  · linarith
  · linarith

/-! ### Bounds for `𝔐` on `𝔏` and growth in the upper half-plane -/

/-- `|𝔐(x₀ + λe)| ≤ K·e^{−0.05|λ|/ρ}` on `𝔏`. -/
lemma n76_o_Lbd {ρ φ : ℝ} (hρ : 0 < ρ) (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ l : ℝ,
      ‖n76_Mt (ρ * cexp (φ * I)) (-(π / 6) + l * n76_gp_eth)‖ ≤
        K * Real.exp (-(0.05 / ρ * |l|)) := by
  obtain ⟨K, hK, hb⟩ := n76_lp_Lbound hρ hφ1 hφ2
  exact ⟨K, hK, fun l ↦ by rw [n76_lp_MG hρ hφ1 hφ2 _ (n76_lu_mem_S l)]; exact hb l⟩

/-- `|z̃₀| ≤ e^{(2π/ρ)(1+‖u‖)²}`. -/
lemma n76_o_zt_le {ρ φ : ℝ} (hρ : 0 < ρ) (u : ℂ) :
    ‖n76_zt (ρ * cexp (φ * I)) u‖ ≤ Real.exp (2 * π / ρ * (1 + ‖u‖) ^ 2) := by
  have hpi := Real.pi_pos
  rw [n76_zt, norm_exp]
  refine Real.exp_le_exp.2 ?_
  rw [show -(↑π * (u + ↑π / 2)) / (ρ * cexp (φ * I)) =
    ((-π : ℝ) : ℂ) * ((u + π / 2) / (ρ * cexp (φ * I))) by push_cast; ring, re_ofReal_mul]
  have h1 := n76_gc_abs_re_div hρ (φ := φ) rfl (u + π / 2)
  have h2 : ‖u + π / 2‖ ≤ 2 * (1 + ‖u‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpi.le]
    simp only [Complex.norm_ofNat]; linarith [Real.pi_lt_four, norm_nonneg u]
  have h3 : 1 + ‖u‖ ≤ (1 + ‖u‖) ^ 2 := by nlinarith [norm_nonneg u]
  have h4 : ‖u + π / 2‖ / ρ ≤ 2 * (1 + ‖u‖) ^ 2 / ρ := by gcongr; linarith
  have h5 : -π * ((u + ↑π / 2) / (ρ * cexp (φ * I))).re ≤ π * (‖u + π / 2‖ / ρ) := by
    nlinarith [neg_abs_le ((u + ↑π / 2) / (ρ * cexp (φ * I))).re]
  calc -π * ((u + ↑π / 2) / (ρ * cexp (φ * I))).re ≤ π * (‖u + π / 2‖ / ρ) := h5
    _ ≤ π * (2 * (1 + ‖u‖) ^ 2 / ρ) := by gcongr
    _ = _ := by ring

/-- Growth of `𝔐` in `Im u ≥ δ > 0`. -/
lemma n76_o_growth_up {ρ φ : ℝ} (hρ : 0 < ρ) (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2) {δ : ℝ}
    (hδ : 0 < δ) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ u : ℂ, δ ≤ u.im →
      ‖n76_Mt (ρ * cexp (φ * I)) u‖ ≤ A * Real.exp (B * (1 + ‖u‖) ^ 2) := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hτr : 0 < (ρ * cexp (φ * I) : ℂ).re := by rw [n76_gc_tau_re rfl]; positivity
  obtain ⟨A, B, hA, hB, hg⟩ := n76_gc_growth hρ hc rfl hδ
  refine ⟨A, B + 2 * π / ρ, hA, by positivity, fun u hu ↦ ?_⟩
  have hdist : ∀ k : ℤ, ∀ j : ℕ,
      δ ≤ ‖u + π / 2 - (2 * π * k - 2 * j * (ρ * cexp (φ * I)) * I)‖ := by
    intro k j
    refine le_trans ?_ (abs_im_le_norm _)
    have him : (u + π / 2 - (2 * π * k - 2 * j * (ρ * cexp (φ * I)) * I)).im =
        u.im + 2 * j * ρ * Real.cos φ := by
      rw [n76_gc_eexp]
      simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_re, sub_im, add_re, add_im,
        re_ofNat, im_ofNat, natCast_re, natCast_im, intCast_re, intCast_im, div_ofNat_im]
      ring
    rw [him]
    have : 0 ≤ 2 * (j : ℝ) * ρ * Real.cos φ := by positivity
    rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨hz, hN⟩ := hg u hdist
  have hNt : n76_Nt (ρ * cexp (φ * I)) u = n76_N (ρ * cexp (φ * I)) u :=
    ((n76_P289a hτr).2.2.2 u hz).1
  rw [n76_Mt, norm_mul, hNt]
  calc ‖n76_zt (ρ * cexp (φ * I)) u‖ * ‖n76_N (ρ * cexp (φ * I)) u‖
      ≤ Real.exp (2 * π / ρ * (1 + ‖u‖) ^ 2) * (A * Real.exp (B * (1 + ‖u‖) ^ 2)) := by
        gcongr; exact n76_o_zt_le hρ u
    _ = _ := by rw [add_mul, Real.exp_add]; ring

end MockTheta.N76
