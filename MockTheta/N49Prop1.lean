module

public import MockTheta.Clausen
public import MockTheta.Z8P300d
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# v15 Proposition 1: the descent inequality along admissible straight contours

Notation of `docs/addendum-v15.md` §1.1–1.2, parametrised by `β = arg b` and the contour angle
`δ` (admissible: `0 < δ`, `|β| + δ < π/2`); `θ = 2β − π/2`, `α = β − δ`, `γ = β + δ`. On the
left half of the contour `w = −ρ·e^{iα}`, on the right half `w = ρ·e^{iα}` (`ρ ≥ 0`), and

* `G(w) = −w²/2 + Li₂(−e^w) + π²/12` (left), `G(w) = −w² − Li₂(−e^{−w}) − π²/12` (right),
  with `Li₂ = V210.Li2` (the series, on the closed unit disc);
* `ℓ = ∫₀¹ log(1 + e^{λw}) dλ` (left), `ℓ = ∫₀¹ log(1 + e^{−λw}) dλ` (right);
* `ψ = Re(e^{−iθ}·G(w)) − π·ρ·cos γ`.

Results: (i) `n49_prop1_i_left`, `n49_prop1_i_right` (exact formulas), (ii) `n49_prop1_ii_left`,
`n49_prop1_ii_right` (bounds on `ℓ`), (iii) `n49_prop1_iii_left`, `n49_prop1_iii_right`
(descent), (iv) `n49_prop1_iv` (`κ ≥ 0.185` for `δ = 10°`, `−60° ≤ β ≤ 50°`); all together in
`n49_prop1`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N49

open MockTheta.V189

/-- Admissible parameters: `0 < δ` and `|β| + δ < π/2`. -/
def n49_adm (β δ : ℝ) : Prop := 0 < δ ∧ |β| + δ < π / 2

/-- The left half of the contour: `w = −ρ·e^{iα}`. -/
def n49_wL (ρ α : ℝ) : ℂ := -(ρ : ℂ) * cexp (α * I)

/-- The right half of the contour: `w = ρ·e^{iα}`. -/
def n49_wR (ρ α : ℝ) : ℂ := (ρ : ℂ) * cexp (α * I)

/-- `G` on the left half, `Re w ≤ 0`. -/
def n49_GL (w : ℂ) : ℂ := -w ^ 2 / 2 + V210.Li2 (-cexp w) + (π : ℂ) ^ 2 / 12

/-- `G` on the right half, `Re w ≥ 0`. -/
def n49_GR (w : ℂ) : ℂ := -w ^ 2 - V210.Li2 (-cexp (-w)) - (π : ℂ) ^ 2 / 12

/-- `ℓ` on the left half: `∫₀¹ log(1 + e^{λw}) dλ`. -/
def n49_ellL (w : ℂ) : ℂ := ∫ x in (0 : ℝ)..1, Complex.log (1 + cexp (x * w))

/-- `ℓ` on the right half: `∫₀¹ log(1 + e^{−λw}) dλ`. -/
def n49_ellR (w : ℂ) : ℂ := ∫ x in (0 : ℝ)..1, Complex.log (1 + cexp (-(x * w)))

/-- The leading exponent `ψ = Re(e^{−iθ}·G) − π·ρ·cos γ` with `θ = 2β − π/2`, `γ = β + δ`. -/
def n49_psi (β δ ρ : ℝ) (G : ℂ) : ℝ :=
  (cexp (-((2 * β - π / 2 : ℝ) : ℂ) * I) * G).re - π * ρ * Real.cos (β + δ)

/-- `λ_α = ln(1 − e^{−(π/2)·cot|α|})` for `α ≠ 0`, `λ₀ = 0`. -/
def n49_lam (α : ℝ) : ℝ :=
  if α = 0 then 0 else Real.log (1 - Real.exp (-(π / 2 * (Real.cos |α| / Real.sin |α|))))

/-- `κ = (π/2)·cos γ − max(ln 2, −λ_α)·|sin γ|`. -/
def n49_kappa (β δ : ℝ) : ℝ :=
  π / 2 * Real.cos (β + δ) - max (Real.log 2) (-n49_lam (β - δ)) * |Real.sin (β + δ)|

/-! ### The fundamental theorem of calculus along the segment -/

lemma n49_one_add_exp_re_pos {u : ℂ} (hu : u = 0 ∨ u.re < 0) : 0 < (1 + cexp u).re := by
  rcases hu with h | h
  · simp [h]
  · have h1 : ‖cexp u‖ < 1 := by rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.2 h
    have h2 := Complex.abs_re_le_norm (cexp u)
    rw [add_re, one_re]
    linarith [neg_abs_le (cexp u).re]

lemma n49_smul_cond {v : ℂ} (hv : v = 0 ∨ v.re < 0) {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) * v = 0 ∨ ((x : ℂ) * v).re < 0 := by
  rcases hv with h | h
  · left; simp [h]
  rcases hx.eq_or_lt with h0 | h0
  · left; simp [← h0]
  · right; simp only [re_ofReal_mul]; exact mul_neg_of_pos_of_neg h0 h

lemma n49_mem_slit {u : ℂ} (hu : u = 0 ∨ u.re < 0) : 1 + cexp u ∈ slitPlane :=
  Or.inl (n49_one_add_exp_re_pos hu)

lemma n49_mem_Ud {u : ℂ} (hu : u = 0 ∨ u.re < 0) : -cexp u ∈ Uslit := by
  change 1 - -cexp u ∈ slitPlane
  rw [sub_neg_eq_add]; exact n49_mem_slit hu

lemma n49_norm_le {u : ℂ} (hu : u = 0 ∨ u.re < 0) : ‖-cexp u‖ ≤ 1 := by
  rw [norm_neg, Complex.norm_exp]
  rcases hu with h | h
  · simp [h]
  · exact (Real.exp_lt_one_iff.2 h).le

lemma n49_ne_one {u : ℂ} (hu : u = 0 ∨ u.re < 0) : -cexp u ≠ 1 := fun h ↦ by
  have : (1 : ℂ) - -cexp u ∈ slitPlane := n49_mem_Ud hu
  rw [h, sub_self] at this; exact slitPlane_ne_zero this rfl

lemma n49_hasDerivAt {v : ℂ} (hv : v = 0 ∨ v.re < 0) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ ↦ Li2c (-cexp (y * v)))
      (-v * Complex.log (1 + cexp (x * v))) x := by
  have hc := n49_smul_cond hv hx
  have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * v) (1 * v) x :=
    ((hasDerivAt_id x).ofReal_comp).mul_const v
  have h2 := ((h1.cexp).neg)
  have h3 := (hasDerivAt_Li2c (n49_mem_Ud hc)).comp x h2
  have hne : -cexp (x * v) ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  rw [fL_eq hne, sub_neg_eq_add] at h3
  refine h3.congr_deriv ?_
  field_simp

lemma n49_continuousOn {v : ℂ} (hv : v = 0 ∨ v.re < 0) :
    ContinuousOn (fun x : ℝ ↦ Complex.log (1 + cexp (x * v))) (Icc 0 1) := by
  refine ContinuousOn.clog (by fun_prop) fun x hx ↦ ?_
  exact n49_mem_slit (n49_smul_cond hv hx.1)

/-- The segment integral: `Li₂(−e^v) + π²/12 = −v·∫₀¹ log(1 + e^{λv}) dλ` for `v = 0` or
`Re v < 0`. -/
theorem n49_ftc {v : ℂ} (hv : v = 0 ∨ v.re < 0) :
    V210.Li2 (-cexp v) + (π : ℂ) ^ 2 / 12 =
      -v * ∫ x in (0 : ℝ)..1, Complex.log (1 + cexp (x * v)) := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ -v * Complex.log (1 + cexp (x * v)))
      MeasureTheory.volume 0 1 :=
    ((n49_continuousOn hv).const_smul (-v)).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x hx ↦ n49_hasDerivAt hv (by rw [uIcc_of_le zero_le_one] at hx; exact hx.1)) hint
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc]
  have hv1 : -cexp ((1 : ℝ) * v) = -cexp v := by simp
  have h0 : -cexp (((0 : ℝ) : ℂ) * v) = -1 := by simp
  simp only [hv1, h0]
  rw [Li2c_eq_Li2 (n49_norm_le hv) (n49_ne_one hv),
    Li2c_eq_Li2 (by simp) (by norm_num), MockTheta.Z8.z8_Li2_neg_one]
  ring

/-! ### (i) The exact formula -/

lemma n49_cos_pos {β δ : ℝ} (h : n49_adm β δ) : 0 < Real.cos (β - δ) ∧ 0 < Real.cos (β + δ) := by
  obtain ⟨hδ, hb⟩ := h
  have h1 := neg_abs_le β
  have h2 := le_abs_self β
  constructor <;> refine Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

lemma n49_wL_re (ρ α : ℝ) : (n49_wL ρ α).re = -(ρ * Real.cos α) := by
  simp [n49_wL, Complex.exp_ofReal_mul_I_re]

lemma n49_wL_cond {ρ α : ℝ} (hρ : 0 ≤ ρ) (hc : 0 < Real.cos α) :
    n49_wL ρ α = 0 ∨ (n49_wL ρ α).re < 0 := by
  rcases hρ.eq_or_lt with h | h
  · left; simp [n49_wL, ← h]
  · right; rw [n49_wL_re]; nlinarith

lemma n49_neg_wR (ρ α : ℝ) : -n49_wR ρ α = n49_wL ρ α := by
  simp [n49_wR, n49_wL]

lemma n49_ellR_eq (ρ α : ℝ) : n49_ellR (n49_wR ρ α) = n49_ellL (n49_wL ρ α) := by
  simp only [n49_ellR, n49_ellL, ← n49_neg_wR, mul_neg]

lemma n49_G_left {ρ α : ℝ} (hρ : 0 ≤ ρ) (hc : 0 < Real.cos α) :
    n49_GL (n49_wL ρ α) = -(n49_wL ρ α) ^ 2 / 2 - n49_wL ρ α * n49_ellL (n49_wL ρ α) := by
  have := n49_ftc (n49_wL_cond hρ hc)
  unfold n49_GL n49_ellL
  rw [add_assoc, this]; ring

lemma n49_G_right {ρ α : ℝ} (hρ : 0 ≤ ρ) (hc : 0 < Real.cos α) :
    n49_GR (n49_wR ρ α) = -(n49_wR ρ α) ^ 2 - n49_wR ρ α * n49_ellR (n49_wR ρ α) := by
  have := n49_ftc (n49_wL_cond hρ hc)
  rw [n49_ellR_eq]
  unfold n49_GR n49_ellL
  rw [n49_neg_wR, sub_sub, this, ← n49_neg_wR]; ring

lemma n49_rot1 (β δ : ℝ) : cexp (-((2 * β - π / 2 : ℝ) : ℂ) * I) * cexp ((β - δ : ℝ) * I) =
    cexp ((π / 2 - (β + δ) : ℝ) * I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma n49_rot2 (β δ : ℝ) : cexp (-((2 * β - π / 2 : ℝ) : ℂ) * I) * cexp ((β - δ : ℝ) * I) ^ 2 =
    cexp ((π / 2 - 2 * δ : ℝ) * I) := by
  rw [sq, ← mul_assoc, n49_rot1, ← Complex.exp_add]; congr 1; push_cast; ring

lemma n49_psi_left_formula (β δ ρ : ℝ) (ℓ : ℂ) :
    n49_psi β δ ρ (-(n49_wL ρ (β - δ)) ^ 2 / 2 - n49_wL ρ (β - δ) * ℓ) =
      ρ * (-(π + ℓ.im) * Real.cos (β + δ) + ℓ.re * Real.sin (β + δ) -
        ρ / 2 * Real.sin (2 * δ)) := by
  set E := cexp (-((2 * β - π / 2 : ℝ) : ℂ) * I)
  set e := cexp ((β - δ : ℝ) * I)
  have h : E * (-(n49_wL ρ (β - δ)) ^ 2 / 2 - n49_wL ρ (β - δ) * ℓ) =
      -((ρ ^ 2 : ℝ) : ℂ) / 2 * (E * e ^ 2) + (ρ : ℂ) * (E * e) * ℓ := by
    simp only [n49_wL, e]; push_cast; ring
  unfold n49_psi
  rw [h, n49_rot1, n49_rot2]
  simp only [add_re, mul_re, neg_re, div_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, ofReal_re, ofReal_im, neg_im, div_im, mul_im]
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub]
  norm_num
  ring

lemma n49_psi_right_formula (β δ ρ : ℝ) (ℓ : ℂ) :
    n49_psi β δ ρ (-(n49_wR ρ (β - δ)) ^ 2 - n49_wR ρ (β - δ) * ℓ) =
      ρ * (-(π - ℓ.im) * Real.cos (β + δ) - ℓ.re * Real.sin (β + δ) -
        ρ * Real.sin (2 * δ)) := by
  set E := cexp (-((2 * β - π / 2 : ℝ) : ℂ) * I)
  set e := cexp ((β - δ : ℝ) * I)
  have h : E * (-(n49_wR ρ (β - δ)) ^ 2 - n49_wR ρ (β - δ) * ℓ) =
      -((ρ ^ 2 : ℝ) : ℂ) * (E * e ^ 2) - (ρ : ℂ) * (E * e) * ℓ := by
    simp only [n49_wR, e]; push_cast; ring
  unfold n49_psi
  rw [h, n49_rot1, n49_rot2]
  simp only [sub_re, mul_re, neg_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, ofReal_re, ofReal_im, neg_im, mul_im]
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub]
  norm_num
  ring

/-- **Proposition 1 (i), left half**: `G(w) = −w²/2 − w·ℓ` and
`ψ = ρ·(−(π + Y)·cos γ + X·sin γ − (ρ/2)·sin 2δ)`, `ℓ = X + iY`. -/
theorem n49_prop1_i_left {β δ ρ : ℝ} (h : n49_adm β δ) (hρ : 0 ≤ ρ) :
    let w := n49_wL ρ (β - δ)
    let ℓ := n49_ellL w
    n49_GL w = -w ^ 2 / 2 - w * ℓ ∧
      n49_psi β δ ρ (n49_GL w) = ρ * (-(π + ℓ.im) * Real.cos (β + δ) +
        ℓ.re * Real.sin (β + δ) - ρ / 2 * Real.sin (2 * δ)) := by
  intro w ℓ
  have hG := n49_G_left hρ (n49_cos_pos h).1
  exact ⟨hG, by rw [hG]; exact n49_psi_left_formula β δ ρ ℓ⟩

/-- **Proposition 1 (i), right half**: `G(w) = −w² − w·ℓ` and
`ψ = ρ·(−(π − Y)·cos γ − X·sin γ − ρ·sin 2δ)`, `ℓ = X + iY`. -/
theorem n49_prop1_i_right {β δ ρ : ℝ} (h : n49_adm β δ) (hρ : 0 ≤ ρ) :
    let w := n49_wR ρ (β - δ)
    let ℓ := n49_ellR w
    n49_GR w = -w ^ 2 - w * ℓ ∧
      n49_psi β δ ρ (n49_GR w) = ρ * (-(π - ℓ.im) * Real.cos (β + δ) -
        ℓ.re * Real.sin (β + δ) - ρ * Real.sin (2 * δ)) := by
  intro w ℓ
  have hG := n49_G_right hρ (n49_cos_pos h).1
  exact ⟨hG, by rw [hG]; exact n49_psi_right_formula β δ ρ ℓ⟩

/-! ### (ii) Bounds on `ℓ` -/

lemma n49_lam_nonpos {α : ℝ} (hα : |α| < π / 2) : n49_lam α ≤ 0 := by
  unfold n49_lam
  split_ifs with h0
  · exact le_rfl
  have hc : 0 ≤ Real.cos |α| :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg α, Real.pi_pos], hα.le⟩
  have hs : 0 ≤ Real.sin |α| :=
    Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg α) (by linarith [Real.pi_pos])
  have hX : 0 ≤ π / 2 * (Real.cos |α| / Real.sin |α|) := by positivity
  apply Real.log_nonpos
  · linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hX)]
  · linarith [Real.exp_pos (-(π / 2 * (Real.cos |α| / Real.sin |α|)))]

lemma n49_abs_sin {α : ℝ} (hα : |α| ≤ π) : |Real.sin α| = Real.sin |α| := by
  rcases le_or_gt 0 α with h | h
  · rw [abs_of_nonneg h] at hα ⊢
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hα)
  · rw [abs_of_neg h] at hα ⊢
    rw [Real.sin_neg]
    have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -α) hα
    rw [Real.sin_neg] at this
    exact abs_of_nonpos (by linarith)

/-- The pointwise bounds of (ii): for `z = e^u` with `u = −t·e^{iα}`, `t ≥ 0`, `|α| < π/2`:
`|arg(1 + z)| ≤ π/2` and `λ_α ≤ log|1 + z| ≤ ln 2`. -/
lemma n49_pt {α t : ℝ} {u : ℂ} (ht : 0 ≤ t) (hα : |α| < π / 2) (hre : u.re = -(t * Real.cos α))
    (him : u.im = -(t * Real.sin α)) :
    |(Complex.log (1 + cexp u)).im| ≤ π / 2 ∧ n49_lam α ≤ (Complex.log (1 + cexp u)).re ∧
      (Complex.log (1 + cexp u)).re ≤ Real.log 2 := by
  have hcα : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le α], by linarith [le_abs_self α]⟩
  have hn : ‖cexp u‖ = Real.exp (-(t * Real.cos α)) := by rw [Complex.norm_exp, hre]
  have hn1 : ‖cexp u‖ ≤ 1 := by rw [hn]; exact Real.exp_le_one_iff.2 (by nlinarith)
  have hre1 : (cexp u).re = Real.exp (-(t * Real.cos α)) * Real.cos (t * Real.sin α) := by
    rw [Complex.exp_re, hre, him, Real.cos_neg]
  have hab := Complex.abs_re_le_norm (cexp u)
  have hz0 : 0 ≤ (1 + cexp u).re := by
    rw [add_re, one_re]; linarith [neg_abs_le (cexp u).re]
  have hnorm2 : ‖1 + cexp u‖ ≤ 2 := by
    calc ‖1 + cexp u‖ ≤ ‖(1 : ℂ)‖ + ‖cexp u‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.log_im]; exact abs_arg_le_pi_div_two_iff.2 hz0
  · rw [Complex.log_re]
    by_cases hc : 0 ≤ Real.cos (t * Real.sin α)
    · have h1 : 1 ≤ ‖1 + cexp u‖ := by
        have h2 := Complex.re_le_norm (1 + cexp u)
        rw [add_re, one_re, hre1] at h2
        have : 0 ≤ Real.exp (-(t * Real.cos α)) * Real.cos (t * Real.sin α) :=
          mul_nonneg (Real.exp_pos _).le hc
        linarith
      exact (n49_lam_nonpos hα).trans (Real.log_nonneg h1)
    · rw [not_le] at hc
      have hα0 : α ≠ 0 := by
        rintro rfl; simp at hc; linarith
      have hsa := n49_abs_sin (α := α) (by linarith [Real.pi_pos])
      have hsin : π / 2 < t * Real.sin |α| := by
        by_contra hle
        rw [not_lt] at hle
        have habs : |t * Real.sin α| ≤ π / 2 := by
          rw [abs_mul, abs_of_nonneg ht, hsa]; exact hle
        exact (not_le.2 hc) (Real.cos_nonneg_of_mem_Icc ⟨(abs_le.1 habs).1, (abs_le.1 habs).2⟩)
      have hs : 0 < Real.sin |α| :=
        Real.sin_pos_of_pos_of_lt_pi (abs_pos.2 hα0) (by linarith [Real.pi_pos])
      have hc' : 0 < Real.cos |α| := by rw [Real.cos_abs]; exact hcα
      have hX : π / 2 * (Real.cos |α| / Real.sin |α|) < t * Real.cos α := by
        rw [← Real.cos_abs α, ← mul_div_assoc, div_lt_iff₀ hs]
        nlinarith
      have hXpos : 0 < π / 2 * (Real.cos |α| / Real.sin |α|) := by positivity
      have hlt : ‖cexp u‖ < Real.exp (-(π / 2 * (Real.cos |α| / Real.sin |α|))) := by
        rw [hn]; exact Real.exp_lt_exp.2 (by linarith)
      have hpos : 0 < 1 - Real.exp (-(π / 2 * (Real.cos |α| / Real.sin |α|))) := by
        linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 hXpos)]
      have htri : 1 - ‖cexp u‖ ≤ ‖1 + cexp u‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-cexp u)
        simpa [sub_neg_eq_add] using this
      unfold n49_lam
      simp only [hα0, ↓reduceIte]
      exact Real.log_le_log hpos (by linarith)
  · rw [Complex.log_re]
    rcases (norm_nonneg (1 + cexp u)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact (Real.log_pos one_lt_two).le
    · exact Real.log_le_log h0 hnorm2

lemma n49_wL_im (ρ α : ℝ) : (n49_wL ρ α).im = -(ρ * Real.sin α) := by
  simp [n49_wL, Complex.exp_ofReal_mul_I_im]

lemma n49_ell_bounds {ρ α : ℝ} (hρ : 0 ≤ ρ) (hα : |α| < π / 2) :
    |(n49_ellL (n49_wL ρ α)).im| ≤ π / 2 ∧ n49_lam α ≤ (n49_ellL (n49_wL ρ α)).re ∧
      (n49_ellL (n49_wL ρ α)).re ≤ Real.log 2 := by
  have hcα : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le α], by linarith [le_abs_self α]⟩
  have hcont := n49_continuousOn (n49_wL_cond hρ hcα)
  set f := fun x : ℝ ↦ Complex.log (1 + cexp (x * n49_wL ρ α))
  have hint : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, |(f x).im| ≤ π / 2 ∧ n49_lam α ≤ (f x).re ∧
      (f x).re ≤ Real.log 2 := fun x hx ↦
    n49_pt (t := x * ρ) (mul_nonneg hx.1 hρ) hα
      (by rw [re_ofReal_mul, n49_wL_re]; ring) (by rw [im_ofReal_mul, n49_wL_im]; ring)
  have hre : (n49_ellL (n49_wL ρ α)).re = ∫ x in (0 : ℝ)..1, (f x).re :=
    (intervalIntegral.intervalIntegral_re hint).symm
  have him : (n49_ellL (n49_wL ρ α)).im = ∫ x in (0 : ℝ)..1, (f x).im :=
    (intervalIntegral.intervalIntegral_im hint).symm
  have hire : IntervalIntegrable (fun x ↦ (f x).re) MeasureTheory.volume 0 1 :=
    (Complex.continuous_re.comp_continuousOn hcont).intervalIntegrable_of_Icc zero_le_one
  have hiim : IntervalIntegrable (fun x ↦ (f x).im) MeasureTheory.volume 0 1 :=
    (Complex.continuous_im.comp_continuousOn hcont).intervalIntegrable_of_Icc zero_le_one
  have hc : ∀ c : ℝ, IntervalIntegrable (fun _ : ℝ ↦ c) MeasureTheory.volume 0 1 :=
    fun c ↦ intervalIntegrable_const
  have m1 := intervalIntegral.integral_mono_on zero_le_one hiim (hc (π / 2))
    (fun x hx ↦ (abs_le.1 (hpt x hx).1).2)
  have m2 := intervalIntegral.integral_mono_on zero_le_one (hc (-(π / 2))) hiim
    (fun x hx ↦ (abs_le.1 (hpt x hx).1).1)
  have m3 := intervalIntegral.integral_mono_on zero_le_one (hc (n49_lam α)) hire
    (fun x hx ↦ (hpt x hx).2.1)
  have m4 := intervalIntegral.integral_mono_on zero_le_one hire (hc (Real.log 2))
    (fun x hx ↦ (hpt x hx).2.2)
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at m1 m2 m3 m4
  rw [hre, him]
  exact ⟨abs_le.2 ⟨m2, m1⟩, m3, m4⟩

/-- **Proposition 1 (ii), left half**: `|Y| ≤ π/2` and `λ_α ≤ X ≤ ln 2` for `ℓ = X + iY`. -/
theorem n49_prop1_ii_left {β δ ρ : ℝ} (h : n49_adm β δ) (hρ : 0 ≤ ρ) :
    let ℓ := n49_ellL (n49_wL ρ (β - δ))
    |ℓ.im| ≤ π / 2 ∧ n49_lam (β - δ) ≤ ℓ.re ∧ ℓ.re ≤ Real.log 2 := by
  obtain ⟨hδ, hb⟩ := h
  exact n49_ell_bounds hρ
    (abs_lt.2 ⟨by linarith [neg_abs_le β], by linarith [le_abs_self β]⟩)

/-- **Proposition 1 (ii), right half**: `|Y| ≤ π/2` and `λ_α ≤ X ≤ ln 2` for `ℓ = X + iY`. -/
theorem n49_prop1_ii_right {β δ ρ : ℝ} (h : n49_adm β δ) (hρ : 0 ≤ ρ) :
    let ℓ := n49_ellR (n49_wR ρ (β - δ))
    |ℓ.im| ≤ π / 2 ∧ n49_lam (β - δ) ≤ ℓ.re ∧ ℓ.re ≤ Real.log 2 := by
  intro ℓ
  simp only [ℓ, n49_ellR_eq]
  exact n49_prop1_ii_left h hρ

/-! ### (iii) Descent -/

lemma n49_key {β δ X Y : ℝ} (h : n49_adm β δ) (hY : |Y| ≤ π / 2) (hX1 : n49_lam (β - δ) ≤ X)
    (hX2 : X ≤ Real.log 2) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    -(π + s * Y) * Real.cos (β + δ) + s * X * Real.sin (β + δ) ≤ -n49_kappa β δ := by
  have hcγ := (n49_cos_pos h).2
  set M := max (Real.log 2) (-n49_lam (β - δ))
  have hXM : |s * X| ≤ M := by
    have : |s * X| = |X| := by rcases hs with rfl | rfl <;> simp
    rw [this]
    exact abs_le.2 ⟨by linarith [le_max_right (Real.log 2) (-n49_lam (β - δ))],
      hX2.trans (le_max_left _ _)⟩
  have h1 : s * X * Real.sin (β + δ) ≤ M * |Real.sin (β + δ)| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hXM (abs_nonneg _))
  have hsY : -(π / 2) ≤ s * Y := by
    rcases hs with rfl | rfl <;> linarith [(abs_le.1 hY).1, (abs_le.1 hY).2]
  have h2 : -(π + s * Y) * Real.cos (β + δ) ≤ -(π / 2) * Real.cos (β + δ) := by nlinarith
  unfold n49_kappa
  linarith

/-- **Proposition 1 (iii), left half**: `ψ ≤ −κ·ρ − ½·ρ²·sin 2δ`. -/
theorem n49_prop1_iii_left {β δ ρ : ℝ} (h : n49_adm β δ) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GL (n49_wL ρ (β - δ))) ≤
      -n49_kappa β δ * ρ - 1 / 2 * ρ ^ 2 * Real.sin (2 * δ) := by
  obtain ⟨-, hψ⟩ := n49_prop1_i_left h hρ
  obtain ⟨hY, hX1, hX2⟩ := n49_prop1_ii_left h hρ
  rw [hψ]
  have k := n49_key h hY hX1 hX2 1 (Or.inl rfl)
  simp only [one_mul] at k
  nlinarith [mul_le_mul_of_nonneg_left k hρ]

/-- **Proposition 1 (iii), right half**: `ψ ≤ −κ·ρ − ρ²·sin 2δ`. -/
theorem n49_prop1_iii_right {β δ ρ : ℝ} (h : n49_adm β δ) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GR (n49_wR ρ (β - δ))) ≤
      -n49_kappa β δ * ρ - ρ ^ 2 * Real.sin (2 * δ) := by
  obtain ⟨-, hψ⟩ := n49_prop1_i_right h hρ
  obtain ⟨hY, hX1, hX2⟩ := n49_prop1_ii_right h hρ
  rw [hψ]
  have k := n49_key h hY hX1 hX2 (-1) (Or.inr rfl)
  nlinarith [mul_le_mul_of_nonneg_left k hρ]

/-! ### (iv) One contour angle for a wide sector -/

/-- (iv) for `γ ≥ 0`: here `|α| ≤ 40°`, so `−λ_α ≤ ln 2`, and `κ ≥ π/4 − ln 2·√3/2`. -/
lemma n49_iv_pos {β : ℝ} (hA : -(π / 18) ≤ β) (h2 : β ≤ 5 * π / 18) :
    (0.185 : ℝ) ≤ n49_kappa β (π / 18) := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hlam : -Real.log 2 ≤ n49_lam (β - π / 18) := by
    unfold n49_lam
    split_ifs with h0
    · linarith [Real.log_pos one_lt_two]
    set a := |β - π / 18| with ha
    have ha0 : 0 < a := abs_pos.2 h0
    have ha1 : a ≤ 0.7 := by
      rw [ha]; exact abs_le.2 ⟨by linarith, by linarith⟩
    have hcos : 1 - a ^ 2 / 2 ≤ Real.cos a := Real.one_sub_sq_div_two_le_cos
    have hcos2 : 0.755 ≤ Real.cos a := by nlinarith
    have hs1 : Real.sin a ≤ 1 := Real.sin_le_one a
    have hs0 : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
    set X := π / 2 * (Real.cos a / Real.sin a) with hXdef
    have hX : 1 ≤ X := by
      rw [hXdef, ← mul_div_assoc, le_div_iff₀ hs0]; nlinarith
    have hx2 : 2 ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
    have he : Real.exp (-X) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hx2
    calc -Real.log 2 = Real.log (1 / 2) := by rw [one_div, Real.log_inv]
      _ ≤ Real.log (1 - Real.exp (-X)) := Real.log_le_log (by norm_num) (by linarith)
  have hM : max (Real.log 2) (-n49_lam (β - π / 18)) = Real.log 2 := max_eq_left (by linarith)
  have hsγ0 : 0 ≤ Real.sin (β + π / 18) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsγ : Real.sin (β + π / 18) ≤ √3 / 2 := by
    rw [← Real.sin_pi_div_three]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hcγ : 1 / 2 ≤ Real.cos (β + π / 18) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hsq : √3 < 1.7320509 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold n49_kappa
  rw [hM, abs_of_nonneg hsγ0]
  have hp : Real.log 2 * Real.sin (β + π / 18) ≤ 0.6931471808 * (1.7320509 / 2) :=
    mul_le_mul Real.log_two_lt_d9.le (by linarith) hsγ0 (by norm_num)
  have hq : π / 2 * (1 / 2) ≤ π / 2 * Real.cos (β + π / 18) :=
    mul_le_mul_of_nonneg_left hcγ (by positivity)
  linarith

/-- (iv) for `γ < 0`: here `|α| ≤ 70°`, `cot|α| ≥ tan 20° > π/9`, so `−λ_α < 0.88`. -/
lemma n49_iv_neg {β : ℝ} (h1 : -(π / 3) ≤ β) (hB : β < -(π / 18)) :
    (0.185 : ℝ) ≤ n49_kappa β (π / 18) := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hα0 : β - π / 18 ≠ 0 := by intro h; linarith
  have ha : |β - π / 18| = π / 18 - β := by rw [abs_of_neg (by linarith)]; ring
  have hlam : -0.88 ≤ n49_lam (β - π / 18) := by
    unfold n49_lam
    simp only [hα0, ↓reduceIte]; rw [ha]
    set a := π / 18 - β with hadef
    have ha0 : 0 < a := by linarith
    have ha1 : a ≤ 7 * π / 18 := by linarith
    have hcos : Real.cos (7 * π / 18) ≤ Real.cos a :=
      Real.cos_le_cos_of_nonneg_of_le_pi ha0.le (by linarith) ha1
    have hsin : Real.sin a ≤ Real.sin (7 * π / 18) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) ha1
    have h7 : 7 * π / 18 = π / 2 - π / 9 := by ring
    rw [h7, Real.cos_pi_div_two_sub] at hcos
    rw [h7, Real.sin_pi_div_two_sub] at hsin
    have hcp : 0 < Real.cos (π / 9) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsp : 0 < Real.sin (π / 9) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    have htan : π / 9 < Real.sin (π / 9) / Real.cos (π / 9) := by
      rw [← Real.tan_eq_sin_div_cos]; exact Real.lt_tan (by positivity) (by linarith)
    have hs0 : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
    have hcot : Real.sin (π / 9) / Real.cos (π / 9) ≤ Real.cos a / Real.sin a :=
      div_le_div₀ (by linarith) hcos hs0 hsin
    set X := π / 2 * (Real.cos a / Real.sin a) with hXdef
    have hX : 0.5483 ≤ X := by
      have : π / 2 * (π / 9) ≤ X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have hexp : 1.729 ≤ Real.exp X := by
      have := Real.sum_le_exp_of_nonneg (x := X) (by linarith) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
      push_cast at this
      have e2 : (0.5483 : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by norm_num) hX 2
      have e3 : (0.5483 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
      have e4 : (0.5483 : ℝ) ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by norm_num) hX 4
      norm_num at this e2 e3 e4 ⊢
      linarith
    have hprod : Real.exp (-X) * Real.exp X = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hneg : Real.exp (-X) ≤ 0.5784 := by nlinarith [Real.exp_pos (-X)]
    set y := 1 - Real.exp (-X) with hy
    have hy1 : 0.4216 ≤ y := by linarith
    have hlog := Real.one_sub_inv_le_log_of_pos (x := 2 * y) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at hlog
    have hinv : (2 * y)⁻¹ * (2 * y) = 1 := inv_mul_cancel₀ (by linarith)
    have hinv2 : (2 * y)⁻¹ ≤ 1.186 := by nlinarith [inv_pos.2 (by linarith : (0 : ℝ) < 2 * y)]
    linarith [Real.log_two_lt_d9]
  have hM : max (Real.log 2) (-n49_lam (β - π / 18)) ≤ 0.88 :=
    max_le (by linarith [Real.log_two_lt_d9]) (by linarith)
  have hγ : |β + π / 18| = -(β + π / 18) := abs_of_neg (by linarith)
  have hsin : max (Real.log 2) (-n49_lam (β - π / 18)) * |Real.sin (β + π / 18)| ≤
      0.88 * (-(β + π / 18)) := by
    rw [← hγ]; exact mul_le_mul hM Real.abs_sin_le_abs (abs_nonneg _) (by norm_num)
  have hcos : 1 - (β + π / 18) ^ 2 / 2 ≤ Real.cos (β + π / 18) := Real.one_sub_sq_div_two_le_cos
  have hg1 : -(β + π / 18) ≤ 0.8726648 := by linarith
  have hg0 : 0 ≤ -(β + π / 18) := by linarith
  have hsq : (β + π / 18) ^ 2 ≤ 0.8726648 ^ 2 := by nlinarith
  have hq : π / 2 * (1 - 0.8726648 ^ 2 / 2) ≤ π / 2 * Real.cos (β + π / 18) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold n49_kappa
  nlinarith

/-- **Proposition 1 (iv)**: for `δ = 10° = π/18` and `−60° ≤ β ≤ 50°` (that is
`−210° ≤ θ ≤ 10°`), `κ ≥ 0.185`. -/
theorem n49_prop1_iv {β : ℝ} (h1 : -(π / 3) ≤ β) (h2 : β ≤ 5 * π / 18) :
    (0.185 : ℝ) ≤ n49_kappa β (π / 18) := by
  rcases le_or_gt (-(π / 18)) β with h | h
  · exact n49_iv_pos h h2
  · exact n49_iv_neg h1 h

/-! ### Proposition 1 -/

/-- **Proposition 1** of v15 (the descent inequality). For admissible `β, δ` (`0 < δ`,
`|β| + δ < π/2`), `θ = 2β − π/2`, `α = β − δ`, `γ = β + δ` and `ρ ≥ 0`, on the left half
`w = −ρe^{iα}` and on the right half `w = ρe^{iα}`, with `ℓ = X + iY`:
(i) `G(w) = −w²/2 − wℓ`, `ψ = ρ(−(π + Y)cos γ + X sin γ − (ρ/2) sin 2δ)` (left) and
`G(w) = −w² − wℓ`, `ψ = ρ(−(π − Y)cos γ − X sin γ − ρ sin 2δ)` (right);
(ii) `|Y| ≤ π/2`, `λ_α ≤ X ≤ ln 2` on both halves;
(iii) `ψ ≤ −κρ − ½ρ² sin 2δ` (left), `ψ ≤ −κρ − ρ² sin 2δ` (right);
(iv) `κ ≥ 0.185` for `δ = π/18` and `−π/3 ≤ β ≤ 5π/18`.

Scope: all of (i)–(iv). Directions are parametrised by `β` (`θ = 2β − π/2`, text's
`β = (θ + 90°)/2`); the halves by `ρ = |w| ≥ 0` with `w = ∓ρe^{iα}`; `Li₂ = V210.Li2`;
`ℓ` is an interval integral of the principal `Complex.log`. Faithful otherwise.
[formalises: v15 Proposition 1] -/
theorem n49_prop1 {β δ ρ : ℝ} (h : n49_adm β δ) (hρ : 0 ≤ ρ) :
    (let w := n49_wL ρ (β - δ)
      let ℓ := n49_ellL w
      n49_GL w = -w ^ 2 / 2 - w * ℓ ∧
        n49_psi β δ ρ (n49_GL w) = ρ * (-(π + ℓ.im) * Real.cos (β + δ) +
          ℓ.re * Real.sin (β + δ) - ρ / 2 * Real.sin (2 * δ))) ∧
    (let w := n49_wR ρ (β - δ)
      let ℓ := n49_ellR w
      n49_GR w = -w ^ 2 - w * ℓ ∧
        n49_psi β δ ρ (n49_GR w) = ρ * (-(π - ℓ.im) * Real.cos (β + δ) -
          ℓ.re * Real.sin (β + δ) - ρ * Real.sin (2 * δ))) ∧
    (let ℓ := n49_ellL (n49_wL ρ (β - δ));
      |ℓ.im| ≤ π / 2 ∧ n49_lam (β - δ) ≤ ℓ.re ∧ ℓ.re ≤ Real.log 2) ∧
    (let ℓ := n49_ellR (n49_wR ρ (β - δ));
      |ℓ.im| ≤ π / 2 ∧ n49_lam (β - δ) ≤ ℓ.re ∧ ℓ.re ≤ Real.log 2) ∧
    n49_psi β δ ρ (n49_GL (n49_wL ρ (β - δ))) ≤
      -n49_kappa β δ * ρ - 1 / 2 * ρ ^ 2 * Real.sin (2 * δ) ∧
    n49_psi β δ ρ (n49_GR (n49_wR ρ (β - δ))) ≤
      -n49_kappa β δ * ρ - ρ ^ 2 * Real.sin (2 * δ) ∧
    ∀ b : ℝ, -(π / 3) ≤ b → b ≤ 5 * π / 18 → (0.185 : ℝ) ≤ n49_kappa b (π / 18) :=
  ⟨n49_prop1_i_left h hρ, n49_prop1_i_right h hρ, n49_prop1_ii_left h hρ,
    n49_prop1_ii_right h hρ, n49_prop1_iii_left h hρ, n49_prop1_iii_right h hρ,
    fun _ h1 h2 ↦ n49_prop1_iv h1 h2⟩

end MockTheta.N49
