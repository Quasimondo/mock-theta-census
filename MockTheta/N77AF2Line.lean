module

public import MockTheta.N77AF1P412b
public import MockTheta.N76GP293Ball
public import MockTheta.N76EP292
public import MockTheta.N76GP291
public import QSeries.Analytic.LineHolo
public import QSeries.Analytic.QPochEulerMaclaurin
import Mathlib.Tactic

/-!
# v290 Lemma P412 (3), part 1: the tilted line integrals and their holomorphy in `τ`

For a phase `E` (`E₊(û) = Φ(û − π/2)` (`n77_af2_Ep`), `E₋(û) = Ψ(û − π/2) − π²`
(`n77_af2_Em`)), a real base point `x ∈ (0, 2π)` and `θ ∈ (0, π)`, the line integral
`∫_ℝ e^{iu/2}(1 − e^{iû})^{−1/2}𝔅_θ(û; τ)e^{E(û)/τ}e^{iθ} dλ`, `û = x + λe^{iθ}`, `u = û − π/2`
(`n77_af2_LI`). On `U_θ = ℋ_θ ∩ ℋ_{2θ}` (`Re(e^{iθ}/τ) > 0`, `Re(e^{2iθ}/τ) > 0`) it converges
absolutely and is holomorphic in `τ` (`n77_af2_LI_diff`).

The decay: with `z = û − x` and `Re(z²/τ) ≥ 0`,
`Re(E(û)/τ) ≤ −Re(z²/τ)/4 + (A|z| + B)/|τ|` (`n77_af2_Good`), from
`Φ = −(û − π/2)²/2 + Li₂(e^{iû})/2` (`Im û ≥ 0`) and `Φ = −û²/4 + π²/24 − Li₂(e^{−iû})/2`
(`Im û < 0`) with `|Li₂| ≤ 2` on the closed disc.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 MockTheta.N76

/-- `U_θ = ℋ_θ ∩ ℋ_{2θ}`. -/
def n77_af2_U (θ : ℝ) : Set ℂ := n77_af1_H θ ∩ n77_af1_H (2 * θ)

lemma n77_af2_isOpen_U (θ : ℝ) : IsOpen (n77_af2_U θ) :=
  (n77_af1_isOpen_H θ).inter (n77_af1_isOpen_H _)

/-- `E₊(û) = Φ(û − π/2)`. -/
def n77_af2_Ep (w : ℂ) : ℂ := n76_gp_Phi (w - π / 2)

/-- `E₋(û) = Ψ(û − π/2) − π²`. -/
def n77_af2_Em (w : ℂ) : ℂ := n69_f_Psi (w - π / 2) - π ^ 2

/-- The linear constant of the phase bound. -/
def n77_af2_A (w₀ : ℂ) : ℝ := ‖w₀‖ + ‖w₀ - π / 2‖ + π

/-- The constant term of the phase bound. -/
def n77_af2_B (w₀ : ℂ) : ℝ := ‖w₀‖ ^ 2 + ‖w₀ - π / 2‖ ^ 2 + π ^ 2 + π * ‖w₀ - π‖ + 2

lemma n77_af2_A_nonneg (w₀ : ℂ) : 0 ≤ n77_af2_A w₀ := by
  unfold n77_af2_A; positivity

lemma n77_af2_B_nonneg (w₀ : ℂ) : 0 ≤ n77_af2_B w₀ := by
  unfold n77_af2_B; positivity

/-- A phase is good: holomorphic on every strip and with the quadratic decay bound. -/
def n77_af2_Good (E : ℂ → ℂ) : Prop :=
  (∀ φ : ℝ, DifferentiableOn ℂ E (n76_Sphi φ)) ∧
  ∀ τ w w₀ : ℂ, τ ≠ 0 → 0 ≤ ((w - w₀) ^ 2 / τ).re →
    (E w / τ).re ≤ -(((w - w₀) ^ 2 / τ).re / 4) + (n77_af2_A w₀ * ‖w - w₀‖ + n77_af2_B w₀) / ‖τ‖

lemma n77_af2_re_div_le (X τ : ℂ) : (X / τ).re ≤ ‖X‖ / ‖τ‖ :=
  (re_le_norm _).trans (by rw [norm_div])

lemma n77_af2_Li2_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖V210.Li2 z‖ ≤ 2 := by
  rw [n76_gd_Li2_eq]
  have := QSeries.Analytic.norm_li2_le hz
  nlinarith

lemma n77_af2_Ep_eq (w : ℂ) : n77_af2_Ep w = -(w - π / 2) ^ 2 / 2 + n69_f_L w / 2 := by
  simp [n77_af2_Ep, n76_gp_Phi]

lemma n77_af2_Em_eq (w : ℂ) : n77_af2_Em w = n77_af2_Ep w + π * w - π ^ 2 := by
  simp only [n77_af2_Em, n77_af2_Ep, n69_f_Psi, n76_gp_Phi, sub_add_cancel]

lemma n77_af2_norm3 (a b c : ℂ) : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)

/-- The phase bound for `E₊` with the smaller constants. -/
lemma n77_af2_Ep_le {τ w w₀ : ℂ} (hτ : τ ≠ 0) (h0 : 0 ≤ ((w - w₀) ^ 2 / τ).re) :
    (n77_af2_Ep w / τ).re ≤ -(((w - w₀) ^ 2 / τ).re / 4) +
      ((‖w₀‖ + ‖w₀ - π / 2‖) * ‖w - w₀‖ + (‖w₀‖ ^ 2 + ‖w₀ - π / 2‖ ^ 2 + π ^ 2 + 2)) / ‖τ‖ := by
  have hpi := Real.pi_pos
  have hτn : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  set z := w - w₀ with hz
  set X := (z ^ 2 / τ).re
  have hw : w = z + w₀ := by rw [hz]; ring
  by_cases him : 0 ≤ w.im
  · have hL : n69_f_L w = V210.Li2 (cexp (I * w)) := by simp [n69_f_L, him]
    have hn : ‖cexp (I * w)‖ ≤ 1 := by
      rw [norm_exp, Real.exp_le_one_iff]; simp; linarith
    set R := -((w₀ - π / 2) * z) + -((w₀ - π / 2) ^ 2 / 2) + V210.Li2 (cexp (I * w)) / 2
    have e : n77_af2_Ep w = -(z ^ 2 / 2) + R := by
      rw [n77_af2_Ep_eq, hL]; simp only [R, hz]; ring
    have hR : ‖R‖ ≤ ‖w₀ - π / 2‖ * ‖z‖ + ‖w₀ - π / 2‖ ^ 2 / 2 + 1 := by
      refine (n77_af2_norm3 _ _ _).trans ?_
      rw [norm_neg, norm_neg, norm_mul, norm_div, norm_div, norm_pow]
      have := n77_af2_Li2_le hn
      simp only [RCLike.norm_ofNat]
      linarith
    have e2 : (n77_af2_Ep w / τ).re = -(X / 2) + (R / τ).re := by
      rw [e, add_div, add_re]; simp only [X]
      rw [show -(z ^ 2 / 2) / τ = -(z ^ 2 / τ) / 2 by ring, div_ofNat_re, neg_re]; ring
    rw [e2]
    have h1 := n77_af2_re_div_le R τ
    have h2 : ‖R‖ / ‖τ‖ ≤ ((‖w₀‖ + ‖w₀ - π / 2‖) * ‖z‖ +
        (‖w₀‖ ^ 2 + ‖w₀ - π / 2‖ ^ 2 + π ^ 2 + 2)) / ‖τ‖ := by
      gcongr
      nlinarith [norm_nonneg w₀, norm_nonneg z, sq_nonneg ‖w₀‖, sq_nonneg ‖w₀ - π / 2‖]
    linarith
  · push Not at him
    have hL : n69_f_L w = -V210.Li2 (cexp (-(I * w))) - (π : ℂ) ^ 2 / 6 + (w - π) ^ 2 / 2 := by
      simp [n69_f_L, not_le.2 him]
    have hn : ‖cexp (-(I * w))‖ ≤ 1 := by
      rw [norm_exp, Real.exp_le_one_iff]; simp; linarith
    set R := -(w₀ * z / 2) + (-(w₀ ^ 2 / 4) + (π : ℂ) ^ 2 / 24) +
      -(V210.Li2 (cexp (-(I * w))) / 2)
    have e : n77_af2_Ep w = -(z ^ 2 / 4) + R := by
      rw [n77_af2_Ep_eq, hL]; simp only [R, hz]; ring
    have hR : ‖R‖ ≤ ‖w₀‖ * ‖z‖ / 2 + (‖w₀‖ ^ 2 / 4 + π ^ 2 / 24) + 1 := by
      refine (n77_af2_norm3 _ _ _).trans ?_
      rw [norm_neg, norm_neg, norm_div, norm_div, norm_mul]
      have h3 : ‖-(w₀ ^ 2 / 4) + (π : ℂ) ^ 2 / 24‖ ≤ ‖w₀‖ ^ 2 / 4 + π ^ 2 / 24 := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_neg, norm_div, norm_div, norm_pow, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hpi.le]
        simp
      have := n77_af2_Li2_le hn
      simp only [RCLike.norm_ofNat]
      linarith
    have e2 : (n77_af2_Ep w / τ).re = -(X / 4) + (R / τ).re := by
      rw [e, add_div, add_re]; simp only [X]
      rw [show -(z ^ 2 / 4) / τ = -(z ^ 2 / τ) / 4 by ring, div_ofNat_re, neg_re]; ring
    rw [e2]
    have h1 := n77_af2_re_div_le R τ
    have h2 : ‖R‖ / ‖τ‖ ≤ ((‖w₀‖ + ‖w₀ - π / 2‖) * ‖z‖ +
        (‖w₀‖ ^ 2 + ‖w₀ - π / 2‖ ^ 2 + π ^ 2 + 2)) / ‖τ‖ := by
      gcongr
      nlinarith [norm_nonneg w₀, norm_nonneg z, sq_nonneg ‖w₀‖, sq_nonneg ‖w₀ - π / 2‖,
        norm_nonneg (w₀ - π / 2), mul_nonneg (norm_nonneg w₀) (norm_nonneg z),
        mul_nonneg (norm_nonneg (w₀ - π / 2)) (norm_nonneg z)]
    linarith

lemma n77_af2_Ep_diff (φ : ℝ) : DifferentiableOn ℂ n77_af2_Ep (n76_Sphi φ) := by
  have e : n77_af2_Ep = fun w ↦ -(w - π / 2) ^ 2 / 2 + n69_f_L w / 2 := funext n77_af2_Ep_eq
  rw [e]
  exact (DifferentiableOn.div_const (by fun_prop) _).add (n76_L_diff.div_const _)

lemma n77_af2_Em_diff (φ : ℝ) : DifferentiableOn ℂ n77_af2_Em (n76_Sphi φ) := by
  have e : n77_af2_Em = fun w ↦ n77_af2_Ep w + π * w - π ^ 2 := funext n77_af2_Em_eq
  rw [e]
  exact ((n77_af2_Ep_diff φ).add (by fun_prop)).sub (differentiableOn_const _)

/-- `E₊` is a good phase. -/
lemma n77_af2_Ep_good : n77_af2_Good n77_af2_Ep := by
  refine ⟨n77_af2_Ep_diff, fun τ w w₀ hτ h0 ↦ ?_⟩
  have h1 := n77_af2_Ep_le hτ h0
  have hτn : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  have hpi := Real.pi_pos
  have h2 : ((‖w₀‖ + ‖w₀ - π / 2‖) * ‖w - w₀‖ + (‖w₀‖ ^ 2 + ‖w₀ - π / 2‖ ^ 2 + π ^ 2 + 2)) /
      ‖τ‖ ≤ (n77_af2_A w₀ * ‖w - w₀‖ + n77_af2_B w₀) / ‖τ‖ := by
    refine div_le_div_of_nonneg_right ?_ hτn.le
    simp only [n77_af2_A, n77_af2_B]
    nlinarith [norm_nonneg (w - w₀), norm_nonneg (w₀ - π),
      mul_nonneg hpi.le (norm_nonneg (w - w₀)), mul_nonneg hpi.le (norm_nonneg (w₀ - π))]
  linarith

/-- `E₋` is a good phase. -/
lemma n77_af2_Em_good : n77_af2_Good n77_af2_Em := by
  refine ⟨n77_af2_Em_diff, fun τ w w₀ hτ h0 ↦ ?_⟩
  have hτn : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  have hpi := Real.pi_pos
  have h1 := n77_af2_Ep_le hτ h0
  have e : n77_af2_Em w = n77_af2_Ep w + (π * (w - w₀) + π * (w₀ - π)) := by
    rw [n77_af2_Em_eq]; ring
  have h2 : ((π * (w - w₀) + π * (w₀ - π)) / τ).re ≤
      (π * ‖w - w₀‖ + π * ‖w₀ - π‖) / ‖τ‖ := by
    refine (n77_af2_re_div_le _ τ).trans ?_
    gcongr
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]
  rw [e, add_div, add_re]
  have e3 : -(((w - w₀) ^ 2 / τ).re / 4) + (n77_af2_A w₀ * ‖w - w₀‖ + n77_af2_B w₀) / ‖τ‖ =
      -(((w - w₀) ^ 2 / τ).re / 4) + ((‖w₀‖ + ‖w₀ - π / 2‖) * ‖w - w₀‖ +
        (‖w₀‖ ^ 2 + ‖w₀ - π / 2‖ ^ 2 + π ^ 2 + 2)) / ‖τ‖ +
        (π * ‖w - w₀‖ + π * ‖w₀ - π‖) / ‖τ‖ := by
    simp only [n77_af2_A, n77_af2_B]; field_simp; ring
  rw [e3]
  linarith

/-! ### The integrand -/

/-- The integrand `e^{iu/2}(1 − e^{iû})^{−1/2}𝔅_θ(û; τ)e^{E(û)/τ}`, `u = û − π/2`. -/
def n77_af2_F (E : ℂ → ℂ) (θ : ℝ) (τ w : ℂ) : ℂ :=
  cexp (I * (w - π / 2) / 2) * n76_sq w * n48_fB τ θ w * cexp (E w / τ)

/-- The line integral over `x + e^{iθ}ℝ`. -/
def n77_af2_LI (E : ℂ → ℂ) (x θ : ℝ) (τ : ℂ) : ℂ :=
  ∫ l : ℝ, n77_af2_F E θ τ ((x : ℂ) + l * cexp (θ * I)) * cexp (θ * I)

lemma n77_af2_Bmono {c a a₀ : ℝ} (hc : 0 ≤ c) (ha₀ : 0 < a₀) (h : a₀ ≤ a) :
    2 * c / a * Real.exp (2 * c / a) ≤ 2 * c / a₀ * Real.exp (2 * c / a₀) := by
  have h1 : 2 * c / a ≤ 2 * c / a₀ := div_le_div_of_nonneg_left (by positivity) ha₀ h
  exact mul_le_mul h1 (Real.exp_le_exp.2 h1) (Real.exp_pos _).le (by positivity)

/-- The pointwise bound of the integrand at a point of a line avoiding `2πℤ`. -/
lemma n77_af2_F_le (E : ℂ → ℂ) {θ ℓ : ℝ} (hℓ : 0 < ℓ) {τ w : ℂ}
    (hw : ∀ k : ℤ, ℓ ≤ ‖w - 2 * π * k‖) (hL : n48_fLine ℓ θ w) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : a₀ ≤ (cexp (θ * I) / τ).re) :
    ‖n77_af2_F E θ τ w‖ ≤ n48_fm ℓ ^ (-1 / 2 : ℝ) *
      (1 + 2 * n48_fcl ℓ / a₀ * Real.exp (2 * n48_fcl ℓ / a₀)) * Real.exp ((E w / τ).re) := by
  have hc0 := (n48_fP268_c hℓ).1
  have hB := (n76_P292c hℓ (ha₀.trans_le ha) hL).2
  have hB2 : ‖n48_fB τ θ w‖ ≤ 1 + 2 * n48_fcl ℓ / a₀ * Real.exp (2 * n48_fcl ℓ / a₀) := by
    have := norm_le_norm_add_norm_sub' (n48_fB τ θ w) 1
    rw [norm_one] at this
    linarith [n77_af2_Bmono hc0 ha₀ ha]
  rw [n77_af2_F, norm_mul, norm_mul, norm_exp]
  have hA := n76_amp_le hℓ hw
  refine mul_le_mul_of_nonneg_right (mul_le_mul hA hB2 (norm_nonneg _)
    (Real.rpow_nonneg (n48_fm_pos hℓ).le _)) (Real.exp_pos _).le

/-- The line `x + e^{iθ}ℝ` (`x ∈ (0, 2π)` real) lies in `S^θ` at the distance
`sin θ·min(x, 2π − x)` from `2πℤ`. -/
lemma n77_af2_line_pt {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 2 * π) (l : ℝ) :
    (x : ℂ) + l * cexp (θ * I) ∈ n76_Sphi θ ∧
    n48_fLine (Real.sin θ * min x (2 * π - x)) θ ((x : ℂ) + l * cexp (θ * I)) ∧
    ∀ k : ℤ, Real.sin θ * min x (2 * π - x) ≤ ‖(x : ℂ) + l * cexp (θ * I) - 2 * π * k‖ := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  have hA := n76_gc_A_xy hs x l
  have hS : (x : ℂ) + l * cexp (θ * I) ∈ n76_Sphi θ :=
    ⟨by rw [hA]; exact hx0, by rw [hA]; exact hx1⟩
  have hl := (n77_af1_line hs hS).2
  rw [n77_af1_ell, hA] at hl
  refine ⟨hS, hl, fun k ↦ ?_⟩
  simpa using hl 0 k

lemma n77_af2_exp2 (θ : ℝ) : cexp (θ * I) ^ 2 = cexp (((2 * θ : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_nat_mul]; push_cast; ring_nf

/-- Near `τ₀ ∈ U_θ`: `Re(e^{iθ}/τ) ≥ a₀/2`, `Re(e^{2iθ}/τ) ≥ b₀/2`, `|τ| ≥ |τ₀|/2`. -/
lemma n77_af2_near {θ : ℝ} {τ₀ : ℂ} (h : τ₀ ∈ n77_af2_U θ) :
    ∃ ρ > 0, ∀ q ∈ ball τ₀ ρ, (cexp (θ * I) / τ₀).re / 2 ≤ (cexp (θ * I) / q).re ∧
      (cexp (((2 * θ : ℝ) : ℂ) * I) / τ₀).re / 2 ≤ (cexp (((2 * θ : ℝ) : ℂ) * I) / q).re ∧
      ‖τ₀‖ / 2 ≤ ‖q‖ := by
  have hne := n77_af1_ne_zero_of_H h.1
  have c1 : ContinuousAt (fun q : ℂ ↦ (cexp (θ * I) / q).re) τ₀ :=
    continuous_re.continuousAt.comp (continuousAt_const.div continuousAt_id hne)
  have c2 : ContinuousAt (fun q : ℂ ↦ (cexp (((2 * θ : ℝ) : ℂ) * I) / q).re) τ₀ :=
    continuous_re.continuousAt.comp (continuousAt_const.div continuousAt_id hne)
  have e1 := c1.eventually (lt_mem_nhds (show (cexp (θ * I) / τ₀).re / 2 <
    (cexp (θ * I) / τ₀).re by linarith [h.1.out]))
  have e2 := c2.eventually (lt_mem_nhds (show (cexp (((2 * θ : ℝ) : ℂ) * I) / τ₀).re / 2 <
    (cexp (((2 * θ : ℝ) : ℂ) * I) / τ₀).re by linarith [h.2.out]))
  have e3 := continuous_norm.continuousAt.eventually (lt_mem_nhds (show ‖τ₀‖ / 2 < ‖τ₀‖ by
    linarith [norm_pos_iff.2 hne]))
  obtain ⟨ρ, hρ, hp⟩ := Metric.eventually_nhds_iff.1 ((e1.and e2).and e3)
  exact ⟨ρ, hρ, fun q hq ↦ by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp (mem_ball.1 hq)
    exact ⟨h1.le, h2.le, h3.le⟩⟩

/-- The Gaussian bound of the integrand on the line, uniformly near `τ₀ ∈ U_θ`. -/
lemma n77_af2_gauss {E : ℂ → ℂ} (hE : n77_af2_Good E) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 2 * π) {τ₀ : ℂ} (h : τ₀ ∈ n77_af2_U θ) :
    ∃ ρ > 0, ∃ C κ L : ℝ, 0 < κ ∧ ∀ q ∈ ball τ₀ ρ, ∀ r : ℝ,
      ‖n77_af2_F E θ q ((x : ℂ) + r * cexp (θ * I)) * cexp (θ * I)‖ ≤
        C * Real.exp (-(κ * r ^ 2) + L * |r|) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  set ℓ := Real.sin θ * min x (2 * π - x)
  have hℓ : 0 < ℓ := mul_pos hs (lt_min hx0 (by linarith))
  obtain ⟨ρ, hρ, hq⟩ := n77_af2_near h
  set a₀ := (cexp (θ * I) / τ₀).re
  set b₀ := (cexp (((2 * θ : ℝ) : ℂ) * I) / τ₀).re
  have ha₀ : 0 < a₀ := h.1
  have hb₀ : 0 < b₀ := h.2
  have hn₀ : 0 < ‖τ₀‖ := norm_pos_iff.2 (n77_af1_ne_zero_of_H h.1)
  set A := n77_af2_A (x : ℂ)
  set B := n77_af2_B (x : ℂ)
  have hA := n77_af2_A_nonneg (x : ℂ)
  have hB := n77_af2_B_nonneg (x : ℂ)
  set K := n48_fm ℓ ^ (-1 / 2 : ℝ) *
    (1 + 2 * n48_fcl ℓ / (a₀ / 2) * Real.exp (2 * n48_fcl ℓ / (a₀ / 2)))
  refine ⟨ρ, hρ, K * Real.exp (2 * B / ‖τ₀‖), b₀ / 8, 2 * A / ‖τ₀‖, by linarith,
    fun q hqm r ↦ ?_⟩
  obtain ⟨hqa, hqb, hqn⟩ := hq q hqm
  have hqn0 : 0 < ‖q‖ := by linarith
  have hq0 : q ≠ 0 := norm_pos_iff.1 hqn0
  obtain ⟨-, hL, hw⟩ := n77_af2_line_pt hθ0 hθ1 hx0 hx1 r
  have hF := n77_af2_F_le E hℓ hw hL (by positivity : 0 < a₀ / 2) hqa
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz : (x : ℂ) + r * cexp (θ * I) - x = r * cexp (θ * I) := by ring
  have hX : (((x : ℂ) + r * cexp (θ * I) - x) ^ 2 / q).re =
      r ^ 2 * (cexp (((2 * θ : ℝ) : ℂ) * I) / q).re := by
    rw [hz, mul_pow, n77_af2_exp2, ← ofReal_pow, mul_div_assoc, re_ofReal_mul]
  have hX0 : 0 ≤ (((x : ℂ) + r * cexp (θ * I) - x) ^ 2 / q).re := by
    rw [hX]; nlinarith [sq_nonneg r]
  have hzn : ‖(x : ℂ) + r * cexp (θ * I) - x‖ = |r| := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hph := hE.2 q _ _ hq0 hX0
  rw [hX, hzn] at hph
  have hK : 0 ≤ K := by
    have hc0 := (n48_fP268_c hℓ).1
    exact mul_nonneg (Real.rpow_nonneg (n48_fm_pos hℓ).le _) (add_nonneg zero_le_one
      (mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le))
  have h1 : (A * |r| + B) / ‖q‖ ≤ (A * |r| + B) * (2 / ‖τ₀‖) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_eq_one_div, div_le_div_iff₀ hqn0 hn₀]; linarith
  have h2 : r ^ 2 * (b₀ / 2) ≤ r ^ 2 * (cexp (((2 * θ : ℝ) : ℂ) * I) / q).re := by
    gcongr
  have hexp : (E ((x : ℂ) + r * cexp (θ * I)) / q).re ≤
      2 * B / ‖τ₀‖ + (-(b₀ / 8 * r ^ 2) + 2 * A / ‖τ₀‖ * |r|) := by
    have e : (A * |r| + B) * (2 / ‖τ₀‖) = 2 * B / ‖τ₀‖ + 2 * A / ‖τ₀‖ * |r| := by ring
    nlinarith
  calc ‖n77_af2_F E θ q ((x : ℂ) + r * cexp (θ * I))‖
      ≤ K * Real.exp ((E ((x : ℂ) + r * cexp (θ * I)) / q).re) := hF
    _ ≤ K * Real.exp (2 * B / ‖τ₀‖ + (-(b₀ / 8 * r ^ 2) + 2 * A / ‖τ₀‖ * |r|)) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

/-- Joint continuity of the integrand in `(τ, λ)` on `ℋ_θ × ℝ`. -/
lemma n77_af2_cont {E : ℂ → ℂ} (hE : n77_af2_Good E) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 2 * π) {p : ℂ} (hp : p ∈ n77_af1_H θ) (r : ℝ) :
    ContinuousAt (fun q : ℂ × ℝ ↦
      n77_af2_F E θ q.1 ((x : ℂ) + q.2 * cexp (θ * I)) * cexp (θ * I)) (p, r) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  set wq : ℂ × ℝ → ℂ := fun q ↦ (x : ℂ) + q.2 * cexp (θ * I)
  have hwc : Continuous wq := by fun_prop
  have hS := (n77_af2_line_pt hθ0 hθ1 hx0 hx1 r).1
  have hO := (n76_S_open_convex (φ := θ)).1
  have hsq : ContinuousAt (fun q : ℂ × ℝ ↦ n76_sq (wq q)) (p, r) :=
    ((n76_sq_diff (φ := θ)).differentiableAt (hO.mem_nhds hS)).continuousAt.comp_of_eq
      hwc.continuousAt rfl
  have hEc : ContinuousAt (fun q : ℂ × ℝ ↦ E (wq q)) (p, r) :=
    ((hE.1 θ).differentiableAt (hO.mem_nhds hS)).continuousAt.comp_of_eq hwc.continuousAt rfl
  have hBc : ContinuousAt (fun q : ℂ × ℝ ↦ n48_fB q.1 θ (wq q)) (p, r) := by
    have hO2 : IsOpen (n77_af1_H θ ×ˢ n76_Sphi θ) := (n77_af1_isOpen_H θ).prod hO
    have hd := (n77_af1_B_diff2 hs).differentiableAt
      (hO2.mem_nhds (show (p, wq (p, r)) ∈ _ from ⟨hp, hS⟩))
    exact hd.continuousAt.comp_of_eq (f := fun q : ℂ × ℝ ↦ (q.1, wq q))
      (continuousAt_fst.prodMk hwc.continuousAt) rfl
  have hp0 := n77_af1_ne_zero_of_H hp
  have hdiv : ContinuousAt (fun q : ℂ × ℝ ↦ E (wq q) / q.1) (p, r) :=
    hEc.div continuousAt_fst hp0
  have hamp : ContinuousAt (fun q : ℂ × ℝ ↦ cexp (I * (wq q - π / 2) / 2)) (p, r) :=
    (by fun_prop : Continuous fun q : ℂ × ℝ ↦ cexp (I * (wq q - π / 2) / 2)).continuousAt
  exact (((hamp.mul hsq).mul hBc).mul hdiv.cexp).mul continuousAt_const

/-- Holomorphy of the integrand in `τ ∈ ℋ_θ` at a fixed point of `S^θ`. -/
lemma n77_af2_diffτ {E : ℂ → ℂ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π) {w : ℂ}
    (hw : w ∈ n76_Sphi θ) {p : ℂ} (hp : p ∈ n77_af1_H θ) :
    DifferentiableAt ℂ (fun q ↦ n77_af2_F E θ q w) p := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  have hO2 : IsOpen (n77_af1_H θ ×ˢ n76_Sphi θ) :=
    (n77_af1_isOpen_H θ).prod (n76_S_open_convex (φ := θ)).1
  have hd := (n77_af1_B_diff2 hs).differentiableAt
    (hO2.mem_nhds (show (p, w) ∈ _ from ⟨hp, hw⟩))
  have hB : DifferentiableAt ℂ (fun q ↦ n48_fB q θ w) p :=
    hd.comp (f := fun q : ℂ ↦ (q, w)) p (differentiableAt_id.prodMk (differentiableAt_const _))
  have hp0 := n77_af1_ne_zero_of_H hp
  have he : DifferentiableAt ℂ (fun q ↦ cexp (E w / q)) p :=
    ((differentiableAt_const _).div differentiableAt_id hp0).cexp
  exact ((differentiableAt_const _).mul hB).mul he

/-- **Absolute convergence and holomorphy** of the line integral on `U_θ`. -/
theorem n77_af2_LI_diff {E : ℂ → ℂ} (hE : n77_af2_Good E) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 2 * π) :
    (∀ τ ∈ n77_af2_U θ, Integrable fun l : ℝ ↦
      n77_af2_F E θ τ ((x : ℂ) + l * cexp (θ * I)) * cexp (θ * I)) ∧
    DifferentiableOn ℂ (n77_af2_LI E x θ) (n77_af2_U θ) := by
  refine ⟨fun τ hτ ↦ ?_, ?_⟩
  · obtain ⟨ρ, hρ, C, κ, L, hκ, hb⟩ := n77_af2_gauss hE hθ0 hθ1 hx0 hx1 hτ
    have hc : Continuous fun l : ℝ ↦
        n77_af2_F E θ τ ((x : ℂ) + l * cexp (θ * I)) * cexp (θ * I) :=
      continuous_iff_continuousAt.2 fun l ↦ (n77_af2_cont hE hθ0 hθ1 hx0 hx1 hτ.1 l).comp
        (f := fun l : ℝ ↦ (τ, l)) (by fun_prop)
    obtain ⟨M, hM⟩ := QSeries.Analytic.exists_gauss_dom (E := ℂ) (K := {τ})
      (F := fun p l ↦ n77_af2_F E θ p ((x : ℂ) + l * cexp (θ * I)) * cexp (θ * I))
      isCompact_singleton hκ (fun q hq ↦ by
        have hq1 : q.1 = τ := hq.1
        exact (n77_af2_cont hE hθ0 hθ1 hx0 hx1 (hq1 ▸ hτ.1) q.2).continuousWithinAt)
      (R₀ := 0) (C := C) (L := L) fun p hp r _ ↦ by
        rw [mem_singleton_iff.1 hp]; exact hb τ (mem_ball_self hρ) r
    exact ((integrable_exp_neg_mul_sq (by positivity : 0 < κ / 2)).const_mul M).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun r ↦ hM τ rfl r)
  · refine QSeries.Analytic.differentiableOn_integral_of_gauss_bound (n77_af2_isOpen_U θ)
      (fun p hp r ↦ n77_af2_cont hE hθ0 hθ1 hx0 hx1 hp.1 r) (fun r p hp ↦ ?_) (fun p hp ↦ ?_)
    · exact (n77_af2_diffτ hθ0 hθ1 (n77_af2_line_pt hθ0 hθ1 hx0 hx1 r).1 hp.1).mul_const _
    · obtain ⟨ρ, hρ, C, κ, L, hκ, hb⟩ := n77_af2_gauss hE hθ0 hθ1 hx0 hx1 hp
      exact ⟨ρ, hρ, C, κ, L, 0, hκ, fun q hq r _ ↦ hb q hq r⟩

end MockTheta.N77
