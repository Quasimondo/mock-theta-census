module

public import MockTheta.N76EP292
public import QSeries.Analytic.QPochhammerUpperLog
public import QSeries.Analytic.QPochhammerExpLower
public import QSeries.Analytic.QPochhammerLower
import Mathlib.Tactic

/-!
# v227 Lemma P291, part 1: bounds for `𝔑` off the line `ℒ′`

Setting: `τ = ρe^{iφ}`, `ρ > 0`, `0 < φ < π/2`, `e = e^{iφ}`. Every `u` is written in oblique
coordinates `u = x + y·e` (`x, y` real); then `Re(u²/τ) = (x²cos φ + 2xy + y²cos φ)/ρ`,
`Re(û/τ) = ((x + π/2)cos φ + y)/ρ` (`û = u + π/2`) and `Im u = y·sin φ`
(`n76_gc_sq_re`, `n76_gc_hat_re`, `n76_gc_xy_im`).

* `n76_gc_master`: the factorwise bound for `𝔑 = n76_N τ` where `(z; Q)_∞ ≠ 0`
  (`QSeries.Analytic.norm_qPochhammerInf_le_logPos` for `(z̃₀; p²)_∞`).
* `n76_gc_S1`: on the sector `Σ₁ = P + ℝ₊ + ℝ₊e` (`P` the crossing point of `H` and `ℒ′`),
  `‖𝔑‖ ≤ C·e^{−(a+c)}` at `P + a + ce`, and `𝔑` is holomorphic there (`n76_gc_S1_diff`).
* `n76_gc_Hleft`: on the left half of `H`, `‖𝔑(P − r)‖ ≤ C·e^{−r}`; the decay comes from
  `x²cos φ/(2ρ) − x²cos φ/(4ρ)` (the Gaussian of `𝔦` against the growth of `(z̃₀; p²)_∞`).
* `n76_gc_growth`: `‖𝔑(u)‖ ≤ A·e^{B(1+‖u‖)²}` wherever `û` keeps the distance `δ` from
  `𝖦 = {2πk − 2jτi}` (lower bound `QSeries.Analytic.norm_qPochhammerInf_ge` for `(z; Q)_∞`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 QSeries.Analytic

/-! ### Oblique coordinates -/

lemma n76_gc_eexp (φ : ℝ) : cexp (φ * I) = Real.cos φ + Real.sin φ * I := by
  rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]

lemma n76_gc_xy_re (φ x y : ℝ) : ((x : ℂ) + y * cexp (φ * I)).re = x + y * Real.cos φ := by
  simp only [add_re, ofReal_re, mul_re, ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    zero_mul, sub_zero]

lemma n76_gc_xy_im (φ x y : ℝ) : ((x : ℂ) + y * cexp (φ * I)).im = y * Real.sin φ := by
  simp only [add_im, ofReal_im, mul_im, ofReal_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    zero_mul, add_zero, zero_add]

lemma n76_gc_tau_re {ρ φ : ℝ} {τ : ℂ} (hτ : τ = ρ * cexp (φ * I)) : τ.re = ρ * Real.cos φ := by
  have := n76_gc_xy_re φ 0 ρ
  rw [ofReal_zero, zero_add, zero_add] at this
  rw [hτ, this]

lemma n76_gc_tau_im {ρ φ : ℝ} {τ : ℂ} (hτ : τ = ρ * cexp (φ * I)) : τ.im = ρ * Real.sin φ := by
  have := n76_gc_xy_im φ 0 ρ
  rw [ofReal_zero, zero_add] at this
  rw [hτ, this]

lemma n76_gc_norm_tau {ρ φ : ℝ} (hρ : 0 < ρ) {τ : ℂ} (hτ : τ = ρ * cexp (φ * I)) : ‖τ‖ = ρ := by
  subst hτ
  rw [norm_mul, norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hρ.le, mul_one]

lemma n76_gc_re_div {ρ φ : ℝ} (hρ : 0 < ρ) {τ : ℂ} (hτ : τ = ρ * cexp (φ * I)) (w : ℂ) :
    (w / τ).re = (w.re * Real.cos φ + w.im * Real.sin φ) / ρ := by
  rw [Complex.div_re, Complex.normSq_apply, n76_gc_tau_re hτ, n76_gc_tau_im hτ]
  have h := Real.sin_sq_add_cos_sq φ
  have hd : ρ * Real.cos φ * (ρ * Real.cos φ) + ρ * Real.sin φ * (ρ * Real.sin φ) = ρ ^ 2 := by
    linear_combination ρ ^ 2 * h
  rw [hd]; field_simp

lemma n76_gc_abs_re_div {ρ φ : ℝ} (hρ : 0 < ρ) {τ : ℂ} (hτ : τ = ρ * cexp (φ * I)) (w : ℂ) :
    |(w / τ).re| ≤ ‖w‖ / ρ := by
  refine (abs_re_le_norm _).trans ?_
  rw [norm_div, n76_gc_norm_tau hρ hτ]

lemma n76_gc_sq_re {ρ φ : ℝ} (hρ : 0 < ρ) {τ : ℂ} (hτ : τ = ρ * cexp (φ * I)) (x y : ℝ) :
    (((x : ℂ) + y * cexp (φ * I)) ^ 2 / τ).re =
      (Real.cos φ * x ^ 2 + 2 * x * y + Real.cos φ * y ^ 2) / ρ := by
  rw [n76_gc_re_div hρ hτ, pow_two, mul_re, mul_im, n76_gc_xy_re, n76_gc_xy_im]
  congr 1
  linear_combination (2 * x * y + Real.cos φ * y ^ 2) * Real.sin_sq_add_cos_sq φ

lemma n76_gc_hat_re {ρ φ : ℝ} (hρ : 0 < ρ) {τ : ℂ} (hτ : τ = ρ * cexp (φ * I)) (x y : ℝ) :
    (((x : ℂ) + y * cexp (φ * I) + π / 2) / τ).re = ((x + π / 2) * Real.cos φ + y) / ρ := by
  have e : (x : ℂ) + y * cexp (φ * I) + π / 2 = ((x + π / 2 : ℝ) : ℂ) + y * cexp (φ * I) := by
    push_cast; ring
  rw [e, n76_gc_re_div hρ hτ, n76_gc_xy_re, n76_gc_xy_im]
  congr 1
  linear_combination y * Real.sin_sq_add_cos_sq φ

/-! ### Norms of the factors -/

lemma n76_gc_norm_Q {ρ φ : ℝ} {τ : ℂ} (hτ : τ = ρ * cexp (φ * I)) :
    ‖cexp (-2 * τ)‖ = Real.exp (-2 * (ρ * Real.cos φ)) := by
  rw [norm_exp, show (-2 * τ).re = -2 * τ.re by simp, n76_gc_tau_re hτ]

lemma n76_gc_norm_z (u : ℂ) : ‖I * cexp (I * u)‖ = Real.exp (-u.im) := by
  rw [norm_mul, Complex.norm_I, one_mul, norm_exp]; simp

lemma n76_gc_norm_half (u : ℂ) : ‖cexp (I * u / 2)‖ = Real.exp (-u.im / 2) := by
  rw [norm_exp]; congr 1; simp

lemma n76_gc_norm_gauss {τ : ℂ} (u : ℂ) :
    ‖cexp (-u ^ 2 / (2 * τ))‖ = Real.exp (-(u ^ 2 / τ).re / 2) := by
  rw [norm_exp]; congr 1
  rw [show -u ^ 2 / (2 * τ) = ((-1 / 2 : ℝ) : ℂ) * (u ^ 2 / τ) by push_cast; ring, re_ofReal_mul]
  ring

lemma n76_gc_log_zt (τ u : ℂ) :
    Real.log ‖n76_zt τ u‖ = -(π * ((u + π / 2) / τ).re) := by
  rw [n76_zt, norm_exp, Real.log_exp,
    show -(↑π * (u + ↑π / 2)) / τ = ((-π : ℝ) : ℂ) * ((u + π / 2) / τ) by push_cast; ring,
    re_ofReal_mul]
  ring

lemma n76_gc_p2_ne (τ : ℂ) : n76_p2 τ ≠ 0 := Complex.exp_ne_zero _

lemma n76_gc_logp2 {ρ φ : ℝ} (hρ : 0 < ρ) {τ : ℂ} (hτ : τ = ρ * cexp (φ * I))
    (hc : 0 < Real.cos φ) : Real.log ‖n76_p2 τ‖⁻¹ = 2 * π ^ 2 * Real.cos φ / ρ := by
  have hτr : 0 < τ.re := by rw [n76_gc_tau_re hτ]; positivity
  rw [n76_norm_p2 hτr, ← Real.exp_neg, Real.log_exp, neg_neg]
  have : ((π : ℂ) ^ 2 / τ).re = π ^ 2 * Real.cos φ / ρ := by
    rw [n76_gc_re_div hρ hτ]
    simp only [← ofReal_pow, ofReal_re, ofReal_im, zero_mul, add_zero]
  rw [this]; ring

/-- The bound for `(z̃₀; p²)_∞` of `QSeries.Analytic.norm_qPochhammerInf_le_logPos`. -/
def n76_gc_Bp (τ : ℂ) (lx : ℝ) : ℝ :=
  2 * Real.exp (1 / (1 - ‖n76_p2 τ‖)) *
    Real.exp (Real.log ‖n76_p2 τ‖⁻¹ / 8 + max lx 0 ^ 2 / (2 * Real.log ‖n76_p2 τ‖⁻¹) +
      (1 / 2 + Real.log 2 / Real.log ‖n76_p2 τ‖⁻¹) * max lx 0)

lemma n76_gc_Bp_nonneg (τ : ℂ) (lx : ℝ) : 0 ≤ n76_gc_Bp τ lx := by
  unfold n76_gc_Bp; positivity

/-- **The factorwise bound** for `𝔑` where `(z; Q)_∞ ≠ 0`. -/
lemma n76_gc_master {τ : ℂ} (hτr : 0 < τ.re) (u : ℂ) :
    ‖n76_N τ u‖ ≤ ‖cexp (-u ^ 2 / (2 * τ))‖ * ‖cexp (I * u / 2)‖ /
      ‖qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ))‖ *
      n76_gc_Bp τ (Real.log ‖n76_zt τ u‖) * Real.exp (-Real.log ‖n76_zt τ u‖) := by
  unfold n76_N n76_M n76_ic
  rw [norm_div, norm_mul, norm_div, norm_mul]
  have hz0 : n76_zt τ u ≠ 0 := Complex.exp_ne_zero _
  have hzt : ‖n76_zt τ u‖⁻¹ = Real.exp (-Real.log ‖n76_zt τ u‖) := by
    rw [Real.exp_neg, Real.exp_log (norm_pos_iff.2 hz0)]
  have hp := norm_qPochhammerInf_le_logPos (v := n76_zt τ u) (n76_gc_p2_ne τ)
    (n76_norm_p2_lt hτr)
  rw [div_eq_mul_inv _ ‖n76_zt τ u‖, hzt]
  gcongr
  exact hp

/-! ### The crossing point and the sector `Σ₁` -/

/-- `λ_P = ρcos φ/(2 sin φ)`: the parameter of the crossing point of `H` and `ℒ′`. -/
def n76_gc_lP (ρ φ : ℝ) : ℝ := ρ * Real.cos φ / (2 * Real.sin φ)

/-- The crossing point `P = 7π/6 + λ_P·e^{iφ}` of `H` and `ℒ′`; `Im P = Re τ/2`. -/
def n76_gc_P (ρ φ : ℝ) : ℂ := (7 * π / 6 : ℂ) + (n76_gc_lP ρ φ : ℂ) * cexp (φ * I)

lemma n76_gc_lP_sin {ρ φ : ℝ} (hs : 0 < Real.sin φ) :
    n76_gc_lP ρ φ * Real.sin φ = ρ * Real.cos φ / 2 := by
  rw [n76_gc_lP]; field_simp

lemma n76_gc_lP_nonneg {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) (hs : 0 < Real.sin φ) :
    0 ≤ n76_gc_lP ρ φ := by
  rw [n76_gc_lP]; positivity

lemma n76_gc_P_im {ρ φ : ℝ} (hs : 0 < Real.sin φ) : (n76_gc_P ρ φ).im = ρ * Real.cos φ / 2 := by
  rw [n76_gc_P, show (7 * π / 6 : ℂ) = ((7 * π / 6 : ℝ) : ℂ) by push_cast; ring, n76_gc_xy_im,
    n76_gc_lP_sin hs]

/-- `−κs² + Ls ≤ (L + 1)²/(4κ) − s`. -/
lemma n76_gc_quad {κ L s : ℝ} (hκ : 0 < κ) : -(κ * s ^ 2) + L * s ≤ (L + 1) ^ 2 / (4 * κ) - s := by
  have h := sq_nonneg (2 * κ * s - (L + 1))
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  nlinarith

/-- `(z; Q)_∞` is bounded below where `Im u ≥ Re τ/2`. -/
lemma n76_gc_zQ_low {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) {τ : ℂ}
    (hτ : τ = ρ * cexp (φ * I)) {u : ℂ} (hu : ρ * Real.cos φ / 2 ≤ u.im) :
    Real.exp (-(Real.exp (-(ρ * Real.cos φ / 2)) / ((1 - Real.exp (-(ρ * Real.cos φ / 2))) *
      (1 - Real.exp (-2 * (ρ * Real.cos φ)))))) ≤
      ‖qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ))‖ := by
  refine norm_qPochhammerInf_ge_exp_of_le ?_ (Real.exp_lt_one_iff.2 (by nlinarith))
    (n76_gc_norm_Q hτ).le (Real.exp_lt_one_iff.2 (by nlinarith))
  rw [n76_gc_norm_z]; exact Real.exp_le_exp.2 (by linarith)

/-- The constant of `n76_gc_zQ_low`. -/
def n76_gc_m1 (ρ φ : ℝ) : ℝ :=
  Real.exp (-(Real.exp (-(ρ * Real.cos φ / 2)) / ((1 - Real.exp (-(ρ * Real.cos φ / 2))) *
      (1 - Real.exp (-2 * (ρ * Real.cos φ))))))

lemma n76_gc_zQ_ne {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) {τ : ℂ}
    (hτ : τ = ρ * cexp (φ * I)) {u : ℂ} (hu : ρ * Real.cos φ / 2 ≤ u.im) :
    qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ)) ≠ 0 :=
  norm_pos_iff.1 ((Real.exp_pos _).trans_le (n76_gc_zQ_low hρ hc hτ hu))

/-- `𝔑` is holomorphic on `Im u > 0`. -/
lemma n76_gc_N_diff {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) {τ : ℂ}
    (hτ : τ = ρ * cexp (φ * I)) {u : ℂ} (hu : 0 < u.im) : DifferentiableAt ℂ (n76_N τ) u := by
  have hτr : 0 < τ.re := by rw [n76_gc_tau_re hτ]; positivity
  have hQ : ‖cexp (-2 * τ)‖ < 1 := n76_norm_Q hτr
  have hne : qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ)) ≠ 0 := by
    refine qPochhammerInf_ne_zero _ hQ fun i h ↦ ?_
    have h1 := congrArg norm h
    rw [norm_mul, norm_pow, n76_gc_norm_z, norm_one] at h1
    have h2 : Real.exp (-u.im) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h3 : ‖cexp (-2 * τ)‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hQ.le
    nlinarith [Real.exp_pos (-u.im), pow_nonneg (norm_nonneg (cexp (-2 * τ))) i]
  have hq1 := (differentiable_qPochhammerInf hQ).differentiableAt (x := I * cexp (I * u))
  have hq2 := (differentiable_qPochhammerInf (n76_norm_p2_lt hτr)).differentiableAt
    (x := cexp (-(π * (u + π / 2)) / τ))
  unfold n76_N n76_M n76_ic n76_zt
  refine DifferentiableAt.div ?_ (by fun_prop) (Complex.exp_ne_zero _)
  refine DifferentiableAt.mul (DifferentiableAt.div (by fun_prop) ?_ hne) ?_
  · exact hq1.comp (f := fun u ↦ I * cexp (I * u)) u (by fun_prop)
  · exact hq2.comp (f := fun u ↦ cexp (-(π * (u + π / 2)) / τ)) u (by fun_prop)

/-- **`Σ₁`**: `‖𝔑(P + a + ce)‖ ≤ C·e^{−(a+c)}` for `a, c ≥ 0`. -/
theorem n76_gc_S1 {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) (hs : 0 < Real.sin φ) {τ : ℂ}
    (hτ : τ = ρ * cexp (φ * I)) :
    ∃ C : ℝ, ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      ‖n76_N τ (n76_gc_P ρ φ + a * 1 + c * cexp (φ * I))‖ ≤ C * Real.exp (-(a + c)) := by
  have hτr : 0 < τ.re := by rw [n76_gc_tau_re hτ]; positivity
  set C₀ := Real.cos φ
  set lP := n76_gc_lP ρ φ
  have hlP := n76_gc_lP_nonneg hρ hc hs
  set m1 := n76_gc_m1 ρ φ
  have hm1 : 0 < m1 := Real.exp_pos _
  set Lg := Real.log ‖n76_p2 τ‖⁻¹
  have hLg : Lg = 2 * π ^ 2 * C₀ / ρ := n76_gc_logp2 hρ hτ hc
  set K := ((7 * π / 6 + π / 2) * C₀ + lP) * π / ρ
  set κ := C₀ / (2 * ρ)
  have hκ : 0 < κ := by positivity
  set Bc := 2 * Real.exp (1 / (1 - ‖n76_p2 τ‖)) * Real.exp (Lg / 8)
  refine ⟨Bc / m1 * Real.exp K * Real.exp ((π / ρ + 1) ^ 2 / (4 * κ)), fun a c ha hc0 ↦ ?_⟩
  set x := 7 * π / 6 + a
  set y := lP + c
  have hu : n76_gc_P ρ φ + a * 1 + c * cexp (φ * I) = (x : ℂ) + y * cexp (φ * I) := by
    simp only [n76_gc_P, x, y]; push_cast; ring
  rw [hu]
  set u := (x : ℂ) + y * cexp (φ * I)
  have him : u.im = y * Real.sin φ := n76_gc_xy_im φ x y
  have hy : ρ * C₀ / 2 ≤ u.im := by
    rw [him, ← n76_gc_lP_sin hs]; nlinarith
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  refine (n76_gc_master hτr u).trans ?_
  -- the factors
  have h1 : ‖cexp (-u ^ 2 / (2 * τ))‖ ≤ Real.exp (-(κ * (a + c) ^ 2)) := by
    rw [n76_gc_norm_gauss, n76_gc_sq_re hρ hτ]
    refine Real.exp_le_exp.2 ?_
    have hxy : a + c ≤ x + y := by simp only [x, y]; nlinarith [Real.pi_pos]
    have h2 : C₀ * (a + c) ^ 2 ≤ C₀ * x ^ 2 + 2 * x * y + C₀ * y ^ 2 := by
      have hc1 : C₀ ≤ 1 := Real.cos_le_one φ
      have : C₀ * (a + c) ^ 2 ≤ C₀ * (x + y) ^ 2 := by gcongr
      nlinarith [mul_nonneg hx0 hy0]
    simp only [κ]
    rw [show -((C₀ * x ^ 2 + 2 * x * y + C₀ * y ^ 2) / ρ) / 2 =
      -((C₀ * x ^ 2 + 2 * x * y + C₀ * y ^ 2) / (2 * ρ)) by ring, neg_le_neg_iff,
      div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    exact h2
  have h2 : ‖cexp (I * u / 2)‖ ≤ 1 := by
    rw [n76_gc_norm_half]; exact Real.exp_le_one_iff.2 (by nlinarith)
  have h3 := n76_gc_zQ_low hρ hc hτ hy
  have hlx : Real.log ‖n76_zt τ u‖ = -(π * (((x + π / 2) * C₀ + y) / ρ)) := by
    rw [n76_gc_log_zt, n76_gc_hat_re hρ hτ]
  have hlx0 : Real.log ‖n76_zt τ u‖ ≤ 0 := by
    rw [hlx]; have : 0 ≤ ((x + π / 2) * C₀ + y) / ρ := by positivity
    nlinarith [Real.pi_pos]
  have h4 : n76_gc_Bp τ (Real.log ‖n76_zt τ u‖) = Bc := by
    rw [n76_gc_Bp, max_eq_right hlx0]; simp [Bc, Lg]
  have h5 : Real.exp (-Real.log ‖n76_zt τ u‖) ≤ Real.exp K * Real.exp (π / ρ * (a + c)) := by
    rw [← Real.exp_add, hlx, neg_neg]
    refine Real.exp_le_exp.2 ?_
    simp only [K, x, y]
    have hX : (7 * π / 6 + a + π / 2) * C₀ + (lP + c) ≤
        (7 * π / 6 + π / 2) * C₀ + lP + (a + c) := by nlinarith [Real.cos_le_one φ]
    have : π * ((7 * π / 6 + a + π / 2) * C₀ + (lP + c)) / ρ ≤
        π * ((7 * π / 6 + π / 2) * C₀ + lP + (a + c)) / ρ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX Real.pi_pos.le) hρ.le
    have e1 : π * ((7 * π / 6 + π / 2) * C₀ + lP + (a + c)) / ρ =
        ((7 * π / 6 + π / 2) * C₀ + lP) * π / ρ + π / ρ * (a + c) := by ring
    linarith [show π * (((7 * π / 6 + a + π / 2) * C₀ + (lP + c)) / ρ) =
      π * ((7 * π / 6 + a + π / 2) * C₀ + (lP + c)) / ρ by ring]
  rw [h4]
  have hq := n76_gc_quad (L := π / ρ) (s := a + c) hκ
  have hBc : 0 ≤ Bc := by positivity
  calc ‖cexp (-u ^ 2 / (2 * τ))‖ * ‖cexp (I * u / 2)‖ /
        ‖qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ))‖ * Bc *
        Real.exp (-Real.log ‖n76_zt τ u‖)
      ≤ Real.exp (-(κ * (a + c) ^ 2)) * 1 / m1 * Bc *
        (Real.exp K * Real.exp (π / ρ * (a + c))) := by
        gcongr
        exact h3
    _ = Bc / m1 * Real.exp K * Real.exp (-(κ * (a + c) ^ 2) + π / ρ * (a + c)) := by
        rw [Real.exp_add]; field_simp
    _ ≤ Bc / m1 * Real.exp K * Real.exp ((π / ρ + 1) ^ 2 / (4 * κ) - (a + c)) := by
        gcongr
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

/-! ### The left half of `H` -/

/-- The exponent on the left half of `H`: `x²cos φ/(2ρ)` from `𝔦` against `x²cos φ/(4ρ)` from
`(z̃₀; p²)_∞`. -/
lemma n76_gc_Hexp {C ρ l c' : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (hl : 0 ≤ l) (hc' : 0 ≤ c') :
    ∃ D : ℝ, ∀ x : ℝ, -((C * x ^ 2 + 2 * x * l + C * l ^ 2) / ρ) / 2 +
      ((x + π / 2) * C + l) ^ 2 / (4 * ρ * C) + c' * (π * |(x + π / 2) * C + l| / ρ) +
      π * ((x + π / 2) * C + l) / ρ ≤ D - |x| := by
  set B := |C * π / 4 - l / 2| / ρ + (c' + 1) * π * C / ρ
  set κ := C / (4 * ρ)
  have hκ : 0 < κ := by positivity
  set c1 := -(C * l ^ 2) / (2 * ρ) + C * π ^ 2 / (16 * ρ) + π * l / (4 * ρ) + l ^ 2 / (4 * ρ * C)
  refine ⟨c1 + (c' + 1) * π * (C * π / 2 + l) / ρ + (B + 1) ^ 2 / (4 * κ), fun x ↦ ?_⟩
  have e1 : -((C * x ^ 2 + 2 * x * l + C * l ^ 2) / ρ) / 2 +
      ((x + π / 2) * C + l) ^ 2 / (4 * ρ * C) =
        -(κ * x ^ 2) + (C * π / 4 - l / 2) * x / ρ + c1 := by
    simp only [κ, c1]; field_simp; ring
  have hw : |(x + π / 2) * C + l| ≤ C * |x| + (C * π / 2 + l) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hC, abs_of_nonneg hl]
    have := abs_add_le x (π / 2)
    rw [abs_of_pos (by positivity : (0 : ℝ) < π / 2)] at this
    nlinarith
  have hw2 : π * ((x + π / 2) * C + l) / ρ ≤ π * |(x + π / 2) * C + l| / ρ := by
    gcongr; exact le_abs_self _
  have hlin : (C * π / 4 - l / 2) * x / ρ ≤ |C * π / 4 - l / 2| / ρ * |x| := by
    calc (C * π / 4 - l / 2) * x / ρ ≤ |C * π / 4 - l / 2| * |x| / ρ :=
          div_le_div_of_nonneg_right (by rw [← abs_mul]; exact le_abs_self _) hρ.le
      _ = _ := by ring
  have hq := n76_gc_quad (κ := κ) (L := B) (s := |x|) hκ
  rw [sq_abs] at hq
  have hpw : π * |(x + π / 2) * C + l| / ρ ≤ π * (C * |x| + (C * π / 2 + l)) / ρ := by gcongr
  have hc1 : c' * (π * |(x + π / 2) * C + l| / ρ) ≤ c' * (π * (C * |x| + (C * π / 2 + l)) / ρ) :=
    mul_le_mul_of_nonneg_left hpw hc'
  have e2 : c' * (π * (C * |x| + (C * π / 2 + l)) / ρ) + π * (C * |x| + (C * π / 2 + l)) / ρ =
      (c' + 1) * π * C / ρ * |x| + (c' + 1) * π * (C * π / 2 + l) / ρ := by ring
  simp only [B] at hq
  nlinarith

/-- **The left half of `H`**: `‖𝔑(P − r)‖ ≤ C·e^{−r}` for `r ≥ 0`. -/
theorem n76_gc_Hleft {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) (hs : 0 < Real.sin φ) {τ : ℂ}
    (hτ : τ = ρ * cexp (φ * I)) :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → ‖n76_N τ (n76_gc_P ρ φ + r * (-1))‖ ≤ C * Real.exp (-r) := by
  have hτr : 0 < τ.re := by rw [n76_gc_tau_re hτ]; positivity
  set C₀ := Real.cos φ
  set lP := n76_gc_lP ρ φ
  have hlP := n76_gc_lP_nonneg hρ hc hs
  set m1 := n76_gc_m1 ρ φ
  have hm1 : 0 < m1 := Real.exp_pos _
  set Lg := Real.log ‖n76_p2 τ‖⁻¹
  have hLg : Lg = 2 * π ^ 2 * C₀ / ρ := n76_gc_logp2 hρ hτ hc
  have hLg0 : 0 < Lg := by rw [hLg]; positivity
  set c' := 1 / 2 + Real.log 2 / Lg
  have hc' : 0 ≤ c' := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); simp only [c']; positivity
  obtain ⟨D, hD⟩ := n76_gc_Hexp (C := C₀) (l := lP) hc hρ hlP hc'
  set Bc := 2 * Real.exp (1 / (1 - ‖n76_p2 τ‖))
  refine ⟨1 / m1 * Bc * Real.exp (Lg / 8 + D + 7 * π / 6), fun r hr ↦ ?_⟩
  set x := 7 * π / 6 - r
  have hu : n76_gc_P ρ φ + r * (-1) = (x : ℂ) + lP * cexp (φ * I) := by
    simp only [n76_gc_P, x, lP]; push_cast; ring
  rw [hu]
  set u := (x : ℂ) + lP * cexp (φ * I)
  have him : u.im = ρ * C₀ / 2 := by rw [n76_gc_xy_im, n76_gc_lP_sin hs]
  refine (n76_gc_master hτr u).trans ?_
  have h1 : ‖cexp (-u ^ 2 / (2 * τ))‖ =
      Real.exp (-((C₀ * x ^ 2 + 2 * x * lP + C₀ * lP ^ 2) / ρ) / 2) := by
    rw [n76_gc_norm_gauss, n76_gc_sq_re hρ hτ]
  have h2 : ‖cexp (I * u / 2)‖ ≤ 1 := by
    rw [n76_gc_norm_half]
    exact Real.exp_le_one_iff.2 (by rw [him]; have : 0 < ρ * C₀ := (by positivity); linarith)
  have h3 := n76_gc_zQ_low hρ hc hτ (u := u) (by rw [him])
  set w := (x + π / 2) * C₀ + lP
  have hlx : Real.log ‖n76_zt τ u‖ = -(π * w / ρ) := by
    rw [n76_gc_log_zt, n76_gc_hat_re hρ hτ]; ring
  have hmax2 : max (Real.log ‖n76_zt τ u‖) 0 ^ 2 / (2 * Lg) ≤ w ^ 2 / (4 * ρ * C₀) := by
    have : max (Real.log ‖n76_zt τ u‖) 0 ^ 2 ≤ Real.log ‖n76_zt τ u‖ ^ 2 := by
      rcases le_total (Real.log ‖n76_zt τ u‖) 0 with h | h
      · rw [max_eq_right h]; nlinarith [sq_nonneg (Real.log ‖n76_zt τ u‖)]
      · rw [max_eq_left h]
    calc max (Real.log ‖n76_zt τ u‖) 0 ^ 2 / (2 * Lg) ≤ Real.log ‖n76_zt τ u‖ ^ 2 / (2 * Lg) := by
          gcongr
      _ = w ^ 2 / (4 * ρ * C₀) := by rw [hlx, hLg]; field_simp; ring
  have hmax1 : max (Real.log ‖n76_zt τ u‖) 0 ≤ π * |w| / ρ := by
    refine max_le ?_ (by positivity)
    rw [hlx]
    have := neg_abs_le w
    have : -(π * w / ρ) = π * (-w) / ρ := by ring
    rw [this]; gcongr; linarith [neg_abs_le w]
  have h4 : n76_gc_Bp τ (Real.log ‖n76_zt τ u‖) ≤
      Bc * Real.exp (Lg / 8 + w ^ 2 / (4 * ρ * C₀) + c' * (π * |w| / ρ)) := by
    rw [n76_gc_Bp]
    gcongr
  have h5 : Real.exp (-Real.log ‖n76_zt τ u‖) = Real.exp (π * w / ρ) := by rw [hlx, neg_neg]
  have hDx := hD x
  have hx : r - 7 * π / 6 ≤ |x| := by
    have := neg_abs_le x; simp only [x] at this; linarith
  rw [h1, h5]
  have hBc : 0 ≤ Bc := by positivity
  calc Real.exp (-((C₀ * x ^ 2 + 2 * x * lP + C₀ * lP ^ 2) / ρ) / 2) * ‖cexp (I * u / 2)‖ /
        ‖qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ))‖ *
        n76_gc_Bp τ (Real.log ‖n76_zt τ u‖) * Real.exp (π * w / ρ)
      ≤ Real.exp (-((C₀ * x ^ 2 + 2 * x * lP + C₀ * lP ^ 2) / ρ) / 2) * 1 / m1 *
        (Bc * Real.exp (Lg / 8 + w ^ 2 / (4 * ρ * C₀) + c' * (π * |w| / ρ))) *
        Real.exp (π * w / ρ) := by
        gcongr
        all_goals first | exact h3 | exact n76_gc_Bp_nonneg _ _
    _ = 1 / m1 * Bc * Real.exp (Lg / 8 + (-((C₀ * x ^ 2 + 2 * x * lP + C₀ * lP ^ 2) / ρ) / 2 +
        w ^ 2 / (4 * ρ * C₀) + c' * (π * |w| / ρ) + π * w / ρ)) := by
        simp only [Real.exp_add]; ring
    _ ≤ 1 / m1 * Bc * Real.exp (Lg / 8 + (D - |x|)) := by gcongr
    _ ≤ 1 / m1 * Bc * Real.exp (Lg / 8 + D + 7 * π / 6 + -r) := by
        gcongr _ * Real.exp ?_; linarith
    _ = _ := by rw [Real.exp_add (Lg / 8 + D + 7 * π / 6)]; ring

/-! ### Growth away from `𝖦` -/

lemma n76_gc_zQn (τ u : ℂ) (n : ℕ) :
    I * cexp (I * u) * cexp (-2 * τ) ^ n = cexp (I * (u + π / 2 + 2 * n * τ * I)) := by
  rw [n76_I_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; ring_nf; rw [I_sq]; ring

/-- **Growth away from `𝖦`**: if `|û − (2πk − 2jτi)| ≥ δ` for all `k ∈ ℤ`, `j ≥ 0`, then
`(z; Q)_∞ ≠ 0` and `‖𝔑(u)‖ ≤ A·e^{B(1+‖u‖)²}`. -/
theorem n76_gc_growth {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) {τ : ℂ}
    (hτ : τ = ρ * cexp (φ * I)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ u : ℂ,
      (∀ k : ℤ, ∀ j : ℕ, δ ≤ ‖u + π / 2 - (2 * π * k - 2 * j * τ * I)‖) →
      qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ)) ≠ 0 ∧
      ‖n76_N τ u‖ ≤ A * Real.exp (B * (1 + ‖u‖) ^ 2) := by
  have hτr : 0 < τ.re := by rw [n76_gc_tau_re hτ]; positivity
  set Q := cexp (-2 * τ)
  have hQ : ‖Q‖ < 1 := n76_norm_Q hτr
  have hQ0 : Q ≠ 0 := Complex.exp_ne_zero _
  set d := n48_fm δ
  have hd0 : 0 < d := n48_fm_pos hδ
  have hd1 : d ≤ 1 := by
    have : d ≤ 1 - Real.exp (-(δ / 2)) := min_le_left _ _
    linarith [Real.exp_pos (-(δ / 2))]
  set mδ := d ^ 2 * Real.sqrt ‖Q‖ * qPochhammerInf ‖Q‖ ‖Q‖ ^ 2
  have hmδ : 0 < mδ := by
    have := qPochhammerInf_norm_pos hQ
    have : 0 < Real.sqrt ‖Q‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hQ0)
    positivity
  set Lg := Real.log ‖n76_p2 τ‖⁻¹
  have hLg : Lg = 2 * π ^ 2 * Real.cos φ / ρ := n76_gc_logp2 hρ hτ hc
  have hLg0 : 0 < Lg := by rw [hLg]; positivity
  set c' := 1 / 2 + Real.log 2 / Lg
  have hc' : 0 ≤ c' := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); simp only [c']; positivity
  set Bc := 2 * Real.exp (1 / (1 - ‖n76_p2 τ‖))
  have hBc : 0 ≤ Bc := by positivity
  set B := 1 / (2 * ρ) + 1 / 2 + (2 * π / ρ) ^ 2 / (2 * Lg) + (c' + 1) * (2 * π / ρ)
  refine ⟨1 / mδ * Bc * Real.exp (Lg / 8), B, by positivity, by positivity, fun u hu ↦ ?_⟩
  have hlow : mδ ≤ ‖qPochhammerInf (I * cexp (I * u)) Q‖ := by
    have h := norm_qPochhammerInf_ge (v := I * cexp (I * u)) hQ0 hQ hd0 hd1 fun n ↦ by
      rw [n76_gc_zQn]
      refine n48_fone_sub_exp_ge hδ fun k ↦ ?_
      have := hu k n
      rwa [show u + π / 2 - (2 * π * k - 2 * n * τ * I) =
        u + π / 2 + 2 * n * τ * I - 2 * π * k by ring] at this
    refine le_trans ?_ h
    have : 1 ≤ Real.exp (max (Real.log ‖I * cexp (I * u)‖) 0 ^ 2 /
        (2 * Real.log ‖Q‖⁻¹)) := by
      have : 0 < Real.log ‖Q‖⁻¹ := Real.log_pos (one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 hQ0, hQ⟩)
      exact Real.one_le_exp (by positivity)
    have : 0 ≤ mδ := hmδ.le
    nlinarith
  have hne : qPochhammerInf (I * cexp (I * u)) Q ≠ 0 :=
    norm_pos_iff.1 (hmδ.trans_le hlow)
  refine ⟨hne, (n76_gc_master hτr u).trans ?_⟩
  set s := 1 + ‖u‖
  have hs1 : 1 ≤ s := by simp only [s]; linarith [norm_nonneg u]
  have hus : ‖u‖ ≤ s := by simp only [s]; linarith
  have hhat : ‖u + π / 2‖ ≤ 2 * s := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    simp only [Complex.norm_ofNat, s]; linarith [Real.pi_lt_four]
  have h1 : ‖cexp (-u ^ 2 / (2 * τ))‖ ≤ Real.exp (s ^ 2 / (2 * ρ)) := by
    rw [n76_gc_norm_gauss]
    refine Real.exp_le_exp.2 ?_
    have := n76_gc_abs_re_div hρ hτ (u ^ 2)
    rw [norm_pow] at this
    have h2 : ‖u‖ ^ 2 ≤ s ^ 2 := by gcongr
    have h3 : -(u ^ 2 / τ).re / 2 ≤ ‖u‖ ^ 2 / ρ / 2 := by linarith [neg_abs_le (u ^ 2 / τ).re]
    calc -(u ^ 2 / τ).re / 2 ≤ ‖u‖ ^ 2 / ρ / 2 := h3
      _ ≤ s ^ 2 / ρ / 2 := by gcongr
      _ = s ^ 2 / (2 * ρ) := by ring
  have h2 : ‖cexp (I * u / 2)‖ ≤ Real.exp (s ^ 2 / 2) := by
    rw [n76_gc_norm_half]
    refine Real.exp_le_exp.2 ?_
    have := neg_abs_le u.im
    have := abs_im_le_norm u
    nlinarith
  set lx := Real.log ‖n76_zt τ u‖
  have hlx : |lx| ≤ 2 * π / ρ * s := by
    simp only [lx]; rw [n76_gc_log_zt, abs_neg, abs_mul, abs_of_pos Real.pi_pos]
    have := n76_gc_abs_re_div hρ hτ (u + π / 2)
    calc π * |((u + ↑π / 2) / τ).re| ≤ π * (‖u + π / 2‖ / ρ) := by gcongr
      _ ≤ π * (2 * s / ρ) := by gcongr
      _ = _ := by ring
  have hmax : max lx 0 ≤ 2 * π / ρ * s := max_le ((le_abs_self _).trans hlx) (by positivity)
  have hmax2 : max lx 0 ^ 2 ≤ (2 * π / ρ * s) ^ 2 := by
    have : 0 ≤ max lx 0 := le_max_right _ _
    gcongr
  have h4 : n76_gc_Bp τ lx ≤ Bc * Real.exp (Lg / 8 + (2 * π / ρ) ^ 2 / (2 * Lg) * s ^ 2 +
      c' * (2 * π / ρ) * s ^ 2) := by
    rw [n76_gc_Bp]
    gcongr Bc * Real.exp ?_
    have hss : s ≤ s ^ 2 := by nlinarith
    have e1 : (2 * π / ρ * s) ^ 2 / (2 * Lg) = (2 * π / ρ) ^ 2 / (2 * Lg) * s ^ 2 := by ring
    have h5 : max lx 0 ^ 2 / (2 * Lg) ≤ (2 * π / ρ * s) ^ 2 / (2 * Lg) := by gcongr
    have h6 : c' * max lx 0 ≤ c' * (2 * π / ρ) * s ^ 2 := by
      rw [mul_assoc]; gcongr; calc max lx 0 ≤ 2 * π / ρ * s := hmax
        _ ≤ 2 * π / ρ * s ^ 2 := by gcongr
    simp only [c'] at h6 ⊢
    linarith
  have h5 : Real.exp (-lx) ≤ Real.exp (2 * π / ρ * s ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have hss : s ≤ s ^ 2 := by nlinarith
    have : 2 * π / ρ * s ≤ 2 * π / ρ * s ^ 2 := by gcongr
    linarith [neg_abs_le lx]
  calc ‖cexp (-u ^ 2 / (2 * τ))‖ * ‖cexp (I * u / 2)‖ / ‖qPochhammerInf (I * cexp (I * u)) Q‖ *
        n76_gc_Bp τ lx * Real.exp (-lx)
      ≤ Real.exp (s ^ 2 / (2 * ρ)) * Real.exp (s ^ 2 / 2) / mδ *
        (Bc * Real.exp (Lg / 8 + (2 * π / ρ) ^ 2 / (2 * Lg) * s ^ 2 +
          c' * (2 * π / ρ) * s ^ 2)) * Real.exp (2 * π / ρ * s ^ 2) := by
        gcongr
        exact n76_gc_Bp_nonneg _ _
    _ = 1 / mδ * Bc * Real.exp (Lg / 8) * Real.exp (B * s ^ 2) := by
        rw [show B * s ^ 2 = s ^ 2 / (2 * ρ) + s ^ 2 / 2 + (2 * π / ρ) ^ 2 / (2 * Lg) * s ^ 2 +
          c' * (2 * π / ρ) * s ^ 2 + 2 * π / ρ * s ^ 2 by simp only [B]; ring]
        simp only [Real.exp_add]
        field_simp

end MockTheta.N76
