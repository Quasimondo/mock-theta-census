module

public import MockTheta.N52CAP275
public import MockTheta.N49Li2
public import MockTheta.LemmaP185
import Mathlib.Tactic

/-!
# v220 Lemma P275 (a): `E⁺(Y; σ) ≤ 0.03`

`E⁺(Y; σ) = −Y²/8 − ½·Re[(Li₂(−e^{−Yτ₁}) + π²/12)/τ₁]`, `τ₁ = 1 + iσ` (the first form of v220,
`n69_f_Ep`). Its derivative in `Y` is `−Y/4 − ½log|1 + e^{−Yτ₁}| = −¼log(4sinh²(Y/2) +
4cos²(Yσ/2))` (`|1 + e^{−w}|² = e^{−Re w}|2cosh(w/2)|²`). Instead of the cell certificate of
the text the proof uses this formula: with `t = Y|σ|/2`, `Φ(T) = (|σ|/2)E⁺(2T/|σ|; σ)` has
`Φ′(t) = g(t) = −¼log(4sinh²(t/|σ|) + 4cos²t)`. On each period `[kπ, kπ + π]`, outside the
window `|t − kπ − π/2| ≤ δ`, `δ = π/(2(|σ| + 1))`, `g ≤ −½log|2cos t|` (antiderivative
`¼Cl₂(2t ± π)`), and in the window `g ≤ −½log(2a)`, `a = sinh((π/2 − δ)/|σ|) ≥ δ`. So the
increase of `Φ` over a period is at most `−½Cl₂(2δ) − δlog(2a) ≤ −δ ≤ 0`
(`Cl₂(x) ≥ x − x log x`), and inside a period at most `¼Cl₂(π/3) − δ`. Hence
`E⁺ ≤ (2/|σ|)·max(0, ¼Cl₂(π/3) − π/(2(|σ| + 1))) ≤ 0.0224` for every `σ` (not only `|σ| ≤ 30`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N69

open MockTheta.V189 MockTheta.N52 MockTheta.N49

/-! ### The derivative of `Re[Li₂(c·e^{−Yτ₁})/τ₁]` -/

lemma n69_f_hasDerivAt_reA {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).re) f'.re x := by
  convert (Complex.reCLM.hasFDerivAt).comp_hasDerivAt x h using 1 <;> rfl

lemma n69_f_tau_ne (σ : ℝ) : (1 + σ * I : ℂ) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma n69_f_norm_w (Y σ : ℝ) : ‖cexp (-(Y : ℂ) * (1 + σ * I))‖ = Real.exp (-Y) := by
  rw [Complex.norm_exp]; simp

lemma n69_f_hasDerivAt_w (Y σ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ cexp (-(y : ℂ) * (1 + σ * I)))
      (cexp (-(Y : ℂ) * (1 + σ * I)) * (-(1 + σ * I))) Y := by
  have h := (((hasDerivAt_id (Y : ℂ)).neg.mul_const (1 + σ * I)).cexp).comp_ofReal
  simpa using h

/-- `d/dY Li₂(c·e^{−Yτ₁}) = τ₁·log(1 − c·e^{−Yτ₁})`. -/
lemma n69_f_hasDerivAt_Li2w {c : ℂ} (hc : c ≠ 0) {Y σ : ℝ}
    (hz : c * cexp (-(Y : ℂ) * (1 + σ * I)) ∈ Uslit) :
    HasDerivAt (fun y : ℝ ↦ Li2c (c * cexp (-(y : ℂ) * (1 + σ * I))))
      ((1 + σ * I) * Complex.log (1 - c * cexp (-(Y : ℂ) * (1 + σ * I)))) Y := by
  have h := (hasDerivAt_Li2c hz).comp Y ((n69_f_hasDerivAt_w Y σ).const_mul c)
  refine h.congr_deriv ?_
  have hz0 : c * cexp (-(Y : ℂ) * (1 + σ * I)) ≠ 0 := mul_ne_zero hc (Complex.exp_ne_zero _)
  rw [fL_eq hz0]
  field_simp

/-- `|1 + e^{−Yτ₁}|² = e^{−Y}(4sinh²(Y/2) + 4cos²(Yσ/2))`. -/
lemma n69_f_normsq_plus (Y σ : ℝ) :
    ‖1 + cexp (-(Y : ℂ) * (1 + σ * I))‖ ^ 2 = Real.exp (-Y) *
      (4 * Real.sinh (Y / 2) ^ 2 + 4 * Real.cos (Y * σ / 2) ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (cexp (-(Y : ℂ) * (1 + σ * I))).re = Real.exp (-Y) * Real.cos (Y * σ) := by
    rw [Complex.exp_re]; simp
  have him : (cexp (-(Y : ℂ) * (1 + σ * I))).im = -(Real.exp (-Y) * Real.sin (Y * σ)) := by
    rw [Complex.exp_im]; simp
  simp only [add_re, add_im, one_re, one_im, hre, him]
  have h1 : Real.sinh (Y / 2) ^ 2 = (Real.exp Y + Real.exp (-Y) - 2) / 4 := by
    rw [Real.sinh_eq]
    have e1 : Real.exp (Y / 2) ^ 2 = Real.exp Y := by rw [← Real.exp_nat_mul]; ring_nf
    have e2 : Real.exp (-(Y / 2)) ^ 2 = Real.exp (-Y) := by rw [← Real.exp_nat_mul]; ring_nf
    have e3 : Real.exp (Y / 2) * Real.exp (-(Y / 2)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [e1, e2, e3]
  have h2 : Real.cos (Y * σ / 2) ^ 2 = 1 / 2 + Real.cos (Y * σ) / 2 := by
    rw [Real.cos_sq]; ring_nf
  have h3 : Real.exp Y * Real.exp (-Y) = 1 := by rw [← Real.exp_add]; simp
  have hs := Real.sin_sq_add_cos_sq (Y * σ)
  rw [h1, h2]
  linear_combination (-1 : ℝ) * h3 + Real.exp (-Y) ^ 2 * hs

/-- `log|1 + e^{−Yτ₁}| = (log(4sinh²(Y/2) + 4cos²(Yσ/2)) − Y)/2`. -/
lemma n69_f_log_plus {Y σ : ℝ} (h0 : 1 + cexp (-(Y : ℂ) * (1 + σ * I)) ≠ 0) :
    Real.log ‖1 + cexp (-(Y : ℂ) * (1 + σ * I))‖ =
      (Real.log (4 * Real.sinh (Y / 2) ^ 2 + 4 * Real.cos (Y * σ / 2) ^ 2) - Y) / 2 := by
  have hn : 0 < ‖1 + cexp (-(Y : ℂ) * (1 + σ * I))‖ := norm_pos_iff.2 h0
  have hq := n69_f_normsq_plus Y σ
  have hQ : 0 < 4 * Real.sinh (Y / 2) ^ 2 + 4 * Real.cos (Y * σ / 2) ^ 2 := by
    have : 0 < Real.exp (-Y) * (4 * Real.sinh (Y / 2) ^ 2 + 4 * Real.cos (Y * σ / 2) ^ 2) := by
      rw [← hq]; positivity
    exact pos_of_mul_pos_right this (Real.exp_pos _).le
  have := congrArg Real.log hq
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hQ.ne', Real.log_exp] at this
  push_cast at this
  linarith

/-! ### `E⁺` -/

/-- `E⁺(Y; σ) = −Y²/8 − ½·Re[(Li₂(−e^{−Yτ₁}) + π²/12)/τ₁]`, `τ₁ = 1 + iσ` (v220). -/
def n69_f_Ep (Y σ : ℝ) : ℝ :=
  -Y ^ 2 / 8 - ((V210.Li2 (-cexp (-(Y : ℂ) * (1 + σ * I))) + (π : ℂ) ^ 2 / 12) / (1 + σ * I)).re / 2

/-- `E⁺` with the principal `Li2c` (equal to `E⁺` for `Y ≥ 0`). -/
def n69_f_Epc (Y σ : ℝ) : ℝ :=
  -Y ^ 2 / 8 - ((Li2c (-cexp (-(Y : ℂ) * (1 + σ * I))) + (π : ℂ) ^ 2 / 12) / (1 + σ * I)).re / 2

lemma n69_f_uslit_ne_one {z : ℂ} (hz : z ∈ Uslit) : z ≠ 1 := by
  rintro rfl
  exact slitPlane_ne_zero hz (by ring)

lemma n69_f_mem_plus {Y : ℝ} (hY : 0 ≤ Y) (σ : ℝ) :
    -1 * cexp (-(Y : ℂ) * (1 + σ * I)) ∈ Uslit := by
  refine mem_Ud_of_norm_le ?_ ?_
  · rw [norm_mul, norm_neg, norm_one, one_mul, n69_f_norm_w]
    exact Real.exp_le_one_iff.2 (by linarith)
  · intro h
    have h1 := congrArg norm h
    rw [norm_mul, norm_neg, norm_one, one_mul, n69_f_norm_w, Real.exp_eq_one_iff] at h1
    have hY0 : Y = 0 := by linarith
    rw [hY0] at h
    norm_num at h

lemma n69_f_Ep_eq {Y : ℝ} (hY : 0 ≤ Y) (σ : ℝ) : n69_f_Ep Y σ = n69_f_Epc Y σ := by
  have hm := n69_f_mem_plus hY σ
  rw [neg_one_mul] at hm
  rw [n69_f_Ep, n69_f_Epc, Li2c_eq_Li2 _ (n69_f_uslit_ne_one hm)]
  rw [norm_neg, n69_f_norm_w]; exact Real.exp_le_one_iff.2 (by linarith)

lemma n69_f_Epc_zero (σ : ℝ) : n69_f_Epc 0 σ = 0 := by
  simp [n69_f_Epc, n49_Li2c_neg_one]

/-- `d/dY E⁺(Y; σ) = −¼log(4sinh²(Y/2) + 4cos²(Yσ/2))` for `Y ≥ 0`. -/
lemma n69_f_hasDerivAt_Epc {Y : ℝ} (hY : 0 ≤ Y) (σ : ℝ) :
    HasDerivAt (fun y ↦ n69_f_Epc y σ)
      (-(Real.log (4 * Real.sinh (Y / 2) ^ 2 + 4 * Real.cos (Y * σ / 2) ^ 2)) / 4) Y := by
  have hm := n69_f_mem_plus hY σ
  have hL := n69_f_hasDerivAt_Li2w (by norm_num) hm
  have hR := n69_f_hasDerivAt_reA ((hL.add_const ((π : ℂ) ^ 2 / 12)).div_const (1 + σ * I))
  have hP := ((hasDerivAt_pow 2 Y).neg.div_const 8).sub (hR.div_const 2)
  have h0 : 1 + cexp (-(Y : ℂ) * (1 + σ * I)) ≠ 0 := by
    have := slitPlane_ne_zero hm
    simpa [sub_eq_add_neg] using this
  have e : ((1 + σ * I) * Complex.log (1 - -1 * cexp (-(Y : ℂ) * (1 + σ * I))) /
      (1 + σ * I)).re = Real.log ‖1 + cexp (-(Y : ℂ) * (1 + σ * I))‖ := by
    rw [mul_div_cancel_left₀ _ (n69_f_tau_ne σ), Complex.log_re]
    congr 2; ring
  convert hP using 1
  · funext y; simp only [n69_f_Epc, neg_one_mul, Pi.sub_apply, Pi.neg_apply]
  · rw [e, n69_f_log_plus h0]; push_cast; ring

/-! ### The rescaled function `Φ` -/

/-- `Φ(T) = (|σ|/2)·E⁺(2T/|σ|; σ)` (principal form). -/
def n69_f_Phi (σ T : ℝ) : ℝ := |σ| / 2 * n69_f_Epc (2 * T / |σ|) σ

/-- `g(t) = −¼log(4sinh²(t/|σ|) + 4cos²t)`. -/
def n69_f_g (σ t : ℝ) : ℝ :=
  -(Real.log (4 * Real.sinh (t / |σ|) ^ 2 + 4 * Real.cos t ^ 2)) / 4

lemma n69_f_hasDerivAt_Phi {σ T : ℝ} (hσ : σ ≠ 0) (hT : 0 ≤ T) :
    HasDerivAt (n69_f_Phi σ) (n69_f_g σ T) T := by
  have ha : 0 < |σ| := abs_pos.2 hσ
  have hY : 0 ≤ 2 * T / |σ| := by positivity
  have h1 : HasDerivAt (fun T : ℝ ↦ 2 * T / |σ|) (2 / |σ|) T := by
    simpa using ((hasDerivAt_id T).const_mul 2).div_const |σ|
  have h := ((n69_f_hasDerivAt_Epc hY σ).comp T h1).const_mul (|σ| / 2)
  refine h.congr_deriv ?_
  have e1 : 2 * T / |σ| / 2 = T / |σ| := by ring
  have e2 : Real.cos (2 * T / |σ| * σ / 2) ^ 2 = Real.cos T ^ 2 := by
    rcases lt_or_gt_of_ne hσ with h | h
    · rw [abs_of_neg h, show 2 * T / -σ * σ / 2 = -T by field_simp, Real.cos_neg]
    · rw [abs_of_pos h, show 2 * T / σ * σ / 2 = T by field_simp]
  rw [n69_f_g, e1, e2]
  field_simp

lemma n69_f_contOn_Phi {σ : ℝ} (hσ : σ ≠ 0) {p q : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (n69_f_Phi σ) (Icc p q) := fun _ hx ↦
  (n69_f_hasDerivAt_Phi hσ (hp.trans hx.1)).continuousAt.continuousWithinAt

/-- A function with nonpositive derivative inside `[p, q]` is at most its value at `p`. -/
lemma n69_f_anti {f f' : ℝ → ℝ} {p q : ℝ} (hc : ContinuousOn f (Icc p q))
    (hd : ∀ x ∈ Ioo p q, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Ioo p q, f' x ≤ 0) :
    ∀ x ∈ Icc p q, f x ≤ f p := by
  intro x hx
  have hpq : p ≤ q := hx.1.trans hx.2
  refine antitoneOn_of_deriv_nonpos (convex_Icc p q) hc ?_ ?_ ⟨le_refl p, hpq⟩ hx hx.1
  · rw [interior_Icc]
    exact fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro y hy
    rw [(hd y hy).deriv]
    exact hn y hy

/-! ### Bounds for `g` -/

lemma n69_f_g_le_cos (σ : ℝ) {t : ℝ} (hc : Real.cos t ≠ 0) :
    n69_f_g σ t ≤ -Real.log (2 * |Real.cos t|) / 2 := by
  have h1 : 0 < 4 * Real.cos t ^ 2 := by positivity
  have h2 : Real.log (4 * Real.cos t ^ 2) ≤
      Real.log (4 * Real.sinh (t / |σ|) ^ 2 + 4 * Real.cos t ^ 2) :=
    Real.log_le_log h1 (by nlinarith [sq_nonneg (Real.sinh (t / |σ|))])
  have h3 : Real.log (4 * Real.cos t ^ 2) = 2 * Real.log (2 * |Real.cos t|) := by
    rw [show 4 * Real.cos t ^ 2 = (2 * |Real.cos t|) ^ 2 by rw [mul_pow, sq_abs]; ring,
      Real.log_pow]
    push_cast; ring
  rw [n69_f_g]
  linarith

lemma n69_f_g_le_sinh (σ : ℝ) {t b : ℝ} (hb : 0 < b) (hbt : b ≤ Real.sinh (t / |σ|)) :
    n69_f_g σ t ≤ -Real.log (2 * b) / 2 := by
  have h1 : 0 < 4 * b ^ 2 := by positivity
  have h2 : Real.log (4 * b ^ 2) ≤
      Real.log (4 * Real.sinh (t / |σ|) ^ 2 + 4 * Real.cos t ^ 2) :=
    Real.log_le_log h1 (by nlinarith [sq_nonneg (Real.cos t)])
  have h3 : Real.log (4 * b ^ 2) = 2 * Real.log (2 * b) := by
    rw [show 4 * b ^ 2 = (2 * b) ^ 2 by ring, Real.log_pow]
    push_cast; ring
  rw [n69_f_g]
  linarith

lemma n69_f_abs_cos_add (s : ℝ) (k : ℕ) : |Real.cos (s + k * π)| = |Real.cos s| := by
  rw [Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-! ### Facts on `Cl₂` -/

lemma n69_f_Cl2_nonpos {x : ℝ} (h1 : π ≤ x) (h2 : x ≤ 2 * π) : Cl2 x ≤ 0 := by
  have e : Cl2 x = -Cl2 (2 * π - x) := by
    rw [← Cl2_neg, show -(2 * π - x) = x - 2 * π by ring, Cl2_periodic.sub_eq]
  rw [e]
  have := (Cl2_Icc (x := 2 * π - x) (by linarith) (by linarith)).1
  linarith

lemma n69_f_Cl2_refl (x : ℝ) : Cl2 (2 * π - x) = -Cl2 x := by
  rw [show 2 * π - x = -x + 2 * π by ring, Cl2_periodic, Cl2_neg]

lemma n69_f_Cl2_le (x : ℝ) : Cl2 x ≤ Cl2 (π / 3) := (le_abs_self _).trans (abs_Cl2_le x)

lemma n69_f_hasDerivAt_q {y : ℝ} (hy : y ∈ Ioo 0 π) :
    HasDerivAt (fun x ↦ Cl2 x - x + x * Real.log x)
      (-Real.log (2 * Real.sin (y / 2)) - 1 + (Real.log y + 1)) y :=
  ((hasDerivAt_Cl2 hy.1 (by linarith [hy.2, Real.pi_pos])).sub (hasDerivAt_id y)).add
    (Real.hasDerivAt_mul_log hy.1.ne')

/-- `Cl₂(x) ≥ x − x log x` on `[0, π]`. -/
lemma n69_f_Cl2_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π) : x - x * Real.log x ≤ Cl2 x := by
  set q : ℝ → ℝ := fun x ↦ Cl2 x - x + x * Real.log x
  have hq : MonotoneOn q (Icc 0 π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 π) ?_ ?_ ?_
    · exact ((continuous_Cl2.sub continuous_id).add Real.continuous_mul_log).continuousOn
    · rw [interior_Icc]
      intro y hy
      exact (n69_f_hasDerivAt_q hy).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [(n69_f_hasDerivAt_q hy).deriv]
      have hs : 0 < Real.sin (y / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2, Real.pi_pos])
      have hle : 2 * Real.sin (y / 2) ≤ y := by
        have := Real.sin_le (by linarith [hy.1] : 0 ≤ y / 2); linarith
      have := Real.log_le_log (by positivity) hle
      linarith
  have h := hq ⟨le_refl 0, Real.pi_pos.le⟩ ⟨h0, h1⟩ h0
  simp only [q, Cl2_zero, zero_mul, sub_zero, add_zero] at h
  linarith

/-! ### One period -/

/-- The half width `δ = π/(2(|σ| + 1))` of the window. -/
def n69_f_del (σ : ℝ) : ℝ := π / (2 * (|σ| + 1))

lemma n69_f_del_pos (σ : ℝ) : 0 < n69_f_del σ := by
  unfold n69_f_del; have := Real.pi_pos; positivity

lemma n69_f_del_lt {σ : ℝ} (hσ : σ ≠ 0) : n69_f_del σ < π / 2 := by
  have ha : 0 < |σ| := abs_pos.2 hσ
  unfold n69_f_del
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Real.pi_pos]

lemma n69_f_del_eq {σ : ℝ} (hσ : σ ≠ 0) : (π / 2 - n69_f_del σ) / |σ| = n69_f_del σ := by
  have ha : 0 < |σ| := abs_pos.2 hσ
  unfold n69_f_del
  field_simp
  ring

/-- The slope `−½log(2 sinh δ)` in the window. -/
def n69_f_Lw (σ : ℝ) : ℝ := -Real.log (2 * Real.sinh (n69_f_del σ)) / 2

/-- First part of a period: `Φ(s + kπ) − ¼Cl₂(2s + π)` decreases on `[0, π/2 − δ]`. -/
lemma n69_f_piece1 {σ : ℝ} (hσ : σ ≠ 0) (k : ℕ) :
    ∀ s ∈ Icc 0 (π / 2 - n69_f_del σ),
      n69_f_Phi σ (s + k * π) - Cl2 (2 * s + π) / 4 ≤
        n69_f_Phi σ (0 + k * π) - Cl2 (2 * 0 + π) / 4 := by
  have hk : (0 : ℝ) ≤ k * π := by positivity
  refine n69_f_anti (f' := fun s ↦ n69_f_g σ (s + k * π) -
    (-Real.log (2 * Real.sin ((2 * s + π) / 2)) * 2) / 4) ?_ ?_ ?_
  · refine ContinuousOn.sub ?_ ((continuous_Cl2.comp (by fun_prop)).continuousOn.div_const _)
    intro x hx
    exact ((n69_f_hasDerivAt_Phi hσ (by linarith [hx.1])).comp x
      ((hasDerivAt_id' x).add_const _)).continuousAt.continuousWithinAt
  · intro x hx
    have h1 : 0 < 2 * x + π := by linarith [hx.1, Real.pi_pos]
    have h2 : 2 * x + π < 2 * π := by linarith [hx.2, n69_f_del_pos σ]
    have hP := (n69_f_hasDerivAt_Phi hσ (by linarith [hx.1])).comp x
      ((hasDerivAt_id' x).add_const (k * π))
    have hC := (hasDerivAt_Cl2 h1 h2).comp x (((hasDerivAt_id' x).const_mul 2).add_const π)
    exact (hP.sub (hC.div_const 4)).congr_deriv (by ring)
  · intro x hx
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, n69_f_del_pos σ]⟩
    have hcs : Real.sin ((2 * x + π) / 2) = Real.cos x := by
      rw [show (2 * x + π) / 2 = x + π / 2 by ring, Real.sin_add_pi_div_two]
    have hg := n69_f_g_le_cos σ (t := x + k * π)
      (by rw [← abs_ne_zero, n69_f_abs_cos_add, abs_of_pos hc]; exact hc.ne')
    rw [n69_f_abs_cos_add, abs_of_pos hc] at hg
    rw [hcs]
    linarith

/-- The window: `Φ(s + kπ) − L·s` decreases on `[π/2 − δ, π/2 + δ]`. -/
lemma n69_f_piece2 {σ : ℝ} (hσ : σ ≠ 0) (k : ℕ) :
    ∀ s ∈ Icc (π / 2 - n69_f_del σ) (π / 2 + n69_f_del σ),
      n69_f_Phi σ (s + k * π) - n69_f_Lw σ * s ≤
        n69_f_Phi σ ((π / 2 - n69_f_del σ) + k * π) - n69_f_Lw σ * (π / 2 - n69_f_del σ) := by
  have hk : (0 : ℝ) ≤ k * π := by positivity
  have hd := n69_f_del_pos σ
  have hdl := n69_f_del_lt hσ
  have ha : 0 < |σ| := abs_pos.2 hσ
  refine n69_f_anti (f' := fun s ↦ n69_f_g σ (s + k * π) - n69_f_Lw σ) ?_ ?_ ?_
  · refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
    intro x hx
    exact ((n69_f_hasDerivAt_Phi hσ (by linarith [hx.1])).comp x
      ((hasDerivAt_id' x).add_const _)).continuousAt.continuousWithinAt
  · intro x hx
    have hP := (n69_f_hasDerivAt_Phi hσ (by linarith [hx.1])).comp x
      ((hasDerivAt_id' x).add_const (k * π))
    exact (hP.sub ((hasDerivAt_id' x).const_mul (n69_f_Lw σ))).congr_deriv (by ring)
  · intro x hx
    have hsd : 0 < Real.sinh (n69_f_del σ) := Real.sinh_pos_iff.2 hd
    have hle : Real.sinh (n69_f_del σ) ≤ Real.sinh ((x + k * π) / |σ|) := by
      rw [Real.sinh_le_sinh, ← n69_f_del_eq hσ]
      exact div_le_div_of_nonneg_right (by linarith [hx.1]) ha.le
    have := n69_f_g_le_sinh σ hsd hle
    simp only [n69_f_Lw]
    linarith

/-- Last part of a period: `Φ(s + kπ) − ¼Cl₂(2s − π)` decreases on `[π/2 + δ, π]`. -/
lemma n69_f_piece3 {σ : ℝ} (hσ : σ ≠ 0) (k : ℕ) :
    ∀ s ∈ Icc (π / 2 + n69_f_del σ) π,
      n69_f_Phi σ (s + k * π) - Cl2 (2 * s - π) / 4 ≤
        n69_f_Phi σ ((π / 2 + n69_f_del σ) + k * π) -
          Cl2 (2 * (π / 2 + n69_f_del σ) - π) / 4 := by
  have hk : (0 : ℝ) ≤ k * π := by positivity
  have hd := n69_f_del_pos σ
  refine n69_f_anti (f' := fun s ↦ n69_f_g σ (s + k * π) -
    (-Real.log (2 * Real.sin ((2 * s - π) / 2)) * 2) / 4) ?_ ?_ ?_
  · refine ContinuousOn.sub ?_ ((continuous_Cl2.comp (by fun_prop)).continuousOn.div_const _)
    intro x hx
    exact ((n69_f_hasDerivAt_Phi hσ (by linarith [hx.1, Real.pi_pos])).comp x
      ((hasDerivAt_id' x).add_const _)).continuousAt.continuousWithinAt
  · intro x hx
    have h1 : 0 < 2 * x - π := by linarith [hx.1]
    have h2 : 2 * x - π < 2 * π := by linarith [hx.2, Real.pi_pos]
    have hP := (n69_f_hasDerivAt_Phi hσ (by linarith [hx.1, Real.pi_pos])).comp x
      ((hasDerivAt_id' x).add_const (k * π))
    have hC := (hasDerivAt_Cl2 h1 h2).comp x (((hasDerivAt_id' x).const_mul 2).sub_const π)
    exact (hP.sub (hC.div_const 4)).congr_deriv (by ring)
  · intro x hx
    have hc : Real.cos x < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
      (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
    have hcs : Real.sin ((2 * x - π) / 2) = |Real.cos x| := by
      rw [show (2 * x - π) / 2 = x - π / 2 by ring, Real.sin_sub_pi_div_two, abs_of_neg hc]
    have hg := n69_f_g_le_cos σ (t := x + k * π)
      (by rw [← abs_ne_zero, n69_f_abs_cos_add, abs_of_neg hc]; linarith)
    rw [n69_f_abs_cos_add] at hg
    rw [hcs]
    linarith

/-- On one period `Φ` rises by at most `max(0, ¼Cl₂(π/3) − δ)`, and over the whole period it
does not rise. -/
lemma n69_f_period {σ : ℝ} (hσ : σ ≠ 0) (k : ℕ) :
    (∀ s ∈ Icc 0 π, n69_f_Phi σ (s + k * π) - n69_f_Phi σ (k * π) ≤
      max 0 (Cl2 (π / 3) / 4 - n69_f_del σ)) ∧
    n69_f_Phi σ (π + k * π) - n69_f_Phi σ (k * π) ≤ 0 := by
  set d := n69_f_del σ with hd_def
  set L := n69_f_Lw σ with hL_def
  have hd := n69_f_del_pos σ
  have hdl := n69_f_del_lt hσ
  have hp := Real.pi_pos
  have P1 := n69_f_piece1 hσ k
  have P2 := n69_f_piece2 hσ k
  have P3 := n69_f_piece3 hσ k
  have hz : (0 : ℝ) + k * π = k * π := by ring
  have hC0 : Cl2 (2 * 0 + π) = 0 := by simp [Cl2_pi]
  have hA : n69_f_Phi σ ((π / 2 - d) + k * π) - n69_f_Phi σ (k * π) ≤ -Cl2 (2 * d) / 4 := by
    have := P1 (π / 2 - d) ⟨by linarith, le_refl _⟩
    rw [show 2 * (π / 2 - d) + π = 2 * π - 2 * d by ring, n69_f_Cl2_refl, hC0, hz] at this
    linarith
  have hB : n69_f_Phi σ ((π / 2 + d) + k * π) - n69_f_Phi σ (k * π) ≤
      -Cl2 (2 * d) / 4 + 2 * d * L := by
    have := P2 (π / 2 + d) ⟨by linarith, le_refl _⟩
    have e : L * (π / 2 + d) - L * (π / 2 - d) = 2 * d * L := by ring
    linarith
  have h2d : 2 * d - π + π = 2 * d := by ring
  have hCd0 : 0 ≤ Cl2 (2 * d) := (Cl2_Icc (by linarith) (by linarith)).1
  have hCd3 : Cl2 (2 * d) ≤ Cl2 (π / 3) := n69_f_Cl2_le _
  have hCd : 2 * d - 2 * d * Real.log (2 * d) ≤ Cl2 (2 * d) :=
    n69_f_Cl2_ge (by linarith) (by linarith)
  have hL : L ≤ -Real.log (2 * d) / 2 := by
    have h1 : d ≤ Real.sinh d := Real.self_le_sinh_iff.2 hd.le
    have := Real.log_le_log (by linarith) (by linarith : 2 * d ≤ 2 * Real.sinh d)
    rw [hL_def, n69_f_Lw]
    linarith
  have hdL : 2 * d * L ≤ 2 * d * (-Real.log (2 * d) / 2) :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have key : -Cl2 (2 * d) / 2 + 2 * d * L ≤ -d := by nlinarith
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · rcases le_or_gt s (π / 2 - d) with h1 | h1
    · have := P1 s ⟨hs.1, h1⟩
      rw [hC0, hz] at this
      have := n69_f_Cl2_nonpos (x := 2 * s + π) (by linarith [hs.1]) (by linarith)
      exact le_max_of_le_left (by linarith)
    rcases le_or_gt s (π / 2 + d) with h2 | h2
    · have := P2 s ⟨h1.le, h2⟩
      have hm : L * s - L * (π / 2 - d) ≤ max 0 (2 * d * L) := by
        rcases le_total L 0 with hL0 | hL0
        · exact le_max_of_le_left (by nlinarith)
        · exact le_max_of_le_right (by nlinarith)
      rcases le_total (2 * d * L) 0 with h3 | h3
      · rw [max_eq_left h3] at hm
        exact le_max_of_le_left (by linarith)
      · rw [max_eq_right h3] at hm
        exact le_max_of_le_right (by linarith)
    · have := P3 s ⟨h2.le, hs.2⟩
      rw [show 2 * (π / 2 + d) - π = 2 * d by ring] at this
      have := n69_f_Cl2_le (2 * s - π)
      exact le_max_of_le_right (by linarith)
  · have := P3 π ⟨by linarith, le_refl _⟩
    rw [show 2 * (π / 2 + d) - π = 2 * d by ring, show 2 * π - π = π by ring, Cl2_pi] at this
    linarith

lemma n69_f_Phi_zero (σ : ℝ) : n69_f_Phi σ 0 = 0 := by
  simp [n69_f_Phi, n69_f_Epc_zero]

lemma n69_f_Phi_mul_pi {σ : ℝ} (hσ : σ ≠ 0) : ∀ k : ℕ, n69_f_Phi σ (k * π) ≤ 0
  | 0 => by simp [n69_f_Phi_zero]
  | k + 1 => by
    have h := (n69_f_period hσ k).2
    have e : ((k + 1 : ℕ) : ℝ) * π = π + k * π := by push_cast; ring
    rw [e]
    linarith [n69_f_Phi_mul_pi hσ k]

lemma n69_f_Phi_le {σ : ℝ} (hσ : σ ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    n69_f_Phi σ T ≤ max 0 (Cl2 (π / 3) / 4 - n69_f_del σ) := by
  have hp := Real.pi_pos
  set k := ⌊T / π⌋₊
  have h1 : (k : ℝ) * π ≤ T := by
    have := Nat.floor_le (div_nonneg hT hp.le)
    rwa [le_div_iff₀ hp] at this
  have h2 : T < (k + 1) * π := by
    have := Nat.lt_floor_add_one (T / π)
    rwa [div_lt_iff₀ hp] at this
  have hs := (n69_f_period hσ k).1 (T - k * π) ⟨by linarith, by linarith⟩
  rw [sub_add_cancel] at hs
  linarith [n69_f_Phi_mul_pi hσ k]

/-- `E⁺(Y; σ) ≤ 0` for `σ = 0`. -/
lemma n69_f_Ep_zero_le {Y : ℝ} (hY : 0 ≤ Y) : n69_f_Ep Y 0 ≤ 0 := by
  rw [n69_f_Ep_eq hY]
  have h0 := n69_f_Epc_zero 0
  suffices h : n69_f_Epc Y 0 ≤ n69_f_Epc 0 0 by linarith
  refine n69_f_anti (f := fun y ↦ n69_f_Epc y 0) ?_ (fun x hx ↦ n69_f_hasDerivAt_Epc hx.1.le 0)
    ?_ Y ⟨hY, le_refl Y⟩
  · exact fun x hx ↦ (n69_f_hasDerivAt_Epc hx.1 0).continuousAt.continuousWithinAt
  · intro x _
    have : 0 ≤ Real.log (4 * Real.sinh (x / 2) ^ 2 + 4 * Real.cos (x * 0 / 2) ^ 2) := by
      apply Real.log_nonneg
      simp only [mul_zero, zero_div, Real.cos_zero]
      nlinarith [sq_nonneg (Real.sinh (x / 2))]
    linarith

/-- **Lemma P275 (a)** of v220: `E⁺(Y; σ) ≤ 0.03` for `Y ≥ 0` (here for every real `σ`). -/
theorem n69_f_Ep_le {Y : ℝ} (hY : 0 ≤ Y) (σ : ℝ) : n69_f_Ep Y σ ≤ 0.03 := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · linarith [n69_f_Ep_zero_le hY]
  have ha : 0 < |σ| := abs_pos.2 hσ
  have hP := n69_f_Phi_le hσ (T := Y * |σ| / 2) (by positivity)
  have e : n69_f_Phi σ (Y * |σ| / 2) = |σ| / 2 * n69_f_Ep Y σ := by
    rw [n69_f_Phi, n69_f_Ep_eq hY, show 2 * (Y * |σ| / 2) / |σ| = Y by field_simp]
  rw [e] at hP
  have hC : Cl2 (π / 3) ≤ 1.01496 := V210.Vcl_eq ▸ V210.Vcl_le'
  have hp := Real.pi_gt_d2
  have hM : max 0 (Cl2 (π / 3) / 4 - n69_f_del σ) ≤ 0.015 * |σ| := by
    refine max_le (by positivity) ?_
    rw [n69_f_del, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hC (by positivity : (0 : ℝ) ≤ |σ| + 1)
    nlinarith [sq_nonneg (|σ| - 8)]
  have : |σ| / 2 * n69_f_Ep Y σ ≤ |σ| / 2 * 0.03 := by linarith
  exact le_of_mul_le_mul_left this (by positivity)

end MockTheta.N69
