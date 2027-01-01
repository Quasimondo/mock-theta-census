module

public import MockTheta.N69FP275A
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# v220 Lemma P275 (b): `E⁻(Y; σ) ≤ 0.058` for `|σ| ≥ 10`

`E⁻(Y; σ) = −Y²/8 + ½·Re[(π²/6 − Li₂(e^{−Yτ₁}))/τ₁]` (`N52.n52_ca_Em`). With
`s = |τ₁| = √(1 + σ²)` and `u = Ys`, instead of the cell certificate of the text:

* for `u ≤ 5/2`: `dE⁻/dY = −¼log(4sinh²(Y/2) + 4sin²(Yσ/2))`, and
  `4sinh²(Y/2) + 4sin²(Yσ/2) ≥ u² − u⁴/12`, so `E⁻ ≤ K(u)/s` with
  `K(u) = ½u(1 − log u) + u³/64 ≤ 0.58` (comparison of derivatives from `Y = 0`);
* for `u ≥ 5/2`: termwise `Re[(1 − e^{−aτ₁})/τ₁] ≤ (1 + s·e^{−a})/s²` gives
  `E⁻ ≤ −Y²/8 + π²/(12s²) + Li₂(e^{−Y})/(2s)`, and `Li₂(e^{−Y}) ≤ π²/6 − Y(1 − log Y)`;
  the result decreases in `Y` and is `≤ 0.058` at `Y = 5/(2s)` for `s ≥ 10`.

Both parts hold for every `|σ| ≥ 10` (the text: `10 ≤ |σ| ≤ 30`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N69

open MockTheta.V189 MockTheta.N52 MockTheta.N49

/-- `|1 − e^{−Yτ₁}|² = e^{−Y}(4sinh²(Y/2) + 4sin²(Yσ/2))`. -/
lemma n69_f_normsq_minus (Y σ : ℝ) :
    ‖1 - cexp (-(Y : ℂ) * (1 + σ * I))‖ ^ 2 = Real.exp (-Y) *
      (4 * Real.sinh (Y / 2) ^ 2 + 4 * Real.sin (Y * σ / 2) ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (cexp (-(Y : ℂ) * (1 + σ * I))).re = Real.exp (-Y) * Real.cos (Y * σ) := by
    rw [Complex.exp_re]; simp
  have him : (cexp (-(Y : ℂ) * (1 + σ * I))).im = -(Real.exp (-Y) * Real.sin (Y * σ)) := by
    rw [Complex.exp_im]; simp
  simp only [sub_re, sub_im, one_re, one_im, hre, him]
  have h1 : Real.sinh (Y / 2) ^ 2 = (Real.exp Y + Real.exp (-Y) - 2) / 4 := by
    rw [Real.sinh_eq]
    have e1 : Real.exp (Y / 2) ^ 2 = Real.exp Y := by rw [← Real.exp_nat_mul]; ring_nf
    have e2 : Real.exp (-(Y / 2)) ^ 2 = Real.exp (-Y) := by rw [← Real.exp_nat_mul]; ring_nf
    have e3 : Real.exp (Y / 2) * Real.exp (-(Y / 2)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [e1, e2, e3]
  have h2 : Real.sin (Y * σ / 2) ^ 2 = 1 / 2 - Real.cos (Y * σ) / 2 := by
    rw [Real.sin_sq, Real.cos_sq]; ring_nf
  have h3 : Real.exp Y * Real.exp (-Y) = 1 := by rw [← Real.exp_add]; simp
  have hs := Real.sin_sq_add_cos_sq (Y * σ)
  rw [h1, h2]
  linear_combination (-1 : ℝ) * h3 + Real.exp (-Y) ^ 2 * hs

lemma n69_f_log_minus {Y σ : ℝ} (h0 : 1 - cexp (-(Y : ℂ) * (1 + σ * I)) ≠ 0) :
    Real.log ‖1 - cexp (-(Y : ℂ) * (1 + σ * I))‖ =
      (Real.log (4 * Real.sinh (Y / 2) ^ 2 + 4 * Real.sin (Y * σ / 2) ^ 2) - Y) / 2 := by
  have hn : 0 < ‖1 - cexp (-(Y : ℂ) * (1 + σ * I))‖ := norm_pos_iff.2 h0
  have hq := n69_f_normsq_minus Y σ
  have hQ : 0 < 4 * Real.sinh (Y / 2) ^ 2 + 4 * Real.sin (Y * σ / 2) ^ 2 := by
    have : 0 < Real.exp (-Y) * (4 * Real.sinh (Y / 2) ^ 2 + 4 * Real.sin (Y * σ / 2) ^ 2) := by
      rw [← hq]; positivity
    exact pos_of_mul_pos_right this (Real.exp_pos _).le
  have := congrArg Real.log hq
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hQ.ne', Real.log_exp] at this
  push_cast at this
  linarith

/-- `E⁻` with the principal `Li2c`. -/
def n69_f_Emc (Y σ : ℝ) : ℝ :=
  -Y ^ 2 / 8 + (((π : ℂ) ^ 2 / 6 - Li2c (cexp (-(Y : ℂ) * (1 + σ * I)))) / (1 + σ * I)).re / 2

lemma n69_f_mem_minus {Y : ℝ} (hY : 0 < Y) (σ : ℝ) :
    1 * cexp (-(Y : ℂ) * (1 + σ * I)) ∈ Uslit :=
  ball_subset_Ud (by
    rw [Metric.mem_ball, dist_zero_right, one_mul, n69_f_norm_w]
    exact Real.exp_lt_one_iff.2 (by linarith))

lemma n69_f_Em_eq {Y : ℝ} (hY : 0 < Y) (σ : ℝ) : n52_ca_Em Y σ = n69_f_Emc Y σ := by
  have hm := n69_f_mem_minus hY σ
  rw [one_mul] at hm
  rw [n52_ca_Em, n69_f_Emc, Li2c_eq_Li2 _ (n69_f_uslit_ne_one hm)]
  rw [n69_f_norm_w]; exact Real.exp_le_one_iff.2 (by linarith)

/-- `d/dY E⁻(Y; σ) = −¼log(4sinh²(Y/2) + 4sin²(Yσ/2))` for `Y > 0`. -/
lemma n69_f_hasDerivAt_Emc {Y : ℝ} (hY : 0 < Y) (σ : ℝ) :
    HasDerivAt (fun y ↦ n69_f_Emc y σ)
      (-(Real.log (4 * Real.sinh (Y / 2) ^ 2 + 4 * Real.sin (Y * σ / 2) ^ 2)) / 4) Y := by
  have hm := n69_f_mem_minus hY σ
  have hL := n69_f_hasDerivAt_Li2w one_ne_zero hm
  have hR := n69_f_hasDerivAt_reA ((hL.const_sub ((π : ℂ) ^ 2 / 6)).div_const (1 + σ * I))
  have hP := ((hasDerivAt_pow 2 Y).neg.div_const 8).add (hR.div_const 2)
  have h0 : 1 - cexp (-(Y : ℂ) * (1 + σ * I)) ≠ 0 := by
    have := slitPlane_ne_zero hm
    simpa using this
  have e : (-((1 + σ * I) * Complex.log (1 - 1 * cexp (-(Y : ℂ) * (1 + σ * I)))) /
      (1 + σ * I)).re = -Real.log ‖1 - cexp (-(Y : ℂ) * (1 + σ * I))‖ := by
    rw [neg_div, mul_div_cancel_left₀ _ (n69_f_tau_ne σ), neg_re, Complex.log_re, one_mul]
  convert hP using 1
  · funext y; simp only [n69_f_Emc, one_mul, Pi.add_apply, Pi.neg_apply]
  · rw [e, n69_f_log_minus h0]; push_cast; ring

lemma n69_f_Li2_one : V210.Li2 1 = (π : ℂ) ^ 2 / 6 := by
  have h := (Complex.hasSum_ofReal).2 hasSum_Li2R_one
  have e : (fun m : ℕ ↦ (((1 : ℝ) ^ (m + 1) / ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) =
      fun m : ℕ ↦ (1 : ℂ) ^ (m + 1) / ((m : ℂ) + 1) ^ 2 := by
    funext m; push_cast; ring
  rw [e] at h
  rw [V210.Li2, h.tsum_eq]; push_cast; ring

lemma n69_f_Em_zero (σ : ℝ) : n52_ca_Em 0 σ = 0 := by
  simp [n52_ca_Em, n69_f_Li2_one]

lemma n69_f_contOn_Em (σ : ℝ) : ContinuousOn (fun Y ↦ n52_ca_Em Y σ) (Ici 0) := by
  have hw : ContinuousOn (fun Y : ℝ ↦ V210.Li2 (cexp (-(Y : ℂ) * (1 + σ * I)))) (Ici 0) := by
    refine continuousOn_Li2.comp (by fun_prop) fun Y hY ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, n69_f_norm_w]
    exact Real.exp_le_one_iff.2 (by simpa using hY)
  unfold n52_ca_Em
  refine ContinuousOn.add (by fun_prop) (ContinuousOn.div_const ?_ _)
  exact Complex.continuous_re.comp_continuousOn ((continuousOn_const.sub hw).div_const _)

/-! ### Small `u = Ys` -/

lemma n69_f_sin_sq_ge (q : ℝ) : q ^ 2 - q ^ 4 / 3 ≤ Real.sin q ^ 2 := by
  wlog hq : 0 ≤ q generalizing q
  · have := this (-q) (by linarith)
    rw [Real.sin_neg, neg_sq] at this
    have e : (-q) ^ 4 = q ^ 4 := by ring
    rw [e, neg_sq] at this
    exact this
  rcases le_or_gt (q - q ^ 3 / 6) 0 with h | h
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hq h, sq_nonneg (Real.sin q)]
  · have hs := Real.sin_ge_sub_cube hq
    have := pow_le_pow_left₀ h.le hs 2
    nlinarith [sq_nonneg (q ^ 3)]

/-- `4sinh²(Y/2) + 4sin²(Yσ/2) ≥ u² − u⁴/12`, `u² = Y²(1 + σ²)`. -/
lemma n69_f_Qm_ge {Y : ℝ} (hY : 0 ≤ Y) (σ : ℝ) :
    Y ^ 2 * (1 + σ ^ 2) - (Y ^ 2 * (1 + σ ^ 2)) ^ 2 / 12 ≤
      4 * Real.sinh (Y / 2) ^ 2 + 4 * Real.sin (Y * σ / 2) ^ 2 := by
  have h1 : Y / 2 ≤ Real.sinh (Y / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have h1' : (Y / 2) ^ 2 ≤ Real.sinh (Y / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h2 := n69_f_sin_sq_ge (Y * σ / 2)
  have h3 : (Y * σ) ^ 4 ≤ (Y ^ 2 * (1 + σ ^ 2)) ^ 2 := by
    have : (Y * σ) ^ 2 ≤ Y ^ 2 * (1 + σ ^ 2) := by nlinarith [sq_nonneg Y]
    have := pow_le_pow_left₀ (sq_nonneg _) this 2
    calc (Y * σ) ^ 4 = ((Y * σ) ^ 2) ^ 2 := by ring
      _ ≤ _ := this
  nlinarith

/-- `K(u) = ½u(1 − log u) + u³/64`. -/
def n69_f_K (u : ℝ) : ℝ := (u - u * Real.log u) / 2 + u ^ 3 / 64

lemma n69_f_continuous_K : Continuous n69_f_K := by
  unfold n69_f_K
  exact ((continuous_id.sub Real.continuous_mul_log).div_const 2).add
    ((continuous_pow 3).div_const 64)

lemma n69_f_hasDerivAt_K {u : ℝ} (hu : 0 < u) :
    HasDerivAt n69_f_K (-Real.log u / 2 + 3 * u ^ 2 / 64) u := by
  have h := (((hasDerivAt_id' u).sub (Real.hasDerivAt_mul_log hu.ne')).div_const 2).add
    ((hasDerivAt_pow 3 u).div_const 64)
  refine h.congr_deriv ?_
  push_cast; ring

/-- `log u ≥ 2(u − 1)/(u + 1)` for `u ≥ 1`. -/
lemma n69_f_log_ge {u : ℝ} (hu : 1 ≤ u) : 2 * (u - 1) / (u + 1) ≤ Real.log u := by
  have h := n69_f_anti (f := fun x ↦ 2 * (x - 1) / (x + 1) - Real.log x)
    (f' := fun x ↦ 4 / (x + 1) ^ 2 - x⁻¹) (p := 1) (q := u) ?_ ?_ ?_ u ⟨hu, le_refl u⟩
  · simp only [sub_self, mul_zero, zero_div, Real.log_one] at h
    linarith
  · refine ContinuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) ?_
    · intro x hx; linarith [hx.1]
    · exact Real.continuousOn_log.mono fun x hx ↦ by simp; linarith [hx.1]
  · intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hd := (((hasDerivAt_id' x).sub_const 1).const_mul 2).div
      ((hasDerivAt_id' x).add_const 1) (by linarith)
    refine (hd.sub (Real.hasDerivAt_log hx0.ne')).congr_deriv ?_
    field_simp
    ring
  · intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [sub_nonpos, div_le_iff₀ (by positivity)]
    rw [inv_mul_eq_div, le_div_iff₀ hx0]
    nlinarith [sq_nonneg (x - 1)]

lemma n69_f_K_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 5 / 2) : n69_f_K u ≤ 0.58 := by
  rcases h0.lt_or_eq with hu | rfl
  · rcases le_or_gt u 1 with h2 | h2
    · have := Real.one_sub_inv_le_log_of_pos hu
      have e : u * (1 - u⁻¹) = u - 1 := by field_simp
      have h3 : u - 1 ≤ u * Real.log u := by
        rw [← e]; exact mul_le_mul_of_nonneg_left this hu.le
      have h4 : u ^ 3 ≤ 1 := pow_le_one₀ hu.le h2
      unfold n69_f_K
      linarith
    · have hl := n69_f_log_ge h2.le
      have h3 : u * (2 * (u - 1) / (u + 1)) ≤ u * Real.log u :=
        mul_le_mul_of_nonneg_left hl hu.le
      have e : u * (2 * (u - 1) / (u + 1)) = 2 * u * (u - 1) / (u + 1) := by ring
      rw [e, div_le_iff₀ (by linarith)] at h3
      unfold n69_f_K
      nlinarith [mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 h1),
        mul_nonneg (mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 h1)) hu.le,
        mul_nonneg (mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 h1)) (mul_nonneg hu.le hu.le)]
  · norm_num [n69_f_K]

/-- `s = |τ₁| = √(1 + σ²)`. -/
def n69_f_s (σ : ℝ) : ℝ := Real.sqrt (1 + σ ^ 2)

lemma n69_f_s_pos (σ : ℝ) : 0 < n69_f_s σ := Real.sqrt_pos.2 (by positivity)

lemma n69_f_s_sq (σ : ℝ) : n69_f_s σ ^ 2 = 1 + σ ^ 2 := Real.sq_sqrt (by positivity)

/-- For `u = Ys ≤ 5/2`: `E⁻(Y; σ) ≤ K(Ys)/s`. -/
lemma n69_f_Em_small {Y σ : ℝ} (hY : 0 ≤ Y) (hu : Y * n69_f_s σ ≤ 5 / 2) :
    n52_ca_Em Y σ ≤ n69_f_K (Y * n69_f_s σ) / n69_f_s σ := by
  set s := n69_f_s σ with hs_def
  have hs : 0 < s := n69_f_s_pos σ
  have hs2 : s ^ 2 = 1 + σ ^ 2 := n69_f_s_sq σ
  have h := n69_f_anti (f := fun y ↦ n52_ca_Em y σ - n69_f_K (y * s) / s)
    (f' := fun y ↦ -(Real.log (4 * Real.sinh (y / 2) ^ 2 + 4 * Real.sin (y * σ / 2) ^ 2)) / 4 -
      (-Real.log (y * s) / 2 + 3 * (y * s) ^ 2 / 64)) (p := 0) (q := Y) ?_ ?_ ?_ Y
    ⟨hY, le_refl Y⟩
  · simp only [zero_mul, n69_f_Em_zero] at h
    have hK0 : n69_f_K 0 = 0 := by norm_num [n69_f_K]
    rw [hK0, zero_div, sub_zero] at h
    linarith
  · refine ((n69_f_contOn_Em σ).mono Icc_subset_Ici_self).sub ?_
    exact ((n69_f_continuous_K.comp (continuous_id.mul continuous_const)).div_const _).continuousOn
  · intro x hx
    have hx0 : 0 < x := hx.1
    have hE : HasDerivAt (fun y ↦ n52_ca_Em y σ)
        (-(Real.log (4 * Real.sinh (x / 2) ^ 2 + 4 * Real.sin (x * σ / 2) ^ 2)) / 4) x := by
      refine (n69_f_hasDerivAt_Emc hx0 σ).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx0] with y hy
      exact n69_f_Em_eq hy σ
    have hK := ((n69_f_hasDerivAt_K (mul_pos hx0 hs)).comp x
      ((hasDerivAt_id' x).mul_const s)).div_const s
    refine (hE.sub hK).congr_deriv ?_
    field_simp
  · intro x hx
    have hx0 : 0 < x := hx.1
    have hu0 : 0 < x * s := mul_pos hx0 hs
    have hxu : x * s ≤ 5 / 2 := le_trans (mul_le_mul_of_nonneg_right hx.2.le hs.le) hu
    have hu2 : (x * s) ^ 2 = x ^ 2 * (1 + σ ^ 2) := by rw [mul_pow, hs2]
    have hQ := n69_f_Qm_ge hx0.le σ
    rw [← hu2] at hQ
    set u := x * s
    have hu2' : u ^ 2 ≤ 25 / 4 := by nlinarith
    have hpos : 0 < 1 - u ^ 2 / 12 := by nlinarith
    have hprod : u ^ 2 * (1 - u ^ 2 / 12) ≤
        4 * Real.sinh (x / 2) ^ 2 + 4 * Real.sin (x * σ / 2) ^ 2 := by nlinarith
    have hlog := Real.log_le_log (by positivity) hprod
    rw [Real.log_mul (by positivity) hpos.ne', Real.log_pow] at hlog
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : (1 - u ^ 2 / 12)⁻¹ ≤ 1 + 4 * u ^ 2 / 23 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith
    push_cast at hlog
    linarith [sq_nonneg u]

/-! ### Large `u = Ys` -/

/-- `Re[(1 − e^{−aτ₁})/τ₁] ≤ (1 + s·e^{−a})/s²`. -/
lemma n69_f_re_le {a : ℝ} (σ : ℝ) :
    ((1 - cexp (-(a : ℂ) * (1 + σ * I))) / (1 + σ * I)).re ≤
      (1 + n69_f_s σ * Real.exp (-a)) / (1 + σ ^ 2) := by
  rw [n52_ca_re_eq]
  have hc : |Real.cos (a * σ) - σ * Real.sin (a * σ)| ≤ n69_f_s σ := by
    refine Real.abs_le_sqrt ?_
    nlinarith [Real.sin_sq_add_cos_sq (a * σ), sq_nonneg (σ * Real.cos (a * σ) +
      Real.sin (a * σ))]
  have := neg_abs_le (Real.cos (a * σ) - σ * Real.sin (a * σ))
  have he := Real.exp_pos (-a)
  gcongr
  nlinarith

/-- `E⁻(Y; σ) ≤ −Y²/8 + (π²/6 + s·Li₂(e^{−Y}))/(2(1 + σ²))`. -/
lemma n69_f_Em_crude {Y : ℝ} (hY : 0 ≤ Y) (σ : ℝ) :
    n52_ca_Em Y σ ≤ -Y ^ 2 / 8 + (π ^ 2 / 6 + n69_f_s σ * Li2R (Real.exp (-Y))) /
      (1 + σ ^ 2) / 2 := by
  set τ : ℂ := 1 + σ * I
  set w : ℂ := cexp (-(Y : ℂ) * τ)
  have hw : ‖w‖ ≤ 1 := by
    simp only [w, τ]; rw [n69_f_norm_w]; exact Real.exp_le_one_iff.2 (by linarith)
  have hsw : Summable fun m : ℕ ↦ w ^ (m + 1) / ((m : ℂ) + 1) ^ 2 := by
    refine Summable.of_norm_bounded summable_inv_sq' fun m ↦ ?_
    rw [norm_div, norm_pow, norm_pow]
    have h1 : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
      rw [show (m : ℂ) + 1 = ((m + 1 : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [h1]
    gcongr
    exact pow_le_one₀ (norm_nonneg _) hw
  have h1c : HasSum (fun m : ℕ ↦ (((1 : ℝ) / ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ((π ^ 2 / 6 : ℝ) : ℂ) :=
    (Complex.hasSum_ofReal).2 n52_ca_hasSum_one
  have hC := ((h1c.sub hsw.hasSum).div_const τ)
  have hR := Complex.reCLM.hasSum hC
  have hx : Real.exp (-Y) ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [Real.exp_pos (-Y)], Real.exp_le_one_iff.2 (by linarith)⟩
  have hsr : Summable fun m : ℕ ↦ Real.exp (-Y) ^ (m + 1) / ((m : ℝ) + 1) ^ 2 := by
    refine Summable.of_norm_bounded summable_inv_sq' fun m ↦ ?_
    have hk : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hk]
    gcongr
    exact pow_le_one₀ (abs_nonneg _) (abs_le.2 hx)
  have hRr := (n52_ca_hasSum_one.add (hsr.hasSum.mul_left (n69_f_s σ))).div_const (1 + σ ^ 2)
  have hle := hasSum_le (fun m ↦ ?_) hR hRr
  · unfold n52_ca_Em
    simp only [reCLM_apply] at hle
    have e1 : (((π ^ 2 / 6 : ℝ) : ℂ) - ∑' m : ℕ, w ^ (m + 1) / ((m : ℂ) + 1) ^ 2) / τ =
        ((π : ℂ) ^ 2 / 6 - V210.Li2 w) / τ := by
      rw [V210.Li2]; push_cast; ring
    rw [e1] at hle
    have e2 : ∑' m : ℕ, Real.exp (-Y) ^ (m + 1) / ((m : ℝ) + 1) ^ 2 = Li2R (Real.exp (-Y)) := rfl
    rw [e2] at hle
    linarith
  · simp only [reCLM_apply]
    have hk : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
    have e3 : ((((1 : ℝ) / ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ) - w ^ (m + 1) / ((m : ℂ) + 1) ^ 2) / τ =
        ((1 - cexp (-(((m + 1 : ℕ) : ℝ) * Y : ℝ) * (1 + σ * I))) / (1 + σ * I)) /
          ((((m : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
      have hw' : w ^ (m + 1) = cexp (-(((m + 1 : ℕ) : ℝ) * Y : ℝ) * (1 + σ * I)) := by
        simp only [w, τ]
        rw [← Complex.exp_nat_mul]; push_cast; ring_nf
      rw [hw']
      have : ((m : ℂ) + 1) ^ 2 ≠ 0 := by
        rw [show (m : ℂ) + 1 = ((m + 1 : ℝ) : ℂ) by push_cast; ring]
        exact_mod_cast hk.ne'
      simp only [τ]; push_cast; field_simp
    rw [e3, Complex.div_ofReal_re]
    have hm := n69_f_re_le (a := ((m + 1 : ℕ) : ℝ) * Y) σ
    have e4 : Real.exp (-Y) ^ (m + 1) = Real.exp (-(((m + 1 : ℕ) : ℝ) * Y)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [show ((1 : ℝ) / ((m : ℝ) + 1) ^ 2 + n69_f_s σ * (Real.exp (-Y) ^ (m + 1) /
      ((m : ℝ) + 1) ^ 2)) / (1 + σ ^ 2) = (1 + n69_f_s σ * Real.exp (-Y) ^ (m + 1)) /
        (1 + σ ^ 2) / ((m : ℝ) + 1) ^ 2 by field_simp, e4]
    exact div_le_div_of_nonneg_right hm hk.le

/-- `Li₂(e^{−Y}) ≤ π²/6 − Y + Y log Y` for `Y ≥ 0`. -/
lemma n69_f_Li2R_le {Y : ℝ} (hY : 0 ≤ Y) :
    Li2R (Real.exp (-Y)) ≤ π ^ 2 / 6 - Y + Y * Real.log Y := by
  have h := n69_f_anti (f := fun y ↦ Li2R (Real.exp (-y)) - π ^ 2 / 6 + y - y * Real.log y)
    (f' := fun y ↦ Real.log (1 - Real.exp (-y)) - Real.log y) (p := 0) (q := Y) ?_ ?_ ?_ Y
    ⟨hY, le_refl Y⟩
  · simp only [neg_zero, Real.exp_zero, Li2R_one, sub_self, zero_mul, add_zero] at h
    linarith
  · refine ContinuousOn.sub (ContinuousOn.add (ContinuousOn.sub ?_ continuousOn_const)
      continuousOn_id) Real.continuous_mul_log.continuousOn
    refine continuousOn_Li2R.comp (by fun_prop) fun y hy ↦ ⟨?_, ?_⟩
    · linarith [Real.exp_pos (-y)]
    · exact Real.exp_le_one_iff.2 (by linarith [hy.1])
  · intro x hx
    have hx0 : 0 < x := hx.1
    have hex : |Real.exp (-x)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.2 (by linarith)
    have he : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have hL := (hasDerivAt_Li2R hex).comp x he
    have h2 := (((hL.sub_const (π ^ 2 / 6)).add (hasDerivAt_id' x)).sub
      (Real.hasDerivAt_mul_log hx0.ne'))
    refine h2.congr_deriv ?_
    have := mul_Li2d hex
    linarith
  · intro x hx
    have hx0 : 0 < x := hx.1
    have h1 : 0 < 1 - Real.exp (-x) := by
      have := Real.exp_lt_one_iff.2 (by linarith : -x < 0); linarith
    have h2 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    linarith [Real.log_le_log h1 h2]

/-- `−Y²/8 + (Y log Y − Y)/(2s)` decreases for `Y > 0` (`s ≥ 2`). -/
lemma n69_f_crude_mono {s Y₀ Y : ℝ} (hs : 2 ≤ s) (h0 : 0 < Y₀) (h1 : Y₀ ≤ Y) :
    -Y ^ 2 / 8 + (Y * Real.log Y - Y) / (2 * s) ≤
      -Y₀ ^ 2 / 8 + (Y₀ * Real.log Y₀ - Y₀) / (2 * s) := by
  refine n69_f_anti (f := fun y ↦ -y ^ 2 / 8 + (y * Real.log y - y) / (2 * s))
    (f' := fun y ↦ -y / 4 + Real.log y / (2 * s)) ?_ ?_ ?_ Y ⟨h1, le_refl Y⟩
  · exact ContinuousOn.add (by fun_prop)
      ((Real.continuous_mul_log.continuousOn.sub continuousOn_id).div_const _)
  · intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h := ((hasDerivAt_pow 2 x).neg.div_const 8).add
      (((Real.hasDerivAt_mul_log hx0.ne').sub (hasDerivAt_id' x)).div_const (2 * s))
    refine h.congr_deriv ?_
    push_cast; ring
  · intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hl := Real.log_le_sub_one_of_pos hx0
    rw [div_add_div _ _ (by norm_num) (by linarith), div_nonpos_iff]
    right
    constructor
    · rcases le_total (Real.log x) 0 with h | h
      · nlinarith
      · nlinarith
    · positivity

/-- **Lemma P275 (b)** of v220: `E⁻(Y; σ) ≤ 0.058` for `Y ≥ 0` and `|σ| ≥ 10`. -/
theorem n69_f_Em_le {Y σ : ℝ} (hY : 0 ≤ Y) (hσ : 10 ≤ |σ|) : n52_ca_Em Y σ ≤ 0.058 := by
  set s := n69_f_s σ with hs_def
  have hs0 := n69_f_s_pos σ
  have hs2 := n69_f_s_sq σ
  have hσ2 : 100 ≤ σ ^ 2 := by nlinarith [sq_abs σ, abs_nonneg σ]
  have hs10 : 10 ≤ s := by nlinarith
  rcases le_or_gt (Y * s) (5 / 2) with hu | hu
  · have h1 := n69_f_Em_small hY hu
    have h2 := n69_f_K_le (by positivity) hu
    have : n69_f_K (Y * s) / s ≤ 0.058 := by
      rw [div_le_iff₀ hs0]; nlinarith
    linarith
  · set Y₀ := 5 / (2 * s)
    have hY0 : 0 < Y₀ := by positivity
    have hYY : Y₀ ≤ Y := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hYpos : 0 < Y := by linarith
    have h1 := n69_f_Em_crude hY σ
    have h2 := n69_f_Li2R_le hY
    have h3 := n69_f_crude_mono (s := s) (by linarith) hY0 hYY
    have e1 : (π ^ 2 / 6 + s * Li2R (Real.exp (-Y))) / (1 + σ ^ 2) / 2 =
        π ^ 2 / (12 * s ^ 2) + Li2R (Real.exp (-Y)) / (2 * s) := by
      rw [← hs2]; field_simp; ring
    rw [e1] at h1
    have h4 : Li2R (Real.exp (-Y)) / (2 * s) ≤ (π ^ 2 / 6 - Y + Y * Real.log Y) / (2 * s) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    -- the value at `Y₀`
    have hlog : Real.log Y₀ ≤ 1 - 2 := by
      have hY0e : Y₀ = (5 / 2) / s := by simp only [Y₀]; field_simp
      rw [hY0e, Real.log_div (by norm_num) hs0.ne']
      have hl1 : Real.log (5 / 2) ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
      have hl2 : 2 ≤ Real.log s := by
        rw [Real.le_log_iff_exp_le hs0]
        have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      linarith
    have hpi : π ^ 2 ≤ 9.8697 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
    have hv : -Y₀ ^ 2 / 8 + (Y₀ * Real.log Y₀ - Y₀) / (2 * s) + π ^ 2 / (12 * s ^ 2) +
        π ^ 2 / 6 / (2 * s) ≤ 0.058 := by
      have hYl : Y₀ * Real.log Y₀ ≤ Y₀ * (1 - 2) := mul_le_mul_of_nonneg_left hlog hY0.le
      have e2 : -Y₀ ^ 2 / 8 = -(25 / 32) / s ^ 2 := by simp only [Y₀]; field_simp; ring
      have e3 : (Y₀ * (1 - 2) - Y₀) / (2 * s) = -(5 / 2) / s ^ 2 := by
        simp only [Y₀]; field_simp; ring
      have h5 : (Y₀ * Real.log Y₀ - Y₀) / (2 * s) ≤ (Y₀ * (1 - 2) - Y₀) / (2 * s) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      rw [e2]
      rw [e3] at h5
      have e4 : -(25 / 32) / s ^ 2 + -(5 / 2) / s ^ 2 + π ^ 2 / (12 * s ^ 2) +
          π ^ 2 / 6 / (2 * s) = (-(105 / 32) + π ^ 2 / 12 + π ^ 2 / 12 * s) / s ^ 2 := by
        field_simp; ring
      have h6 : (-(105 / 32) + π ^ 2 / 12 + π ^ 2 / 12 * s) / s ^ 2 ≤ 0.058 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.2 hs10) (sub_nonneg.2 hs10)]
      linarith
    have e5 : (π ^ 2 / 6 - Y + Y * Real.log Y) / (2 * s) =
        π ^ 2 / 6 / (2 * s) + (Y * Real.log Y - Y) / (2 * s) := by ring
    linarith

end MockTheta.N69
