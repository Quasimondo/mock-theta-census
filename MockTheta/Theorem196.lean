module

public import MockTheta.Theorem195
import Mathlib.Tactic

/-!
# v189: Theorem 196, the arc at `q = 1`

`M*(n) = e^{π√(n/5)}/(2√5·n^{3/4})·(1 + O(n^{−1/2}))`.

`M*(n)` is `1/(2π)` times the integral of `f(τ) = g₁(τ)e^{nτ}` along the vertical segment
`Re τ = t_n`, `|Im τ| ≤ λt_n`. With `t₁ = π/(20n)^{1/2}` (`nt₁ = π²/(20t₁)`), Cauchy's theorem on
the rectangle `[t_n, t₁] × [−λt₁, λt₁]` (in place of the two rays of the text) moves it to
`Re τ = t₁`, `|Im τ| ≤ λt₁`, at the cost of the two horizontal sides and the two pieces
`λt_n ≤ |Im τ| ≤ λt₁` of `Re τ = t_n`, all bounded by Lemma P186 (c): there
`n·Re τ + π²/(48 Re τ) ≤ nt₁ + π²/(48t_n) ≤ 1.12√n`. On `Re τ = t₁`, `1 ≤ |σ| ≤ λ`, Lemma P189 (d)
(`nt₁ + 0.483/t₁ ≤ 1.391√n`); on `|σ| ≤ 1`, Lemma P189 (c) and Lemma P188 at the saddle `σ = 0`
(`h₁(σ) = 1 + iσ + 1/(1 + iσ)`, `β = 2`, `κ = 1/2`). Every error is absorbed into
`O(n^{−5/4}e^{π√(n/5)})`, `π/√5 = 1.40496`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.V210

/-! ### The objects -/

/-- `t₁ = π/(20n)^{1/2}`, the saddle of `e^{A₀/τ+nτ}`. -/
def t1 (n : ℝ) : ℝ := π / √(20 * n)

/-- `f(τ) = g₁(τ)e^{nτ}`. -/
def fM (n : ℕ) (τ : ℂ) : ℂ := V189.gc 1 τ * cexp (n * τ)

lemma t1_pos {n : ℝ} (hn : 0 < n) : 0 < t1 n := by
  unfold t1; have : 0 < √(20 * n) := Real.sqrt_pos.2 (by positivity); positivity

lemma t1_sq {n : ℝ} (hn : 0 < n) : n * t1 n ^ 2 = π ^ 2 / 20 := by
  rw [t1, div_pow, Real.sq_sqrt (by positivity)]; field_simp

/-- `1/t₁ = 2√5·√n/π`. -/
lemma inv_t1 (n : ℝ) : 1 / t1 n = 2 * √5 * √n / π := by
  rw [t1, one_div_div, show (20 : ℝ) * n = 2 ^ 2 * 5 * n by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

lemma differentiableAt_fM (n : ℕ) {τ : ℂ} (hτ : 0 < τ.re) : DifferentiableAt ℂ (fM n) τ :=
  (V189.differentiableAt_gc (by simp) hτ).mul (by fun_prop)

lemma continuousOn_fM (n : ℕ) : ContinuousOn (fM n) {τ : ℂ | 0 < τ.re} :=
  fun _ hτ ↦ (differentiableAt_fM n hτ).continuousAt.continuousWithinAt

lemma continuous_fM_vert (n : ℕ) {x : ℝ} (hx : 0 < x) : Continuous fun y : ℝ ↦ fM n (x + y * I) :=
  (continuousOn_fM n).comp_continuous (by fun_prop) fun y ↦ by
    change 0 < ((x : ℂ) + y * I).re; simpa using hx

lemma continuousOn_fM_horiz (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    ContinuousOn (fun x : ℝ ↦ fM n (x + c * I)) (uIcc a b) :=
  (continuousOn_fM n).comp (by fun_prop) fun x hx ↦ by
    change 0 < ((x : ℂ) + c * I).re
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hx; linarith [hx.1]
    · rw [uIcc_of_ge h] at hx; linarith [hx.1]

/-- `M*(n) = (1/2π)∫_{−λt}^{λt} f(t + iy)dy`. -/
lemma Mstar_eq_vert {n : ℕ} (hn : 0 < n) :
    Mstar Vcl n = (2 * π : ℂ)⁻¹ *
      ∫ y in (-(lamB * tn Vcl n))..(lamB * tn Vcl n), fM n (tn Vcl n + y * I) := by
  have hV : (0 : ℝ) < Vcl := by linarith [Vcl_ge]
  rw [Mstar]
  set t := tn Vcl n
  have ht : 0 < t := tn_pos hV (by exact_mod_cast hn)
  have h := intervalIntegral.integral_comp_mul_left (a := -lamB) (b := lamB)
    (fun y : ℝ ↦ fM n (t + y * I)) (c := t) ht.ne'
  rw [show t * -lamB = -(lamB * t) by ring, show t * lamB = lamB * t by ring] at h
  have e : ∀ σ : ℝ, fM n (t + (t * σ : ℝ) * I) = V189.gc 1 ((t : ℂ) * (1 + σ * I)) *
      cexp (n * ((t : ℂ) * (1 + σ * I))) := fun σ ↦ by
    simp only [fM]; push_cast; ring_nf
  simp only [e] at h
  have h' : ∫ y in (-(lamB * t))..(lamB * t), fM n (t + y * I) = (t : ℂ) *
      ∫ σ in (-lamB)..lamB, V189.gc 1 ((t : ℂ) * (1 + σ * I)) *
        cexp (n * ((t : ℂ) * (1 + σ * I))) := by
    rw [h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne',
      Complex.ofReal_one, one_mul]
  rw [h', intervalIntegral.integral_mul_const]
  simp only [Complex.ofReal_natCast]
  generalize (∫ σ in (-lamB)..lamB, V189.gc 1 ((t : ℂ) * (1 + σ * I)) *
    cexp (n * ((t : ℂ) * (1 + σ * I)))) = X
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp

/-! ### The rectangle -/

/-- Cauchy's theorem on `[t, t₁] × [−H, H]`. -/
lemma rect_eq (n : ℕ) {t t₁ H : ℝ} (ht : 0 < t) (htt : t ≤ t₁) :
    ∫ y in (-H)..H, fM n (t + y * I) = (∫ y in (-H)..H, fM n (t₁ + y * I)) -
      I * ((∫ x in t..t₁, fM n (x + (-H) * I)) - ∫ x in t..t₁, fM n (x + H * I)) := by
  have hd : DifferentiableOn ℂ (fM n) ([[((t : ℂ) - H * I).re, ((t₁ : ℂ) + H * I).re]] ×ℂ
      [[((t : ℂ) - H * I).im, ((t₁ : ℂ) + H * I).im]]) := by
    intro z hz
    refine (differentiableAt_fM n ?_).differentiableWithinAt
    have := hz.1
    simp only [mem_preimage, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, Complex.add_re, add_zero,
      uIcc_of_le htt] at this
    linarith [this.1]
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fM n) _ _ hd
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, Complex.add_re, add_zero, Complex.sub_im,
    Complex.mul_im, mul_one, zero_add, Complex.add_im, zero_sub, smul_eq_mul] at h
  push_cast at h
  generalize (∫ x in t..t₁, fM n (x + -(H : ℂ) * I)) = B at h ⊢
  generalize (∫ x in t..t₁, fM n (x + (H : ℂ) * I)) = T at h ⊢
  generalize (∫ y in (-H)..H, fM n (t₁ + y * I)) = R at h ⊢
  generalize (∫ y in (-H)..H, fM n (t + y * I)) = L at h ⊢
  linear_combination I * h + (L - R) * I_sq

/-- `∫_{ax}^{bx} f(x + iy)dy = x∫_a^b f(x(1 + iσ))dσ`. -/
lemma vert_scale (n : ℕ) {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    ∫ y in (a * x)..(b * x), fM n (x + y * I) =
      (x : ℂ) * ∫ σ in a..b, fM n ((x : ℂ) * (1 + σ * I)) := by
  have h := intervalIntegral.integral_comp_mul_left (a := a) (b := b)
    (fun y : ℝ ↦ fM n (x + y * I)) (c := x) hx.ne'
  rw [show x * a = a * x by ring, show x * b = b * x by ring] at h
  have e : ∀ σ : ℝ, fM n (x + (x * σ : ℝ) * I) = fM n ((x : ℂ) * (1 + σ * I)) := fun σ ↦ by
    congr 1; push_cast; ring
  simp only [e] at h
  rw [h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hx.ne',
    Complex.ofReal_one, one_mul]

/-! ### The bounds off the saddle -/

lemma Brest_anti {x t : ℝ} (ht : 0 < t) (htx : t ≤ x) (hx1 : x ≤ 1) : Brest x ≤ Brest t := by
  have hx : 0 < x := by linarith
  unfold Brest
  have h1 : (√x)⁻¹ ≤ (√t)⁻¹ := inv_anti₀ (Real.sqrt_pos.2 ht) (Real.sqrt_le_sqrt htx)
  have h2 : π ^ 2 / (48 * x) ≤ π ^ 2 / (48 * t) := by gcongr
  have h3 : Real.log (1 / x) ≤ Real.log (1 / t) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le ht htx)
  have h4 : 0 ≤ Real.log (1 / x) := Real.log_nonneg (by rw [le_div_iff₀ hx]; linarith)
  gcongr

lemma Brest_le {t : ℝ} (ht : 0 < t) (ht0 : t ≤ 1e-30) :
    Brest t ≤ 2 * Real.exp (π ^ 2 / (48 * t) + 0.000025 / t) := by
  have h := lower_order ht ht0
  unfold Brest
  rw [Real.exp_add, Real.exp_add]
  calc 2 * (√t)⁻¹ * (Real.exp (π ^ 2 / (48 * t)) * Real.exp (20 * (√t)⁻¹ * Real.log (1 / t)))
      = 2 * Real.exp (π ^ 2 / (48 * t)) *
          ((√t)⁻¹ * Real.exp (20 * (√t)⁻¹ * Real.log (1 / t))) := by ring
    _ ≤ 2 * Real.exp (π ^ 2 / (48 * t)) * Real.exp (0.000025 / t) := by gcongr
    _ = _ := by ring

lemma norm_fM_le {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) (n : ℕ) {c : ℝ}
    (h1 : √15 * x ≤ |c|) (h2 : |c| ≤ π - √15 * x) :
    ‖fM n (x + c * I)‖ ≤ Brest x * Real.exp (n * x) := by
  have h := V189.lemmaP186_c hx hx4 (θ := -c) (by rwa [abs_neg]) (by rwa [abs_neg])
  rw [fM, norm_mul, Complex.norm_exp]
  have e : ((x : ℂ) - ((-c : ℝ) : ℂ) * I) = x + c * I := by push_cast; ring
  rw [e] at h
  have : ((n : ℂ) * (x + c * I)).re = n * x := by simp
  rw [this]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- `π/√5 ≥ 1.4049`. -/
lemma pi_div_sqrt5 : 1.4049 ≤ π / √5 := by
  have h5 : √5 ≤ 2.236068 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h5' : 0 < √5 := by positivity
  rw [le_div_iff₀ h5']
  nlinarith [Real.pi_gt_d6]

lemma exp_pi_sqrt {n : ℝ} (hn : 0 ≤ n) : π * √(n / 5) = π / √5 * √n := by
  rw [Real.sqrt_div hn]; ring

/-- Absorbing `n²e^{1.391√n}` into `n^{−5/4}e^{π√(n/5)}`. -/
lemma absorb : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 1 ≤ n →
    n ^ 2 * Real.exp (1.391 * √n) ≤ C * n ^ (-(5 / 4) : ℝ) * Real.exp (π * √(n / 5)) := by
  obtain ⟨C, hC0, hC⟩ := rpow_le_exp_sqrt (δ := 0.0139) (by norm_num) (2 + 5 / 4)
  refine ⟨C, hC0, fun n hn ↦ ?_⟩
  have hnp : 0 < n := by linarith
  have h := hC n hn
  have hinv : n ^ (-(5 / 4) : ℝ) * n ^ (2 + 5 / 4 : ℝ) = n ^ 2 := by
    rw [← Real.rpow_add hnp]; norm_num
  have hs : 1.4049 * √n ≤ π * √(n / 5) := by
    rw [exp_pi_sqrt hnp.le]; gcongr; exact pi_div_sqrt5
  calc n ^ 2 * Real.exp (1.391 * √n)
      = n ^ (-(5 / 4) : ℝ) * n ^ (2 + 5 / 4 : ℝ) * Real.exp (1.391 * √n) := by rw [hinv]
    _ ≤ n ^ (-(5 / 4) : ℝ) * (C * Real.exp (0.0139 * √n)) * Real.exp (1.391 * √n) := by
        gcongr
    _ = C * n ^ (-(5 / 4) : ℝ) * Real.exp (1.4049 * √n) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ C * n ^ (-(5 / 4) : ℝ) * Real.exp (π * √(n / 5)) := by gcongr

/-! ### Laplace's method at the saddle `σ = 0` -/

/-- `Ψ₁(v) = h₁(v) − h₁(0)`, `h₁(σ) = 1 + iσ + 1/(1 + iσ)`. -/
def h1Psi (v : ℂ) : ℂ := 1 + I * v + 1 / (1 + I * v) - 2

/-- The constant `(2/√5)^{1/2}`. -/
def c1W : ℂ := ((√(2 / √5) : ℝ) : ℂ)

/-- `τ = t(1 + iv)` with `t = π²s/20`. -/
def τ1 (v : ℝ) (s : ℂ) : ℂ := ((π ^ 2 * s.re / 20 : ℝ) : ℂ) * (1 + (v : ℂ) * I)

/-- The amplitude `g₁(τ)e^{−π²/(20τ)}`. -/
def A1 (v : ℝ) (s : ℂ) : ℂ := V189.gc 1 (τ1 v s) * cexp (-(π ^ 2 / (20 * τ1 v s)))

/-- The parameters `s = 20t/π²`, real, `0 < s ≤ 1`. -/
def T1W : Set ℂ := {s | s.im = 0 ∧ 0 < s.re ∧ s.re ≤ 1}

lemma one_add_I_mul_ne' {v : ℂ} (hv : ‖v‖ < 1) : 1 + I * v ≠ 0 := by
  intro h
  have him : (1 + I * v).re = 1 - v.im := by simp; ring
  rw [h, Complex.zero_re] at him
  linarith [(abs_le.1 (Complex.abs_im_le_norm v)).2]

lemma hasDerivAt_h1Psi {v : ℂ} (hv : 1 + I * v ≠ 0) :
    HasDerivAt h1Psi (I - I / (1 + I * v) ^ 2) v := by
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 + I * w) I v := by
    simpa using ((hasDerivAt_id v).const_mul I).const_add 1
  have h2 := (hasDerivAt_const v (1 : ℂ)).div h1 hv
  have h3 := ((h1.add h2).sub_const 2)
  have e : I + (0 * (1 + I * v) - 1 * I) / (1 + I * v) ^ 2 = I - I / (1 + I * v) ^ 2 := by ring
  rw [e] at h3
  exact h3

lemma hasDerivAt_dh1Psi {v : ℂ} (hv : 1 + I * v ≠ 0) :
    HasDerivAt (fun v : ℂ ↦ I - I / (1 + I * v) ^ 2) (-2 / (1 + I * v) ^ 3) v := by
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 + I * w) I v := by
    simpa using ((hasDerivAt_id v).const_mul I).const_add 1
  have h1s : HasDerivAt (fun w : ℂ ↦ (1 + I * w) ^ 2) (2 * (1 + I * v) * I) v := by
    convert h1.pow 2 using 1; simp
  have h2 := ((hasDerivAt_const v I).div h1s (pow_ne_zero 2 hv)).const_sub I
  convert h2 using 1
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma ev_ne' : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + I * v ≠ 0 :=
  Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) one_pos) fun v hv ↦
    one_add_I_mul_ne' (by simpa using hv)

lemma analyticAt_h1Psi : AnalyticAt ℂ h1Psi 0 :=
  analyticAt_iff_eventually_differentiableAt.2
    (ev_ne'.mono fun _ hv ↦ (hasDerivAt_h1Psi hv).differentiableAt)

lemma h1Psi_zero : h1Psi 0 = 0 := by norm_num [h1Psi]

lemma deriv_h1Psi_zero : deriv h1Psi 0 = 0 := by
  rw [(hasDerivAt_h1Psi (by simp)).deriv]; simp

lemma deriv2_h1Psi_zero : deriv (deriv h1Psi) 0 = -2 := by
  have he : deriv h1Psi =ᶠ[𝓝 0] fun v ↦ I - I / (1 + I * v) ^ 2 :=
    ev_ne'.mono fun v hv ↦ (hasDerivAt_h1Psi hv).deriv
  rw [he.deriv_eq, (hasDerivAt_dh1Psi (by simp)).deriv]
  simp

lemma re_h1Psi (v : ℝ) : (h1Psi v).re = -(v ^ 2 / (1 + v ^ 2)) := by
  have hd : (1 + v ^ 2 : ℝ) ≠ 0 := by positivity
  simp [h1Psi, Complex.normSq_apply]
  field_simp
  ring

lemma continuousOn_h1Psi : ContinuousOn (fun v : ℝ ↦ h1Psi v) (Icc (-1) 1) := by
  refine fun v _ ↦ ((hasDerivAt_h1Psi ?_).continuousAt.comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt
  intro h; have := congrArg Complex.re h; simp at this

lemma T1W_ne {s : ℂ} (hs : s ∈ T1W) : s ≠ 0 := fun h ↦ by
  rw [h] at hs; simp [T1W] at hs

lemma T1W_eq {s : ℂ} (hs : s ∈ T1W) : s = (s.re : ℂ) :=
  Complex.ext (by simp) (by simp [hs.1])

lemma T1W_norm {s : ℂ} (hs : s ∈ T1W) : ‖s‖ = s.re := by
  rw [T1W_eq hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.2.1]; simp

lemma re_h1Psi_div {s : ℂ} (hs : s ∈ T1W) {v : ℝ} (hv : |v| ≤ 1) :
    (h1Psi v / s).re ≤ -(1 / 2) * v ^ 2 / ‖s‖ := by
  rw [T1W_norm hs]
  conv_lhs => rw [T1W_eq hs]
  rw [Complex.div_ofReal_re, re_h1Psi]
  have hs0 := hs.2.1
  have h1 : v ^ 2 ≤ 1 := by nlinarith [abs_le.1 hv]
  rw [div_le_div_iff_of_pos_right hs0]
  have : v ^ 2 / 2 ≤ v ^ 2 / (1 + v ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) (by linarith)
  linarith

lemma τ1_re {v : ℝ} {s : ℂ} : (τ1 v s).re = π ^ 2 * s.re / 20 := by
  rw [τ1, Complex.re_ofReal_mul]; simp

lemma τ1_ne {v : ℝ} {s : ℂ} (hs : s ∈ T1W) : τ1 v s ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [τ1_re, Complex.zero_re] at this
  have := hs.2.1
  have : 0 < π ^ 2 * s.re / 20 := by positivity
  linarith

lemma continuous_A1 {s : ℂ} (hs : s ∈ T1W) : Continuous fun v : ℝ ↦ A1 v s := by
  have hre : ∀ v : ℝ, 0 < (τ1 v s).re := fun v ↦ by
    rw [τ1_re]; have := hs.2.1; positivity
  have h1 : Continuous fun v : ℝ ↦ τ1 v s := by unfold τ1; fun_prop
  have h2 : Continuous fun v : ℝ ↦ V189.gc 1 (τ1 v s) :=
    (V189.continuousOn_gc' (by simp)).comp_continuous h1 fun v ↦ hre v
  have h3 : Continuous fun v : ℝ ↦ cexp (-(π ^ 2 / (20 * τ1 v s))) :=
    (continuous_const.div (continuous_const.mul h1) fun v ↦
      mul_ne_zero (by norm_num) (τ1_ne hs)).neg.cexp
  exact h2.mul h3

/-- The amplitude is `(2/√5)^{1/2} + O(s)` (Lemma P189 (c)). -/
lemma A1_bound : ∃ K, ∀ s ∈ T1W, ∀ v : ℝ, |v| ≤ 1 → ‖A1 v s - c1W‖ ≤ K * ‖s‖ := by
  obtain ⟨C, hC⟩ := V189.lemmaP189_c
  refine ⟨|C| * π ^ 2 / 20, fun s hs v hv ↦ ?_⟩
  have hs0 := hs.2.1
  have hs1 := hs.2.2
  set t := π ^ 2 * s.re / 20
  have ht : 0 < t := by positivity
  have ht2 : t ≤ 1 / 2 := by
    simp only [t]; nlinarith [Real.pi_lt_d2, Real.pi_pos]
  obtain ⟨ε, hε, he⟩ := hC t v ht ht2 hv
  have hτ : τ1 v s = (t : ℂ) * (1 + (v : ℂ) * I) := rfl
  have hA : A1 v s = c1W + ε := by
    rw [A1, hτ, he, mul_comm, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul, c1W]
  rw [hA, add_sub_cancel_left, T1W_norm hs]
  calc ‖ε‖ ≤ C * t := hε
    _ ≤ |C| * t := by gcongr; exact le_abs_self C
    _ = |C| * π ^ 2 / 20 * s.re := by simp only [t]; ring

/-- Lemma P188 for `g₁` near the saddle. -/
lemma laplace_M : ∃ C, ∀ s ∈ T1W, ‖s‖ ≤ 1 →
    ‖(∫ v in (-1 : ℝ)..1, A1 v s * cexp (h1Psi v / s)) -
      (2 * π * s / 2) ^ (1 / 2 : ℂ) * c1W‖ ≤ C * (‖s‖ * √‖s‖) := by
  obtain ⟨K, hK⟩ := A1_bound
  obtain ⟨C, hC⟩ := V189.laplace_bound (Ψ := h1Psi) (a := fun _ ↦ c1W) (A := A1) (β := 2)
    (δ := 1) (κ := 1 / 2) (K := K) (T := T1W) one_pos (by norm_num) continuousOn_h1Psi
    continuousOn_const analyticAt_h1Psi analyticAt_const h1Psi_zero deriv_h1Psi_zero
    deriv2_h1Psi_zero (fun _ h ↦ T1W_ne h) (fun _ h _ hv ↦ re_h1Psi_div h hv)
    (fun _ h ↦ (continuous_A1 h).continuousOn) (fun s h v hv ↦ hK s h v hv)
  exact ⟨C, fun s hs hs1 ↦ (hC s hs hs1).2⟩

/-! ### The sizes of `t_n` and `t₁` -/

lemma nt1 {n : ℝ} (hn : 0 < n) : n * t1 n = π / (2 * √5) * √n := by
  have h := inv_t1 n
  have ht := t1_pos hn
  have h5 : 0 < √5 := by positivity
  have hs : 0 < √n := Real.sqrt_pos.2 hn
  rw [one_div, inv_eq_iff_eq_inv, inv_div] at h
  rw [h]; field_simp; rw [Real.sq_sqrt hn.le]

lemma inv_tn {n : ℝ} (hn : 0 < n) : 1 / tn Vcl n = 2 / √Vcl * √n := by
  have hV : (0 : ℝ) < Vcl := by linarith [Vcl_ge]
  have h := sqrt_n hV hn
  have ht := tn_pos hV hn
  have hs : 0 < √Vcl := Real.sqrt_pos.2 hV
  rw [h]; field_simp

lemma t1_le {n : ℝ} (hn : 0 < n) : t1 n ≤ 1 / √n := by
  have h := inv_t1 n
  have ht := t1_pos hn
  have hs : 0 < √n := Real.sqrt_pos.2 hn
  have h5 : 2 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [le_div_iff₀ hs]
  have e : t1 n * √n * (2 * √5) = π := by
    rw [one_div, inv_eq_iff_eq_inv, inv_div] at h; rw [h]; field_simp
  nlinarith [Real.pi_lt_d2]

lemma tn_le_t1 {n : ℝ} (hn : 0 < n) : tn Vcl n ≤ t1 n := by
  have h1 := inv_tn hn
  have h2 := inv_t1 n
  have ht := tn_pos (by linarith [Vcl_ge] : (0 : ℝ) < Vcl) hn
  have ht1 := t1_pos hn
  have hs : 0 < √n := Real.sqrt_pos.2 hn
  have hV := sqrtV_le'
  have hV1 := sqrtV_ge'
  have h5 : √5 ≤ 2.2361 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [← one_div_le_one_div ht1 ht, h1, h2, div_mul_eq_mul_div, div_le_div_iff₀ Real.pi_pos
    (by positivity)]
  have : √Vcl * √5 ≤ π := by nlinarith [Real.pi_gt_d2]
  nlinarith [mul_nonneg (sub_nonneg.2 this) hs.le]

lemma pow_five_quarter_le {x n : ℝ} (hx : 0 < x) (hn : 0 < n) (hxn : x ≤ 1 / √n) :
    x * (x * √x) ≤ n ^ (-(5 / 4) : ℝ) := by
  have hA : 0 ≤ x * (x * √x) := by positivity
  have hB : 0 ≤ n ^ (-(5 / 4) : ℝ) := by positivity
  refine (pow_le_pow_iff_left₀ hA hB (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  have h4 : (n ^ (-(5 / 4) : ℝ)) ^ 4 = (n ^ 5)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le,
      show (-(5 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn.le,
      Real.rpow_natCast]
  rw [h4, mul_pow, mul_pow, sqrt_pow_four hx.le]
  have hs : 0 < √n := Real.sqrt_pos.2 hn
  have hx2 : x ^ 2 ≤ n⁻¹ := by
    have := pow_le_pow_left₀ hx.le hxn 2
    rwa [div_pow, Real.sq_sqrt hn.le, one_pow, one_div] at this
  have e : x ^ 4 * (x ^ 4 * x ^ 2) = (x ^ 2) ^ 5 := by ring
  rw [e, ← inv_pow]
  exact pow_le_pow_left₀ (by positivity) hx2 5

/-! ### The main term -/

/-- `M₀(n) = e^{π√(n/5)}/(2√5·n^{3/4})`. -/
def M0 (n : ℝ) : ℝ := Real.exp (π * √(n / 5)) / (2 * √5) * n ^ (-(3 / 4) : ℝ)

/-- The parameter `s = 20t₁/π²` of Laplace's method. -/
def sM (n : ℝ) : ℂ := ((20 * t1 n / π ^ 2 : ℝ) : ℂ)

lemma s1_mem {n : ℝ} (hn : 0 < n) (ht : t1 n ≤ 1 / 4) : sM n ∈ T1W := by
  have h1 := t1_pos hn
  refine ⟨by rw [sM, Complex.ofReal_im], by simp only [sM, Complex.ofReal_re]; positivity, ?_⟩
  simp only [sM, Complex.ofReal_re]
  rw [div_le_one (by positivity)]
  nlinarith [Real.pi_gt_three]

lemma fM_eq (n : ℕ) {σ : ℝ} (hn : 0 < n) :
    fM n ((t1 n : ℂ) * (1 + σ * I)) =
      cexp (2 / sM n) * (A1 σ (sM n) * cexp (h1Psi σ / sM n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := t1_pos hn0
  have hsq := t1_sq hn0
  have hτ : τ1 σ (sM n) = (t1 n : ℂ) * (1 + σ * I) := by
    rw [τ1, sM, Complex.ofReal_re]
    congr 2
    field_simp
  rw [A1, hτ, fM, show ∀ a b c d : ℂ, cexp a * (b * cexp c * cexp d) = b * cexp (c + d + a) by
    intro a b c d; rw [Complex.exp_add, Complex.exp_add]; ring]
  congr 2
  have h1 : (1 : ℂ) + σ * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h2 : (1 : ℂ) + I * σ ≠ 0 := by rwa [mul_comm]
  have ht' : (t1 n : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsq' : (n : ℂ) * (t1 n : ℂ) ^ 2 = π ^ 2 / 20 := by exact_mod_cast hsq
  rw [h1Psi, sM]
  push_cast
  field_simp
  linear_combination (20 + 40 * σ * I + 20 * σ ^ 2 * I ^ 2) * hsq'

lemma main_real {n : ℝ} (hn : 0 < n) :
    (2 * π)⁻¹ * t1 n * (√(π * (20 * t1 n / π ^ 2)) * √(2 / √5)) =
      (2 * √5)⁻¹ * n ^ (-(3 / 4) : ℝ) := by
  have ht := t1_pos hn
  have hsq := t1_sq hn
  have hA : 0 ≤ (2 * π)⁻¹ * t1 n * (√(π * (20 * t1 n / π ^ 2)) * √(2 / √5)) := by positivity
  have hB : 0 ≤ (2 * √5)⁻¹ * n ^ (-(3 / 4) : ℝ) := by positivity
  refine (pow_left_inj₀ hA hB (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  have hn34 : (n ^ (-(3 / 4) : ℝ)) ^ 4 = (n ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le,
      show (-(3 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn.le,
      Real.rpow_natCast]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, mul_pow, mul_pow, mul_pow, hn34, sqrt_pow_four (by positivity),
    sqrt_pow_four (by positivity), inv_pow, inv_pow]
  have ht2 : t1 n ^ 2 = π ^ 2 / (20 * n) := by field_simp; linarith
  have e : t1 n ^ 4 * (π * (20 * t1 n / π ^ 2)) ^ 2 = 400 / π ^ 2 * (t1 n ^ 2) ^ 3 := by
    field_simp; norm_num
  calc ((2 * π) ^ 4)⁻¹ * t1 n ^ 4 * ((π * (20 * t1 n / π ^ 2)) ^ 2 * (2 / √5) ^ 2)
      = ((2 * π) ^ 4)⁻¹ * (400 / π ^ 2 * (t1 n ^ 2) ^ 3) * (2 / √5) ^ 2 := by rw [← e]; ring
    _ = _ := by
      rw [ht2, div_pow 2 √5 2, h5, show (2 * √5) ^ 4 = 16 * (√5 ^ 2) ^ 2 by ring, h5]
      field_simp
      ring

lemma two_div_sM {n : ℝ} (hn0 : 0 < n) : 2 / sM n = ((π * √(n / 5) : ℝ) : ℂ) := by
  have h := inv_t1 n
  rw [one_div, inv_eq_iff_eq_inv, inv_div] at h
  rw [sM, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div]
  congr 1
  rw [exp_pi_sqrt hn0.le, h]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have : 0 < √5 := by positivity
  have : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  field_simp
  rw [h5]; ring

lemma mainM_eq {n : ℕ} (hn : 0 < n) :
    (2 * π : ℂ)⁻¹ * t1 n * (cexp (2 / sM n) * ((2 * π * sM n / 2) ^ (1 / 2 : ℂ) * c1W)) =
      (M0 n : ℂ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := t1_pos hn0
  have e1 := two_div_sM hn0
  have e2 : (2 * π * sM n / 2 : ℂ) ^ (1 / 2 : ℂ) = ((√(π * (20 * t1 n / π ^ 2)) : ℝ) : ℂ) := by
    have : (2 * π * sM n / 2 : ℂ) = ((π * (20 * t1 n / π ^ 2) : ℝ) : ℂ) := by
      rw [sM]; push_cast; ring
    rw [this, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  rw [e1, e2, c1W, ← Complex.ofReal_exp, M0]
  have h := main_real hn0
  have e3 : Real.exp (π * √(n / 5)) / (2 * √5) * (n : ℝ) ^ (-(3 / 4) : ℝ) =
      (2 * π)⁻¹ * t1 n * (Real.exp (π * √(n / 5)) *
        (√(π * (20 * t1 n / π ^ 2)) * √(2 / √5))) := by
    rw [show ∀ a b c : ℝ, a / b * c = a * (b⁻¹ * c) by intro a b c; ring, ← h]; ring
  rw [e3]; push_cast; ring

/-! ### The exponents -/

lemma sizes {n : ℝ} (hn : 1e60 ≤ n) :
    0 < tn Vcl n ∧ tn Vcl n ≤ t1 n ∧ t1 n ≤ 1e-30 := by
  have hn0 : 0 < n := by linarith
  have hs : 1e30 ≤ √n := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  refine ⟨tn_pos (by linarith [Vcl_ge]) hn0, tn_le_t1 hn0, (t1_le hn0).trans ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma pi_div_2sqrt5 : π / (2 * √5) ≤ 0.71 := by
  have h5 : 2.236 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_lt_d2]

lemma expo_side {n : ℝ} (hn : 1e60 ≤ n) :
    π ^ 2 / (48 * tn Vcl n) + 0.000025 / tn Vcl n + n * t1 n ≤ 1.391 * √n := by
  have hn0 : 0 < n := by linarith
  have h := inv_tn hn0
  have hV := sqrtV_ge'
  have hs : 0 ≤ √n := Real.sqrt_nonneg n
  have e : π ^ 2 / (48 * tn Vcl n) + 0.000025 / tn Vcl n =
      (π ^ 2 / 48 + 0.000025) * (1 / tn Vcl n) := by ring
  rw [e, h, nt1 hn0]
  have h2 : 2 / √Vcl ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hπ : π ^ 2 ≤ 9.87 := by nlinarith [Real.pi_lt_d6, Real.pi_pos]
  have := pi_div_2sqrt5
  have h3 : (π ^ 2 / 48 + 0.000025) * (2 / √Vcl) ≤ 0.42 := by
    calc (π ^ 2 / 48 + 0.000025) * (2 / √Vcl) ≤ (π ^ 2 / 48 + 0.000025) * 2 := by
          gcongr
      _ ≤ 0.42 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h3 hs, mul_le_mul_of_nonneg_right this hs]

lemma expo_line {n : ℝ} (hn : 0 < n) : 0.483 * (1 / t1 n) + n * t1 n ≤ 1.391 * √n := by
  rw [inv_t1, nt1 hn]
  have hs : 0 ≤ √n := Real.sqrt_nonneg n
  have h5 : 2.236067 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  have h5' : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hk : 0.483 * (2 * √5) / π + π / (2 * √5) ≤ 1.391 := by
    rw [div_add_div _ _ Real.pi_ne_zero (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  have e : 0.483 * (2 * √5 * √n / π) + π / (2 * √5) * √n =
      (0.483 * (2 * √5) / π + π / (2 * √5)) * √n := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hk hs

/-- The bound on the sides of the rectangle and the extra pieces (Lemma P186 (c)). -/
lemma side_bound (n : ℕ) (hn : (1e60 : ℝ) ≤ n) {x c : ℝ} (hx1 : tn Vcl n ≤ x)
    (hx2 : x ≤ t1 n) (hc1 : lamB * x ≤ |c|) (hc2 : |c| ≤ lamB * t1 n) :
    ‖fM n (x + c * I)‖ ≤ 2 * Real.exp (1.391 * √(n : ℝ)) := by
  obtain ⟨ht, htt, ht1⟩ := sizes hn
  have hx : 0 < x := by linarith
  have hl : lamB = √15 := rfl
  have h15 : √15 ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h := norm_fM_le hx (by linarith) n (c := c) (by rw [← hl]; exact hc1) (by
    rw [← hl]
    have : lamB * x ≤ lamB * t1 n := by rw [hl]; gcongr
    nlinarith [Real.pi_gt_three])
  refine h.trans ?_
  have hn0 : (0 : ℝ) < n := by linarith
  calc Brest x * Real.exp (n * x) ≤ (2 * Real.exp (π ^ 2 / (48 * tn Vcl n) +
      0.000025 / tn Vcl n)) * Real.exp (n * t1 n) := by
        gcongr
        · exact (Brest_anti ht hx1 (by linarith)).trans (Brest_le ht (by linarith))
    _ = 2 * Real.exp (π ^ 2 / (48 * tn Vcl n) + 0.000025 / tn Vcl n + n * t1 n) := by
        simp only [Real.exp_add]; ring
    _ ≤ 2 * Real.exp (1.391 * √(n : ℝ)) := by gcongr; exact expo_side hn

/-- The bound on `Re τ = t₁`, `1 ≤ |σ| ≤ λ` (Lemma P189 (d)). -/
lemma line_bound : ∃ K, 0 ≤ K ∧ ∀ n : ℕ, (1e60 : ℝ) ≤ n → ∀ σ : ℝ, 1 ≤ |σ| → |σ| ≤ lamB →
    ‖fM n ((t1 n : ℂ) * (1 + σ * I))‖ ≤ K * n * Real.exp (1.391 * √(n : ℝ)) := by
  obtain ⟨C, hC⟩ := V189.lemmaP189_d
  refine ⟨3 * max C 0, by positivity, fun n hn σ hσ1 hσ ↦ ?_⟩
  obtain ⟨_, _, ht1⟩ := sizes hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ht := t1_pos hn0
  have h := hC (t1 n) σ ht (by linarith) hσ1 hσ
  have hsq := t1_sq hn0
  have hinv : 1 / t1 n ^ 2 ≤ 3 * n := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
  rw [fM, norm_mul, Complex.norm_exp]
  have hre : ((n : ℂ) * ((t1 n : ℂ) * (1 + σ * I))).re = n * t1 n := by simp
  rw [hre]
  calc ‖V189.gc 1 ((t1 n : ℂ) * (1 + σ * I))‖ * Real.exp (n * t1 n)
      ≤ max C 0 / t1 n ^ 2 * Real.exp (0.483 / t1 n) * Real.exp (n * t1 n) := by
        gcongr
        exact h.trans (by gcongr; exact le_max_left _ _)
    _ = max C 0 * (1 / t1 n ^ 2) * Real.exp (0.483 * (1 / t1 n) + n * t1 n) := by
        rw [Real.exp_add]; ring_nf
    _ ≤ max C 0 * (3 * n) * Real.exp (1.391 * √(n : ℝ)) := by
        gcongr; exact expo_line hn0
    _ = _ := by ring

/-! ### Assembly -/

lemma continuous_fM_line (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Continuous fun σ : ℝ ↦ fM n ((x : ℂ) * (1 + σ * I)) :=
  (continuousOn_fM n).comp_continuous (by fun_prop) fun σ ↦ by
    change 0 < ((x : ℂ) * (1 + σ * I)).re; simpa using hx

lemma norm5 (a b c d z : ℂ) : ‖a - b - c - d + z‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖z‖ := by
  have := norm_add_le (a - b - c - d) z
  have := norm_sub_le (a - b - c) d
  have := norm_sub_le (a - b) c
  have := norm_sub_le a b
  linarith

/-- `M*(n) − M₀(n)` as the sum of the pieces. -/
lemma decomp (n : ℕ) (hn : (1e60 : ℝ) ≤ n) (H : ℝ) (hH : H = lamB * t1 n) :
    Mstar Vcl n - (M0 n : ℂ) = (2 * π : ℂ)⁻¹ *
      ((t1 n : ℂ) * ((∫ σ in (-lamB)..(-1), fM n ((t1 n : ℂ) * (1 + σ * I))) +
          ∫ σ in (1 : ℝ)..lamB, fM n ((t1 n : ℂ) * (1 + σ * I))) -
        I * ((∫ x in (tn Vcl n)..(t1 n), fM n (x + (-H) * I)) -
          ∫ x in (tn Vcl n)..(t1 n), fM n (x + H * I)) -
        (∫ y in (-H)..(-(lamB * tn Vcl n)), fM n (tn Vcl n + y * I)) -
        (∫ y in (lamB * tn Vcl n)..H, fM n (tn Vcl n + y * I)) +
        (t1 n : ℂ) * (cexp (2 / sM n) * ((∫ v in (-1 : ℝ)..1, A1 v (sM n) * cexp (h1Psi v / sM n)) -
          (2 * π * sM n / 2) ^ (1 / 2 : ℂ) * c1W))) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN : 0 < n := by exact_mod_cast hn0
  obtain ⟨ht, htt, _⟩ := sizes hn
  have ht₁ := t1_pos hn0
  have hM := Mstar_eq_vert hnN
  have hr := rect_eq n (H := H) ht htt
  have hcv := continuous_fM_vert n ht
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hcv.intervalIntegrable (μ := volume) (-H) (-(lamB * tn Vcl n)))
    (hcv.intervalIntegrable (μ := volume) _ H)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hcv.intervalIntegrable (μ := volume) (-(lamB * tn Vcl n)) (lamB * tn Vcl n))
    (hcv.intervalIntegrable (μ := volume) _ H)
  have hv := vert_scale n ht₁ (-lamB) lamB
  rw [neg_mul, ← hH] at hv
  have hg := continuous_fM_line n ht₁
  have hs3 := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-lamB) (-1))
    (hg.intervalIntegrable (μ := volume) (-1) lamB)
  have hs4 := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-1) 1)
    (hg.intervalIntegrable (μ := volume) 1 lamB)
  have hc : ∫ σ in (-1 : ℝ)..1, fM n ((t1 n : ℂ) * (1 + σ * I)) =
      cexp (2 / sM n) * ∫ v in (-1 : ℝ)..1, A1 v (sM n) * cexp (h1Psi v / sM n) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun σ _ ↦ fM_eq n hnN
  rw [hM, ← mainM_eq hnN]
  linear_combination (2 * π : ℂ)⁻¹ * (hs2 + hs1 + hr + hv - (t1 n : ℂ) * hs3 -
    (t1 n : ℂ) * hs4 + (t1 n : ℂ) * hc)

lemma norm_sM {n : ℝ} (hn : 0 < n) : ‖sM n‖ = 20 * t1 n / π ^ 2 := by
  have := t1_pos hn
  rw [sM, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- The central piece: `t₁|e^{2/s}|·|Laplace error| ≤ 6C·n^{−5/4}e^{π√(n/5)}`. -/
lemma central_bound : ∃ C, 0 ≤ C ∧ ∀ n : ℕ, (1e60 : ℝ) ≤ n →
    ‖(t1 n : ℂ) * (cexp (2 / sM n) * ((∫ v in (-1 : ℝ)..1, A1 v (sM n) * cexp (h1Psi v / sM n)) -
      (2 * π * sM n / 2) ^ (1 / 2 : ℂ) * c1W))‖ ≤
      C * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (π * √((n : ℝ) / 5)) := by
  obtain ⟨CL, hCL⟩ := laplace_M
  refine ⟨6 * max CL 0, by positivity, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨_, _, ht1⟩ := sizes hn
  have ht := t1_pos hn0
  have hmem := s1_mem hn0 (by linarith)
  have hsn := norm_sM hn0
  have hs3 : ‖sM n‖ ≤ 3 * t1 n := by
    have : 9 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [hsn, div_le_iff₀ (by positivity)]; nlinarith
  have hL := hCL (sM n) hmem (by linarith)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, two_div_sM hn0,
    Complex.norm_exp_ofReal]
  have hsq : √‖sM n‖ ≤ 2 * √(t1 n) := by
    calc √‖sM n‖ ≤ √(3 * t1 n) := Real.sqrt_le_sqrt hs3
      _ = √3 * √(t1 n) := Real.sqrt_mul (by norm_num) _
      _ ≤ 2 * √(t1 n) := by
          gcongr; exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hp := pow_five_quarter_le ht hn0 (t1_le hn0)
  calc t1 n * (Real.exp (π * √(n / 5)) * ‖(∫ v in (-1 : ℝ)..1, A1 v (sM n) *
        cexp (h1Psi v / sM n)) - (2 * π * sM n / 2) ^ (1 / 2 : ℂ) * c1W‖)
      ≤ t1 n * (Real.exp (π * √(n / 5)) * (max CL 0 * ((3 * t1 n) * (2 * √(t1 n))))) := by
        gcongr
        refine hL.trans ?_
        gcongr
        exact le_max_left _ _
    _ = 6 * max CL 0 * (t1 n * (t1 n * √(t1 n))) * Real.exp (π * √(n / 5)) := by ring
    _ ≤ 6 * max CL 0 * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (π * √((n : ℝ) / 5)) := by gcongr

lemma norm_two_pi_inv_le : ‖(2 * π : ℂ)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  have : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [this]; exact inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])

/-- The pieces off the saddle: the line `Re τ = t₁`, `1 ≤ |σ| ≤ λ`, the horizontal sides and
the extra pieces of `Re τ = t_n` are `O(n²e^{1.391√n})`. -/
lemma pieces_bound : ∃ K', 0 ≤ K' ∧ ∀ n : ℕ, (1e60 : ℝ) ≤ n → ∀ H : ℝ, H = lamB * t1 n →
    ‖(t1 n : ℂ) * ((∫ σ in (-lamB)..(-1), fM n ((t1 n : ℂ) * (1 + σ * I))) +
          ∫ σ in (1 : ℝ)..lamB, fM n ((t1 n : ℂ) * (1 + σ * I))) -
        I * ((∫ x in (tn Vcl n)..(t1 n), fM n (x + (-H) * I)) -
          ∫ x in (tn Vcl n)..(t1 n), fM n (x + H * I)) -
        (∫ y in (-H)..(-(lamB * tn Vcl n)), fM n (tn Vcl n + y * I)) -
        (∫ y in (lamB * tn Vcl n)..H, fM n (tn Vcl n + y * I))‖ ≤
      K' * (n : ℝ) ^ 2 * Real.exp (1.391 * √(n : ℝ)) := by
  obtain ⟨K, hK0, hK⟩ := line_bound
  refine ⟨8 * K + 20, by positivity, fun n hn H hH ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨ht, htt, ht1⟩ := sizes hn
  have ht₁ := t1_pos hn0
  have hl : lamB = √15 := rfl
  have hl4 : lamB ≤ 4 := by rw [hl]; exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hl1 : 1 ≤ lamB := by rw [hl]; exact Real.le_sqrt_of_sq_le (by norm_num)
  have hH0 : 0 ≤ H := by rw [hH]; exact mul_nonneg (by linarith) ht₁.le
  have hH4 : H ≤ 4 := by
    calc H = lamB * t1 n := hH
      _ ≤ 4 * 1 := mul_le_mul hl4 (by linarith) ht₁.le (by norm_num)
      _ = 4 := by norm_num
  have hlt : lamB * tn Vcl n ≤ H := by rw [hH]; gcongr
  obtain ⟨E, hEd⟩ : ∃ E, E = Real.exp (1.391 * √(n : ℝ)) := ⟨_, rfl⟩
  have hE : 0 ≤ E := hEd ▸ (Real.exp_pos _).le
  -- the line `Re τ = t₁`, `1 ≤ |σ| ≤ λ`
  have hL1 : ‖∫ σ in (-lamB)..(-1), fM n ((t1 n : ℂ) * (1 + σ * I))‖ ≤ K * n * E * 4 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * n * E)
      fun σ hσ ↦ ?_).trans ?_
    · rw [uIoc_of_le (by linarith)] at hσ
      exact hEd ▸ hK n hn σ (by rw [abs_of_neg (by linarith [hσ.2])]; linarith [hσ.2])
        (by rw [abs_of_neg (by linarith [hσ.2])]; linarith [hσ.1])
    · gcongr; rw [abs_le]; constructor <;> linarith
  have hL2 : ‖∫ σ in (1 : ℝ)..lamB, fM n ((t1 n : ℂ) * (1 + σ * I))‖ ≤ K * n * E * 4 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * n * E)
      fun σ hσ ↦ ?_).trans ?_
    · rw [uIoc_of_le hl1] at hσ
      exact hEd ▸ hK n hn σ (by rw [abs_of_pos (by linarith [hσ.1])]; linarith [hσ.1])
        (by rw [abs_of_pos (by linarith [hσ.1])]; linarith [hσ.2])
    · gcongr; rw [abs_le]; constructor <;> linarith
  -- the horizontal sides
  have hB : ‖∫ x in (tn Vcl n)..(t1 n), fM n (x + (-H) * I)‖ ≤ 2 * E * 1 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * E) fun x hx ↦ ?_).trans ?_
    · rw [uIoc_of_le htt] at hx
      have := side_bound n hn (x := x) (c := -H) hx.1.le hx.2
        (by rw [abs_neg, abs_of_nonneg hH0, hH]; gcongr; exact hx.2)
        (by rw [abs_neg, abs_of_nonneg hH0, hH])
      rwa [Complex.ofReal_neg, ← hEd] at this
    · gcongr; rw [abs_le]; constructor <;> linarith
  have hT : ‖∫ x in (tn Vcl n)..(t1 n), fM n (x + H * I)‖ ≤ 2 * E * 1 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * E) fun x hx ↦ ?_).trans ?_
    · rw [uIoc_of_le htt] at hx
      exact hEd ▸ side_bound n hn (x := x) (c := H) hx.1.le hx.2
        (by rw [abs_of_nonneg hH0, hH]; gcongr; exact hx.2) (by rw [abs_of_nonneg hH0, hH])
    · gcongr; rw [abs_le]; constructor <;> linarith
  -- the extra pieces of `Re τ = t_n`
  have hE1 : ‖∫ y in (-H)..(-(lamB * tn Vcl n)), fM n (tn Vcl n + y * I)‖ ≤ 2 * E * 4 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * E) fun y hy ↦ ?_).trans ?_
    · rw [uIoc_of_le (by linarith)] at hy
      have hy0 : y < 0 := by nlinarith [hy.2, ht]
      exact hEd ▸ side_bound n hn le_rfl htt (by rw [abs_of_neg hy0]; linarith [hy.2])
        (by rw [abs_of_neg hy0, ← hH]; linarith [hy.1])
    · gcongr; rw [abs_le]; constructor <;> nlinarith
  have hE2 : ‖∫ y in (lamB * tn Vcl n)..H, fM n (tn Vcl n + y * I)‖ ≤ 2 * E * 4 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * E) fun y hy ↦ ?_).trans ?_
    · rw [uIoc_of_le hlt] at hy
      have hy0 : 0 < y := by nlinarith [hy.1, ht]
      exact hEd ▸ side_bound n hn le_rfl htt (by rw [abs_of_pos hy0]; linarith [hy.1])
        (by rw [abs_of_pos hy0, ← hH]; linarith [hy.2])
    · gcongr; rw [abs_le]; constructor <;> nlinarith
  have h4 : ∀ a b c d : ℂ, ‖a - b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d ↦ by
    have := norm_sub_le (a - b - c) d
    have := norm_sub_le (a - b) c
    have := norm_sub_le a b
    linarith
  refine (h4 _ _ _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht₁]
  have h1 := norm_add_le (∫ σ in (-lamB)..(-1), fM n ((t1 n : ℂ) * (1 + σ * I)))
    (∫ σ in (1 : ℝ)..lamB, fM n ((t1 n : ℂ) * (1 + σ * I)))
  have h2 := norm_sub_le (∫ x in (tn Vcl n)..(t1 n), fM n (x + (-H) * I))
    (∫ x in (tn Vcl n)..(t1 n), fM n (x + H * I))
  have h3 : t1 n * ‖(∫ σ in (-lamB)..(-1), fM n ((t1 n : ℂ) * (1 + σ * I))) +
      ∫ σ in (1 : ℝ)..lamB, fM n ((t1 n : ℂ) * (1 + σ * I))‖ ≤ 8 * K * ((n : ℝ) ^ 2 * E) := by
    have hKE : 0 ≤ K * n * E := by positivity
    have : (n : ℝ) * E ≤ (n : ℝ) ^ 2 * E := by gcongr; nlinarith
    calc _ ≤ t1 n * (K * n * E * 4 + K * n * E * 4) := by
          gcongr; exact h1.trans (add_le_add hL1 hL2)
      _ ≤ 1 * (K * n * E * 4 + K * n * E * 4) := by gcongr; linarith
      _ ≤ 8 * K * ((n : ℝ) ^ 2 * E) := by nlinarith
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hE2' : E ≤ (n : ℝ) ^ 2 * E := le_mul_of_one_le_left hE hn2
  rw [← hEd]
  linarith [h2.trans (add_le_add hB hT)]

/-- **Theorem 196** of v189.

[formalises: v189 Theorem 196]

Scope: `M*(n) = e^{π√(n/5)}/(2√5·n^{3/4}) + O(n^{−5/4}e^{π√(n/5)})`, i.e.
`M*(n) = e^{π√(n/5)}/(2√5·n^{3/4})·(1 + O(n^{−1/2}))`, for the `M*` of Theorem 195 (`V = Vcl`,
`λ = √15`). The contour is moved from `Re τ = t_n` to `Re τ = t₁ = π/(20n)^{1/2}` by Cauchy's
theorem on the rectangle `[t_n, t₁] × [−λt₁, λt₁]` instead of along two rays; the horizontal
sides and the extra pieces `λt_n ≤ |Im τ| ≤ λt₁` of `Re τ = t_n` are bounded by Lemma P186 (c),
`1 ≤ |σ| ≤ λ` on `Re τ = t₁` by Lemma P189 (d), and `|σ| ≤ 1` by Lemma P189 (c) and Lemma P188.
The constants are not explicit; the statement holds for `n ≥ N`. -/
theorem theorem196 : ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
    ‖Mstar Vcl n - (M0 n : ℂ)‖ ≤ C * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (π * √((n : ℝ) / 5)) := by
  obtain ⟨K, hK0, hK⟩ := pieces_bound
  obtain ⟨Cc, hCc0, hCc⟩ := central_bound
  obtain ⟨Ca, hCa0, hCa⟩ := absorb
  refine ⟨K * Ca + Cc, 1e60, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by linarith
  rw [decomp n hn _ rfl, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) norm_two_pi_inv_le).trans
    ((norm_add_le _ _).trans ?_)
  have h1 := hK n hn _ rfl
  have h2 := hCc n hn
  have hA := hCa n (by linarith)
  have hfin : K * ((n : ℝ) ^ 2 * Real.exp (1.391 * √(n : ℝ))) ≤
      K * (Ca * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (π * √((n : ℝ) / 5))) := by gcongr
  nlinarith

end MockTheta.V210
