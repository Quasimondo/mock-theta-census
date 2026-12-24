module

public import MockTheta.N51T10Pre
import Mathlib.Tactic

/-!
# The main term of Theorem 15 of v23 (branches)

For `0 < a < 1` and `W` the root of `W² + W = e^{−2πia}` with `Im W > 0`, `w₀ = Log W`,
`V(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)`, `V″(w₀) = −(1 + 2W)/(1 + W)`, real `x > 0`,
`t = −2πix`:

* `n51_arg_sum`: `arg W + arg(1 + W) = 2π(1 − a)`;
* `n51_main15_eq`: `−i·P·e^{−πia}·M₁₃ = Main·e^{t/6}`, where
  `M₁₃ = (1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}` is the leading term of `I((a − 1)/b)`
  (Theorem 13 of v22) and `Main = (1 + W)·W^{1/2}·(π/(t(1 + 2W)))^{1/2}·e^{(V(w₀) + π²/12)/t}`
  (`W^{1/2} = e^{w₀/2}`, principal roots) is the main term of Theorem 15 of v23.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N51

open MockTheta.N33 MockTheta.N29 QSeries.Modular

/-- `V(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)` (growing integral of the z-family). -/
def n51_V13 (a : ℝ) (w : ℂ) : ℂ :=
  -(w ^ 2 / 2) - 2 * π * I * (a - 1) * w + MockTheta.V189.Li2c (-cexp w)

/-- `M₁₃ = (1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}`, `V″(w₀) = −(1 + 2W)/(1 + W)`. -/
def n51_M13 (a : ℝ) (W : ℂ) (x : ℝ) : ℂ :=
  1 / (2 * π * (Real.sqrt x : ℂ)) * (-I) *
    (2 * π * n51_t x / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
    cexp (n51_V13 a (Complex.log W) / n51_t x)

/-- `Main = (1 + W)·e^{w₀/2}·(π/(t(1 + 2W)))^{1/2}·e^{(V(w₀) + π²/12)/t}`. -/
def n51_Main15 (a : ℝ) (W : ℂ) (x : ℝ) : ℂ :=
  (1 + W) * cexp (Complex.log W / 2) * (π / (n51_t x * (1 + 2 * W))) ^ (1 / 2 : ℂ) *
    cexp ((n51_V13 a (Complex.log W) + π ^ 2 / 12) / n51_t x)

lemma n51_im_pos_arg {z : ℂ} (hz : 0 < z.im) : 0 < arg z ∧ arg z < π := by
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le) fun h ↦ ?_
    have := (Complex.arg_eq_zero_iff.1 h.symm).2; linarith
  · rcases (Complex.arg_le_pi z).lt_or_eq with h | h
    · exact h
    · exfalso; rw [Complex.arg_eq_pi_iff] at h; linarith [h.2]

/-- `arg W + arg(1 + W) = 2π(1 − a)`. -/
theorem n51_arg_sum {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {W : ℂ}
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) :
    arg W + arg (1 + W) = 2 * π * (1 - a) := by
  have hpi := Real.pi_pos
  have hW0 : W ≠ 0 := fun h ↦ by rw [h] at hWi; simp at hWi
  have hW1 : 1 + W ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have h1i : 0 < (1 + W).im := by simp; exact hWi
  have e : cexp (Complex.log W + Complex.log (1 + W)) = cexp (-(2 * π * I * a)) := by
    rw [Complex.exp_add, Complex.exp_log hW0, Complex.exp_log hW1, ← hW]; ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.log_im, neg_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, zero_mul, add_zero, mul_one, intCast_re, intCast_im, re_ofNat,
    im_ofNat, zero_add] at him
  have e2 : (2 * (π : ℂ)).re = 2 * π := by simp
  rw [e2] at him
  obtain ⟨a1, a2⟩ := n51_im_pos_arg hWi
  obtain ⟨b1, b2⟩ := n51_im_pos_arg h1i
  have hk1 : k = 1 := by
    have hlo : (0 : ℝ) < -(2 * π * a) + k * (2 * π) := by nlinarith
    have hhi : -(2 * π * a) + k * (2 * π) < 2 * π := by nlinarith
    have h1 : (0 : ℝ) < k := by nlinarith
    have h2 : (k : ℝ) < 2 := by nlinarith
    have : (0 : ℤ) < k := by exact_mod_cast h1
    have : k < (2 : ℤ) := by exact_mod_cast h2
    omega
  rw [hk1] at him
  push_cast at him
  linarith

/-- Polar form: `z = e^{log|z| + i·arg z}`. -/
lemma n51_polar {z : ℂ} (hz : z ≠ 0) :
    z = cexp ((Real.log ‖z‖ : ℂ) + (arg z : ℂ) * I) := by
  conv_lhs => rw [← Complex.exp_log hz]
  rfl

/-- `(r·e^z)^{1/2} = √r·e^{z/2}` for `r > 0`, `−π < Im z ≤ π`. -/
lemma n51_sqrt_polar {r : ℝ} (hr : 0 < r) {z : ℂ} (h1 : -π < z.im) (h2 : z.im ≤ π) :
    ((r : ℂ) * cexp z) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * cexp (z / 2) := by
  have hne : (r : ℂ) * cexp z ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)
  rw [cpow_def_of_ne_zero hne, log_ofReal_mul hr (Complex.exp_ne_zero _), Complex.log_exp h1 h2]
  rw [show ((Real.log r : ℂ) + z) * (1 / 2) = ((Real.log r / 2 : ℝ) : ℂ) + z / 2 by
    push_cast; ring, Complex.exp_add, ← ofReal_exp]
  congr 2
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]; ring_nf

/-- `arg(1 + W) < arg(1 + 2W)` for `Im W > 0`. -/
lemma n51_arg_lt {W : ℂ} (hWi : 0 < W.im) : arg (1 + W) < arg (1 + 2 * W) := by
  have h1 : 0 < (1 + W).im := by simp; exact hWi
  have h2 : 0 < (1 + 2 * W).im := by simp; linarith
  have n1 : 1 + W ≠ 0 := fun h ↦ by rw [h] at h1; simp at h1
  have n2 : 1 + 2 * W ≠ 0 := fun h ↦ by rw [h] at h2; simp at h2
  obtain ⟨b1, b2⟩ := n51_im_pos_arg h1
  obtain ⟨g1, g2⟩ := n51_im_pos_arg h2
  by_contra hle
  push Not at hle
  have hs : Real.sin (arg (1 + 2 * W) - arg (1 + W)) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  have key : ((1 + 2 * W) * (starRingEnd ℂ) (1 + W)).im = W.im := by
    simp [mul_im]; ring
  have hp : ((1 + 2 * W) * (starRingEnd ℂ) (1 + W)).im =
      ‖1 + 2 * W‖ * ‖1 + W‖ * Real.sin (arg (1 + 2 * W) - arg (1 + W)) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (1 + 2 * W), ← norm_mul_exp_arg_mul_I (1 + W)]
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_ofReal]
    rw [show (‖1 + 2 * W‖ : ℂ) * cexp (arg (1 + 2 * W) * I) * ((‖1 + W‖ : ℂ) *
      cexp (arg (1 + W) * -I)) = ((‖1 + 2 * W‖ * ‖1 + W‖ : ℝ) : ℂ) *
      cexp (((arg (1 + 2 * W) - arg (1 + W) : ℝ) : ℂ) * I) by
        push_cast; rw [mul_mul_mul_comm, ← Complex.exp_add]; ring_nf]
    rw [im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hn : 0 ≤ ‖1 + 2 * W‖ * ‖1 + W‖ := by positivity
  have : ((1 + 2 * W) * (starRingEnd ℂ) (1 + W)).im ≤ 0 := by
    rw [hp]; exact mul_nonpos_of_nonneg_of_nonpos hn hs
  linarith

lemma n51_I_exp : I = cexp ((π / 2 : ℝ) * I) := by
  rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- Polar form of `2πt/(−v/u)` for `u = r₁e^{iβ}`, `v = r₂e^{iγ}`. -/
lemma n51_A_polar {x r1 r2 β γ : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) {u v : ℂ}
    (hu : u = r1 * cexp (β * I)) (hv : v = r2 * cexp (γ * I)) :
    2 * π * n51_t x / (-v / u) =
      ((4 * π ^ 2 * x * r1 / r2 : ℝ) : ℂ) * cexp ((π / 2 + β - γ : ℝ) * I) := by
  have hpi := Real.pi_pos
  have e : cexp ((π / 2 + β - γ : ℝ) * I) =
      cexp ((π / 2 : ℝ) * I) * cexp (β * I) / cexp (γ * I) := by
    rw [← Complex.exp_add, ← Complex.exp_sub]; push_cast; ring_nf
  rw [e, ← n51_I_exp, hu, hv, n51_t]
  have h1 : cexp (γ * I) ≠ 0 := Complex.exp_ne_zero _
  have h2 : cexp (β * I) ≠ 0 := Complex.exp_ne_zero _
  have h3 : (r1 : ℂ) ≠ 0 := by exact_mod_cast hr1.ne'
  have h4 : (r2 : ℂ) ≠ 0 := by exact_mod_cast hr2.ne'
  push_cast
  field_simp
  ring_nf

/-- Polar form of `π/(t·v)` for `v = r₂e^{iγ}`. -/
lemma n51_B_polar {x r2 γ : ℝ} (hr2 : 0 < r2) {v : ℂ}
    (hv : v = r2 * cexp (γ * I)) :
    π / (n51_t x * v) = ((1 / (2 * x * r2) : ℝ) : ℂ) * cexp ((π / 2 - γ : ℝ) * I) := by
  have hpi := Real.pi_pos
  have e : cexp ((π / 2 - γ : ℝ) * I) = cexp ((π / 2 : ℝ) * I) / cexp (γ * I) := by
    rw [← Complex.exp_sub]; push_cast; ring_nf
  rw [e, ← n51_I_exp, hv, n51_t]
  have h1 : cexp (γ * I) ≠ 0 := Complex.exp_ne_zero _
  have h4 : (r2 : ℂ) ≠ 0 := by exact_mod_cast hr2.ne'
  have hpi0 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  push_cast
  field_simp
  ring_nf
  rw [I_sq]; ring

/-- `−i·P·e^{−πia}·M₁₃ = Main·e^{t/6}` (the main term of Theorem 15 of v23). -/
theorem n51_main15_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {W : ℂ}
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) {x : ℝ} (hx : 0 < x) :
    -I * n33_P x * cexp (-(π * I * a)) * n51_M13 a W x =
      n51_Main15 a W x * cexp (n51_t x / 6) := by
  have hpi := Real.pi_pos
  have hW0 : W ≠ 0 := fun h ↦ by rw [h] at hWi; simp at hWi
  have h1i : 0 < (1 + W).im := by simp; exact hWi
  have h2i : 0 < (1 + 2 * W).im := by simp; linarith
  have n1 : 1 + W ≠ 0 := fun h ↦ by rw [h] at h1i; simp at h1i
  have n2 : 1 + 2 * W ≠ 0 := fun h ↦ by rw [h] at h2i; simp at h2i
  set α := arg W with hα
  set β := arg (1 + W) with hβ
  set γ := arg (1 + 2 * W) with hγ
  set ρ := ‖W‖ with hρ
  set r1 := ‖1 + W‖ with hr1
  set r2 := ‖1 + 2 * W‖ with hr2
  have hρ0 : 0 < ρ := norm_pos_iff.2 hW0
  have hr10 : 0 < r1 := norm_pos_iff.2 n1
  have hr20 : 0 < r2 := norm_pos_iff.2 n2
  have hρr : ρ * r1 = 1 := by
    rw [hρ, hr1, ← norm_mul, show W * (1 + W) = W ^ 2 + W by ring, hW,
      show -(2 * (π : ℂ) * I * a) = ((-(2 * π * a)) : ℝ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hsum := n51_arg_sum ha0 ha1 hW hWi
  obtain ⟨b1, b2⟩ := n51_im_pos_arg h1i
  obtain ⟨g1, g2⟩ := n51_im_pos_arg h2i
  have hbg := n51_arg_lt hWi
  have pu : 1 + W = r1 * cexp (β * I) := (norm_mul_exp_arg_mul_I _).symm
  have pv : 1 + 2 * W = r2 * cexp (γ * I) := (norm_mul_exp_arg_mul_I _).symm
  -- square roots
  have sA : (2 * π * n51_t x / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) =
      (Real.sqrt (4 * π ^ 2 * x * r1 / r2) : ℂ) * cexp (((π / 2 + β - γ : ℝ) * I) / 2) := by
    rw [n51_A_polar hr10 hr20 pu pv]
    apply n51_sqrt_polar (by positivity) <;> simp <;> linarith
  have sB : (π / (n51_t x * (1 + 2 * W))) ^ (1 / 2 : ℂ) =
      (Real.sqrt (1 / (2 * x * r2)) : ℂ) * cexp (((π / 2 - γ : ℝ) * I) / 2) := by
    rw [n51_B_polar hr20 pv]
    apply n51_sqrt_polar (by positivity) <;> simp <;> linarith
  have sW : cexp (Complex.log W / 2) = (Real.sqrt ρ : ℂ) * cexp ((α * I) / 2) := by
    have : Complex.log W = (Real.log ρ : ℂ) + α * I := rfl
    rw [this, add_div, Complex.exp_add, ← ofReal_ofNat, ← ofReal_div, ← ofReal_exp,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos hρ0]
    ring_nf
  -- real scalars
  have hs4 : Real.sqrt (4 * π ^ 2 * x * r1 / r2) =
      2 * π * Real.sqrt x * Real.sqrt r1 / Real.sqrt r2 := by
    rw [Real.sqrt_div' _ hr20.le, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Real.sqrt_sq hpi.le]
  have hs1 : Real.sqrt (1 / (2 * x * r2)) =
      1 / (Real.sqrt 2 * Real.sqrt x * Real.sqrt r2) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)]
  have hsρ : Real.sqrt ρ * Real.sqrt r1 = 1 := by
    rw [← Real.sqrt_mul hρ0.le, hρr, Real.sqrt_one]
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsr1 : 0 < Real.sqrt r1 := Real.sqrt_pos.2 hr10
  have hsr2 : 0 < Real.sqrt r2 := Real.sqrt_pos.2 hr20
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hsr1sq : Real.sqrt r1 * Real.sqrt r1 = r1 := Real.mul_self_sqrt hr10.le
  rw [n51_M13, n51_Main15, sA, sB, n33_P, n29_b_real hx, qOf, qOf, hs4, hs1, pu, sW]
  have hE : cexp ((n51_V13 a (Complex.log W) + π ^ 2 / 12) / n51_t x) =
      cexp (n51_V13 a (Complex.log W) / n51_t x) * cexp (π ^ 2 / 12 / n51_t x) := by
    rw [← Complex.exp_add]; ring_nf
  rw [hE]
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hαc : (α : ℂ) = 2 * π * (1 - a) - β := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast hsum
  have key : cexp (-(I * 2 * π * x / 6)) * cexp (I * 2 * π / (x * 48)) * cexp (-(I * π * a)) *
      cexp (I * (π + 2 * β - 2 * γ) / 2 ^ 2) * cexp (π * I) =
      cexp (I * β) * cexp (I * α / 2) * cexp (I * (π - 2 * γ) / 2 ^ 2) *
      cexp (π ^ 2 / (n51_t x * 12)) * cexp (n51_t x / 6) := by
    simp only [← Complex.exp_add]
    congr 1
    rw [n51_t, hαc]
    field_simp
    ring_nf
    simp only [I_sq]
    ring_nf
  have hm1 : cexp (π * I) = -1 := by rw [Complex.exp_mul_I]; simp [← ofReal_cos]
  have hc0 : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast hsx.ne'
  have hc1 : (Real.sqrt r1 : ℂ) ≠ 0 := by exact_mod_cast hsr1.ne'
  have hc2 : (Real.sqrt r2 : ℂ) ≠ 0 := by exact_mod_cast hsr2.ne'
  have hc3 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs2.ne'
  have hpi0 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hρc : (Real.sqrt ρ : ℂ) = 1 / Real.sqrt r1 := by
    rw [eq_div_iff hc1]; exact_mod_cast hsρ
  have hr1c : (r1 : ℂ) = Real.sqrt r1 * Real.sqrt r1 := by exact_mod_cast hsr1sq.symm
  rw [hρc, hr1c]
  rw [hm1] at key
  push_cast
  field_simp
  rw [I_sq]
  linear_combination key
end MockTheta.N51
