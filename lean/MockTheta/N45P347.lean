module

public import MockTheta.Clausen
public import MockTheta.N45P350
import Mathlib.Tactic

/-!
# v257 Lemma P347 (a), (b) and the root `Y₊` of (c)

The action of v257 §2: `S_θ(u) = −u² + iθu + ½[Li₂(−e^{−2u}) + π²/12]`, with `Li₂` the power
series `V210.Li2` (the principal dilogarithm on `|z| ≤ 1`, i.e. for `Re u ≥ 0`, which contains
the imaginary axis and the half-lines `r ≥ 0` of the lemma), and `ρ_v(r) = Re S_θ(r + iv)`.

* (a) `n45_P347_a`: `Re S_θ(±iv) = (3/2)v² ∓ θv` for `0 ≤ v ≤ π/2` (from `Re Li₂(e^{iφ}) =
  π²/6 − φ(2π − φ)/4`, `V189.Cc2_eq`);
* (b) `n45_P347_b`: for `r > 0`, `ρ_v′(r) = g_v(r) := −2r + ½·log(1 + 2e^{−2r}cos 2v + e^{−4r})`
  (independent of `θ`); `g_v′(r) = −2(1 + 3cx + 2x²)/(1 + 2cx + x²)` (`x = e^{−2r}`,
  `c = cos 2v`), which is `≤ −0.13` for `|v| ≤ 1.25`, `r ≥ 0`; and `g_v ≤ 0` on `r ≥ 0` for
  `|v| = π/3`;
* (c) the equation `Y₊² = e^{iθ}(Y₊ + 1)` and `|Y₊| ≥ 1` with equality only at `θ = π`
  (`N45P350.lean`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N45

open MockTheta.V189

/-- `S_θ(u) = −u² + iθu + ½[Li₂(−e^{−2u}) + π²/12]` (v257 §2), `Li₂` the power series. -/
def n45_S (θ : ℝ) (u : ℂ) : ℂ :=
  -u ^ 2 + I * θ * u + (V210.Li2 (-cexp (-2 * u)) + ((π ^ 2 / 12 : ℝ) : ℂ)) / 2

/-- `ρ_v(r) = Re S_θ(r + iv)`. -/
def n45_rho (θ v r : ℝ) : ℝ := (n45_S θ (r + v * I)).re

lemma n45_re_Li2_circle {φ : ℝ} (h0 : 0 ≤ φ) (h2 : φ ≤ 2 * π) :
    (V210.Li2 (cexp (φ * I))).re = π ^ 2 / 6 - φ * (2 * π - φ) / 4 := by
  rw [Li2_exp, add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, Cc2_eq h0 h2]; ring

/-- **(a)** `Re S_θ(±iv) = (3/2)v² ∓ θv` for `0 ≤ v ≤ π/2`. -/
theorem n45_P347_a (θ : ℝ) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ π / 2) :
    (n45_S θ (v * I)).re = 3 / 2 * v ^ 2 - θ * v ∧
    (n45_S θ (-(v * I))).re = 3 / 2 * v ^ 2 + θ * v := by
  have e1 : -cexp (-2 * (v * I)) = cexp (((π - 2 * v : ℝ) : ℂ) * I) := by
    rw [show ((π - 2 * v : ℝ) : ℂ) * I = -2 * (v * I) + π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have e2 : -cexp (-2 * -(v * I)) = cexp (((π + 2 * v : ℝ) : ℂ) * I) := by
    rw [show ((π + 2 * v : ℝ) : ℂ) * I = -2 * -(v * I) + π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have r1 := n45_re_Li2_circle (φ := π - 2 * v) (by linarith) (by linarith [Real.pi_pos])
  have r2 := n45_re_Li2_circle (φ := π + 2 * v) (by linarith [Real.pi_pos]) (by linarith)
  have hre : ∀ w : ℂ, ∀ L : ℂ, (-w ^ 2 + I * θ * w + (L + ((π ^ 2 / 12 : ℝ) : ℂ)) / 2).re =
      -(w.re ^ 2 - w.im ^ 2) - θ * w.im + (L.re + π ^ 2 / 12) / 2 := by
    intro w L; simp [pow_two]; ring
  constructor
  · rw [n45_S, e1, hre, r1]; simp; ring
  · rw [n45_S, e2, hre, r2]; simp; ring

/-- `g_v(r) = −2r + ½·log(1 + 2e^{−2r}cos 2v + e^{−4r})`. -/
def n45_g (v r : ℝ) : ℝ :=
  -2 * r + Real.log (1 + 2 * Real.exp (-2 * r) * Real.cos (2 * v) + Real.exp (-4 * r)) / 2

/-- `g_v′(r) = −2(1 + 3cx + 2x²)/(1 + 2cx + x²)`, `x = e^{−2r}`, `c = cos 2v`. -/
def n45_gd (v r : ℝ) : ℝ :=
  -2 * (1 + 3 * Real.cos (2 * v) * Real.exp (-2 * r) + 2 * Real.exp (-2 * r) ^ 2) /
    (1 + 2 * Real.exp (-2 * r) * Real.cos (2 * v) + Real.exp (-2 * r) ^ 2)

lemma n45_normSq_one_add_exp (r v : ℝ) :
    ‖1 + cexp (-2 * (r + v * I))‖ ^ 2 =
      1 + 2 * Real.exp (-2 * r) * Real.cos (2 * v) + Real.exp (-4 * r) := by
  rw [← Complex.normSq_eq_norm_sq, show -2 * ((r : ℂ) + v * I) =
    ((-2 * r : ℝ) : ℂ) + ((-(2 * v) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_add,
    Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.normSq_apply]
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, add_im, one_im, mul_im, I_re, I_im]
  have h4 : Real.exp (-4 * r) = Real.exp (-2 * r) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h4, Real.cos_neg, Real.sin_neg]
  have := Real.sin_sq_add_cos_sq (2 * v)
  linear_combination Real.exp (-2 * r) ^ 2 * this

/-- `ρ_v′(r) = g_v(r)` for `r > 0`. -/
theorem n45_hasDerivAt_rho (θ v : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (n45_rho θ v) (n45_g v r) r := by
  set u : ℂ := r + v * I
  set z : ℂ := -cexp (-2 * u)
  have hz : ‖z‖ < 1 := by
    rw [norm_neg, Complex.norm_exp]
    simp [u]; linarith
  have hz0 : z ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  -- complex derivative of `S_θ` at `u`
  have hdz : HasDerivAt (fun w : ℂ ↦ -cexp (-2 * w)) (2 * cexp (-2 * u)) u := by
    have h := ((hasDerivAt_id u).const_mul (-2 : ℂ)).cexp.neg
    simp only [id, mul_one] at h
    convert h using 1; ring
  have hLi := (hasDerivAt_Li2_series hz).comp u hdz
  have hS : HasDerivAt (n45_S θ) (-2 * u + I * θ + Complex.log (1 + cexp (-2 * u))) u := by
    have h1 : HasDerivAt (fun w : ℂ ↦ -w ^ 2 + I * θ * w) (-(2 * u) + I * θ) u := by
      have := ((hasDerivAt_pow 2 u).neg).add ((hasDerivAt_id u).const_mul (I * θ))
      convert this using 1
      · funext w; simp
      · simp
    have h2 := (hLi.add_const ((π ^ 2 / 12 : ℝ) : ℂ)).div_const 2
    convert h1.add h2 using 1
    · funext w; simp only [n45_S, Function.comp, Pi.add_apply]
    · rw [fL_eq hz0]
      simp only [z, sub_neg_eq_add]
      field_simp
  have h2 : HasDerivAt (fun w : ℂ ↦ n45_S θ (w + v * I))
      (-2 * u + I * θ + Complex.log (1 + cexp (-2 * u))) (r : ℂ) := by
    exact HasDerivAt.comp_add_const (r : ℂ) (v * I) hS
  have hre := h2.real_of_complex
  convert hre using 1
  · funext x; rfl
  have hn := n45_normSq_one_add_exp r v
  unfold n45_g
  rw [← hn, Real.log_pow, add_re, add_re, Complex.log_re]
  simp [u]

lemma n45_cos_two_v_ge {v : ℝ} (hv : |v| ≤ 1.25) : -0.81 ≤ Real.cos (2 * v) := by
  have hπ := Real.pi_gt_d2
  rw [show Real.cos (2 * v) = Real.cos (2 * |v|) by
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, show 2 * -v = -(2 * v) by ring, Real.cos_neg]]
  have h1 : Real.cos (2 * |v|) = -Real.cos (π - 2 * |v|) := by rw [Real.cos_pi_sub]; ring
  have h2 : Real.cos (π - 2 * |v|) ≤ Real.cos 0.64 :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [abs_nonneg v]) (by linarith)
  have h3 := Real.cos_bound (x := 0.64) (by rw [abs_le]; norm_num)
  rw [abs_le] at h3
  norm_num [abs_of_nonneg] at h3
  linarith [h3.2]

/-- **(b)** for `g_v`: `g_v′ = n45_gd` everywhere, `g_v′(r) ≤ −0.13` for `|v| ≤ 1.25`, `r ≥ 0`. -/
theorem n45_g_deriv {v : ℝ} (hv : |v| ≤ 1.25) (r : ℝ) :
    HasDerivAt (n45_g v) (n45_gd v r) r ∧ (0 ≤ r → n45_gd v r ≤ -0.13) := by
  have hc := n45_cos_two_v_ge hv
  have hc1 := Real.cos_le_one (2 * v)
  have hx0 : 0 < Real.exp (-2 * r) := Real.exp_pos _
  have h4 : Real.exp (-4 * r) = Real.exp (-2 * r) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have hD : 0 < 1 + 2 * Real.exp (-2 * r) * Real.cos (2 * v) + Real.exp (-2 * r) ^ 2 := by
    nlinarith [sq_nonneg (Real.exp (-2 * r) - 0.81)]
  constructor
  · have hxd : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * r)) (Real.exp (-2 * r) * (-2)) r := by
      have := ((hasDerivAt_id r).const_mul (-2 : ℝ)).exp
      simpa using this
    have hx4 : HasDerivAt (fun r : ℝ ↦ Real.exp (-4 * r)) (Real.exp (-4 * r) * (-4)) r := by
      have := ((hasDerivAt_id r).const_mul (-4 : ℝ)).exp
      simpa using this
    have hin := (((hxd.const_mul 2).mul_const (Real.cos (2 * v))).const_add 1).add hx4
    have hD' : 1 + 2 * Real.exp (-2 * r) * Real.cos (2 * v) + Real.exp (-4 * r) ≠ 0 := by
      rw [h4]; exact hD.ne'
    have := (((hasDerivAt_id r).const_mul (-2 : ℝ)).add ((hin.log hD').div_const 2))
    convert this using 1
    · funext y; simp [n45_g]
    unfold n45_gd
    simp only [Pi.add_apply, mul_one]
    rw [h4]
    have hD0 := hD.ne'
    rw [div_div, eq_comm, ← sub_eq_zero]
    have e : ∀ A B N D : ℝ, D ≠ 0 → -2 + A / (D * 2) - B / D = (-4 * D + A - 2 * B) / (2 * D) :=
      fun A B N D hD ↦ by field_simp; ring
    rw [e _ _ 0 _ hD0, div_eq_zero_iff]; left; ring
  · intro hr
    set c := Real.cos (2 * v)
    set x := Real.exp (-2 * r) with hx
    have hx1 : x ≤ 1 := by rw [hx, Real.exp_le_one_iff]; linarith
    unfold n45_gd
    rw [div_le_iff₀ hD]
    nlinarith [sq_nonneg (x - 0.6075), mul_nonneg hx0.le (by linarith : (0 : ℝ) ≤ c + 0.81)]

/-- **(b)** for `|v| = π/3`: `g_v(r) ≤ 0` for `r ≥ 0`. -/
theorem n45_g_third {v : ℝ} (hv : |v| = π / 3) {r : ℝ} (hr : 0 ≤ r) : n45_g v r ≤ 0 := by
  have hc : Real.cos (2 * v) = -1 / 2 := by
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h] at hv; rw [hv, show 2 * (π / 3) = π - π / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    · rw [abs_of_nonpos h] at hv
      rw [show v = -(π / 3) by linarith, show 2 * -(π / 3) = -(π - π / 3) by ring, Real.cos_neg,
        Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  set x := Real.exp (-2 * r) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 1 := by rw [hx, Real.exp_le_one_iff]; linarith
  have h4 : Real.exp (-4 * r) = x ^ 2 := by rw [hx, ← Real.exp_nat_mul]; ring_nf
  rw [n45_g, hc, h4]
  have : Real.log (1 + 2 * x * (-1 / 2) + x ^ 2) ≤ 0 :=
    Real.log_nonpos (by nlinarith) (by nlinarith)
  linarith

/-- **v257 Lemma P347**, parts (a), (b) and of (c) the root `Y₊`. Let `0 ≤ θ ≤ π`.
(a) `Re S_θ(±iv) = (3/2)v² ∓ θv` for `0 ≤ v ≤ π/2`. (b) For `|v| ≤ 1.25` and `r > 0`:
`ρ_v′(r) = −2r + ½·log(1 + 2e^{−2r}cos 2v + e^{−4r})`, which does not depend on `θ`, and
`ρ_v″(r) ≤ −0.13`; for `|v| = π/3`: `ρ_v′(r) ≤ 0`. (c) `Y₊² = e^{iθ}(Y₊ + 1)`, `|Y₊| ≥ 1` with
equality only for `θ = π`.

[formalises: v257 Lemma P347 (a, b, and of c the equation and the modulus of the root)]

Scope: `Li₂` in `S_θ` is the power series (`Re u ≥ 0`, which covers all points used); in (b)
`r > 0` (at `r = 0` the series is on its circle of convergence) and `ρ_v″` is the derivative of
the closed form `g_v` of `ρ_v′`; not formalised from (c): `θ/2 ≤ Arg Y₊ ≤ θ`, the bounds on
`v*`, `S_θ′(u₊) = 0`, `S_θ″(u₊)`, the maximum on the line; and (d). -/
theorem n45_lemmaP347 {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    (∀ v : ℝ, 0 ≤ v → v ≤ π / 2 → (n45_S θ (v * I)).re = 3 / 2 * v ^ 2 - θ * v ∧
      (n45_S θ (-(v * I))).re = 3 / 2 * v ^ 2 + θ * v) ∧
    (∀ v : ℝ, |v| ≤ 1.25 → ∀ r : ℝ, 0 < r →
      HasDerivAt (n45_rho θ v) (n45_g v r) r ∧ HasDerivAt (n45_g v) (n45_gd v r) r ∧
        n45_gd v r ≤ -0.13) ∧
    (∀ v : ℝ, |v| = π / 3 → ∀ r : ℝ, 0 < r →
      HasDerivAt (n45_rho θ v) (n45_g v r) r ∧ n45_g v r ≤ 0) ∧
    n45_Yp θ ^ 2 = cexp (θ * I) * (n45_Yp θ + 1) ∧ 1 ≤ ‖n45_Yp θ‖ ∧
    (‖n45_Yp θ‖ = 1 → θ = π) := by
  have hθ : |θ| ≤ π := abs_le.2 ⟨by linarith [Real.pi_pos], hπ⟩
  refine ⟨fun v h1 h2 ↦ n45_P347_a θ h1 h2, fun v hv r hr ↦ ?_, fun v hv r hr ↦ ?_,
    n45_Yp_sq θ, n45_one_le_norm_Yp θ hθ, n45_norm_Yp_eq_one h0 hπ⟩
  · obtain ⟨h1, h2⟩ := n45_g_deriv hv r
    exact ⟨n45_hasDerivAt_rho θ v hr, h1, h2 hr.le⟩
  · exact ⟨n45_hasDerivAt_rho θ v hr, n45_g_third hv hr.le⟩

end MockTheta.N45
