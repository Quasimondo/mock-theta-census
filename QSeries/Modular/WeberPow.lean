module

public import QSeries.Modular.WeberEllipticZero
public import QSeries.Analytic.DiscLog
import Mathlib.Tactic

/-!
# Real powers of Weber's `𝔣`

For real `a`, `𝔣^a = R^{−a/24}·(−R; R²)^a_∞` with the branch of the power that is `1` at
`R = e^{πiu} = 0` (`weberFpow`): `(−R; R²)^a_∞ = exp(a·Λ(R))` with `Λ` the holomorphic logarithm
of `(−R; R²)_∞` on the unit disc, `Λ(0) = 0` (`weberLog`). We prove

* `weberFpow_intCast`: for `a = m ∈ ℤ` this is `𝔣^m`;
* `norm_weberFpow`: `|𝔣^a| = |𝔣|^a`;
* `weberFpow_neg_inv`: `𝔣^a(−1/u) = 𝔣^a(u)` (the quotient has modulus `1`, so it is constant,
  and it is `1` at `u = i`);
* `differentiableAt_weberFpow`, `weberFpow_ne_zero`, and `norm_weberFpow_cusp_one`:
  `|𝔣^a(1 − 1/w)| = |𝔣₂(w)|^a`.
-/

@[expose] public section

open Complex Filter Topology Set Metric
open scoped Real QTheory UpperHalfPlane

noncomputable section

namespace QSeries.Modular

open QSeries.Analytic QSeries.AppellLerch

/-- `(−r; r²)_∞`. -/
def weberP (r : ℂ) : ℂ := qPochhammerInf (-r) (r ^ 2)

lemma differentiableOn_weberP : DifferentiableOn ℂ weberP (ball 0 1) := fun r hr ↦
  (differentiableAt_qPochhammerInf_neg_sq (by simpa using hr)).differentiableWithinAt

lemma weberP_ne_zero {r : ℂ} (hr : r ∈ ball (0 : ℂ) 1) : weberP r ≠ 0 :=
  qPochhammerInf_neg_sq_ne_zero (by simpa using hr)

lemma weberP_zero : weberP 0 = 1 := by
  rw [weberP, neg_zero, zero_pow two_ne_zero]; exact qPochhammerInf_zero_eq_one (by simp)

lemma exists_weberLog : ∃ Λ : ℂ → ℂ, Λ 0 = 0 ∧ DifferentiableOn ℂ Λ (ball 0 1) ∧
    ∀ z ∈ ball (0 : ℂ) 1, cexp (Λ z) = weberP z :=
  exists_log_of_ne_zero differentiableOn_weberP (fun _ hz ↦ weberP_ne_zero hz) weberP_zero one_pos

/-- The holomorphic logarithm of `(−r; r²)_∞` on the unit disc, `0` at `r = 0`. -/
def weberLog : ℂ → ℂ := Classical.choose exists_weberLog

lemma weberLog_zero : weberLog 0 = 0 := (Classical.choose_spec exists_weberLog).1

lemma differentiableOn_weberLog : DifferentiableOn ℂ weberLog (ball 0 1) :=
  (Classical.choose_spec exists_weberLog).2.1

lemma exp_weberLog {r : ℂ} (hr : r ∈ ball (0 : ℂ) 1) : cexp (weberLog r) = weberP r :=
  (Classical.choose_spec exists_weberLog).2.2 r hr

/-- `𝔣^a = R^{−a/24}·exp(a·Λ(R))`, `R = e^{πiu}`. -/
def weberFpow (a : ℝ) (u : ℂ) : ℂ :=
  cexp (-(π * I * a * u) / 24) * cexp (a * weberLog (cexp (π * I * u)))

lemma cexp_pi_mem_ball {u : ℂ} (hu : 0 < u.im) : cexp (π * I * u) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_exp]
  have : (π * I * u).re = -(π * u.im) := by simp
  rw [this, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]

lemma weberF_eq_weberP (u : ℂ) :
    weberF u = cexp (-(π * I * u) / 24) * weberP (cexp (π * I * u)) := by
  rw [weberF, weberP]
  have h1 : qOf (-u / 48) = cexp (-(π * I * u) / 24) := by rw [qOf]; congr 1; ring
  have h2 : qOf (u / 2) = cexp (π * I * u) := by rw [qOf]; congr 1; ring
  rw [h1, ← qOf_half_sq (u := u), h2]

/-- For integer exponents, `weberFpow m = 𝔣^m`. -/
theorem weberFpow_intCast (m : ℤ) {u : ℂ} (hu : 0 < u.im) : weberFpow m u = weberF u ^ m := by
  rw [weberFpow, weberF_eq_weberP, mul_zpow, ← exp_weberLog (cexp_pi_mem_ball hu),
    ← Complex.exp_int_mul, ← Complex.exp_int_mul]
  push_cast
  congr 2; ring

lemma weberFpow_ne_zero (a : ℝ) (u : ℂ) : weberFpow a u ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- `|𝔣^a| = |𝔣|^a`. -/
theorem norm_weberFpow (a : ℝ) {u : ℂ} (hu : 0 < u.im) :
    ‖weberFpow a u‖ = ‖weberF u‖ ^ a := by
  rw [weberF_eq_weberP, ← exp_weberLog (cexp_pi_mem_ball hu), ← Complex.exp_add, weberFpow,
    ← Complex.exp_add, Complex.norm_exp, Complex.norm_exp, ← Real.exp_mul]
  congr 1
  simp only [add_re, mul_re, neg_re, div_re, ofReal_re, ofReal_im, I_re, I_im, neg_im,
    mul_im]
  ring

lemma differentiableAt_weberFpow (a : ℝ) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (weberFpow a) u := by
  have hL : DifferentiableAt ℂ (fun u : ℂ ↦ weberLog (cexp (π * I * u))) u :=
    (differentiableOn_weberLog.differentiableAt (isOpen_ball.mem_nhds (cexp_pi_mem_ball hu))).comp
      u (by fun_prop)
  unfold weberFpow
  exact (by fun_prop : DifferentiableAt ℂ (fun u : ℂ ↦ cexp (-(π * I * a * u) / 24)) u).mul
    ((differentiableAt_const _).mul hL).cexp

/-- `𝔣^a(−1/u) = 𝔣^a(u)`. -/
theorem weberFpow_neg_inv (a : ℝ) {u : ℂ} (hu : 0 < u.im) :
    weberFpow a (-1 / u) = weberFpow a u := by
  set ρ : ℂ → ℂ := fun u ↦ weberFpow a (-1 / u) / weberFpow a u
  have hd : DifferentiableOn ℂ ρ {u : ℂ | 0 < u.im} := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ by
      have hz' : 0 < z.im := hz
      rw [h, Complex.zero_im] at hz'; exact lt_irrefl _ hz'
    refine (DifferentiableAt.div ?_ (differentiableAt_weberFpow a hz)
      (weberFpow_ne_zero a z)).differentiableWithinAt
    exact (differentiableAt_weberFpow a (im_neg_inv_pos hz)).comp z
      ((differentiableAt_const _).div differentiableAt_id hz0)
  have hn : ∀ z : ℂ, 0 < z.im → ‖ρ z‖ = 1 := fun z hz ↦ by
    simp only [ρ, norm_div, norm_weberFpow a hz, norm_weberFpow a (im_neg_inv_pos hz),
      weberF_neg_inv hz]
    exact div_self (Real.rpow_pos_of_pos (norm_pos_iff.2 (weberF_ne_zero hz)) a).ne'
  have hI : (0 : ℝ) < I.im := by simp
  have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm isPreconnected_upperHalfPlaneSet
    isOpen_upperHalfPlaneSet hd (c := I) hI (fun z (hz : 0 < z.im) ↦ by
      simp only [mem_ofPred_eq, Function.comp_apply]; rw [hn z hz, hn I hI])
  have h1 := hc hu
  have hρI : ρ I = 1 := by
    simp only [ρ, show -1 / I = I by rw [div_I]; simp]
    exact div_self (weberFpow_ne_zero a I)
  simp only [Function.const_apply, hρI, ρ] at h1
  exact (div_eq_one_iff_eq (weberFpow_ne_zero a u)).1 h1

/-- `|𝔣^a(1 − 1/w)| = |𝔣₂(w)|^a`. -/
theorem norm_weberFpow_cusp_one (a : ℝ) {w : ℂ} (hw : 0 < w.im) :
    ‖weberFpow a (1 - 1 / w)‖ = ‖weberF2 w‖ ^ a := by
  have hu : 0 < (1 - 1 / w).im := by
    rw [show 1 - 1 / w = -1 / w + 1 by ring, Complex.add_im, Complex.one_im, add_zero]
    exact im_neg_inv_pos hw
  rw [norm_weberFpow a hu, weberF_cusp_one hw, norm_mul, Complex.norm_exp]
  simp

end QSeries.Modular
