module

public import MockTheta.N58QShift
public import QSeries.Analytic.PeriodicLaurent
import Mathlib.Tactic

/-!
# Proposition U of v31: the kernel integral below the axis is fixed by its two difference
equations

* `n58_norm_qOf_gt`: `|e(x)| > 1` for `Im x < 0`;
* `n58_periodic_zero`: an entire `y` of period `1` with `L·y = 0` vanishes (Lemma U0 of v31 on
  the Laurent expansion in `z = e^{2πia}`);
* `n58_propU`: **Proposition U** of v31.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N58

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N33 MockTheta.N54 QSeries.Modular
  QSeries.Analytic

lemma n58_norm_qOf_gt {x : ℂ} (hx : x.im < 0) : 1 < ‖qOf x‖ := by
  rw [qOf, Complex.norm_exp]
  have : (2 * π * I * x).re = -(2 * π * x.im) := by simp
  rw [this, Real.one_lt_exp_iff]
  have := Real.pi_pos
  nlinarith

/-- An entire function `d` of period `1` with `d(a) − zq·d(a + x) − zq²·d(a + 2x) = 0`,
`|q| > 1`, vanishes. -/
theorem n58_periodic_zero {x : ℂ} (hx : x.im < 0) {d : ℂ → ℂ} (hd : Differentiable ℂ d)
    (hper : ∀ a, d (a + 1) = d a)
    (hL : ∀ a, d a - cexp (2 * π * I * a) * qOf x * d (a + x) -
      cexp (2 * π * I * a) * qOf x ^ 2 * d (a + 2 * x) = 0) (a : ℂ) : d a = 0 := by
  have hq := n58_norm_qOf_gt hx
  have hq0 : 0 < ‖qOf x‖ := by linarith
  set c := fun n : ℤ ↦ periodicFourierCoeff 1 d n with hc
  have hS := periodicLaurent_hasSum hd hper
  have hval : ∀ w : ℂ, n54_f_L c (cexp (2 * π * I * w)) = d w := fun w ↦ (hS w).tsum_eq
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → ∃ w : ℂ, z = cexp (2 * π * I * w) := by
    intro z hz
    refine ⟨((arg z / (2 * π) : ℝ) : ℂ), ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, ofReal_one, one_mul] at h
    calc z = cexp (arg z * I) := h.symm
      _ = _ := by congr 1; push_cast; field_simp
  obtain ⟨-, hz⟩ := n54_f_lemmaU0 (c := 0) hq one_pos
    (by simpa using periodicLaurent_summable hd hper one_pos)
    (by simpa using periodicLaurent_summable hd hper hq0)
    (by simpa using periodicLaurent_summable hd hper (pow_pos hq0 2))
    (fun z hz ↦ by
      obtain ⟨w, rfl⟩ := hcirc z hz
      rw [hval, show n54_f_L c (cexp (2 * π * I * w) * qOf x) = d (w + x) by
        rw [← n58_z_shift, hval], show n54_f_L c (cexp (2 * π * I * w) * qOf x ^ 2) =
          d (w + 2 * x) by rw [← n58_z_shift2, hval]]
      exact hL w)
  have := hS a
  simp only [hz, zero_mul] at this
  exact this.unique hasSum_zero

/-- **Proposition U** of v31. Let `Im x < 0`. If `y` is an entire function of `a` with
`y(a) − zq·y(a + x) − zq²·y(a + 2x) = 1` and `y(a) − y(a + 1) = 𝒾₀(a)`, then `y = 𝒥(·; x)`.

Scope: `z = e^{2πia}`, `q = e(x)`; `𝒥`, `𝒾₀` are `n33_cJ x`, `n33_i0 x` (Proposition E of v30:
the state integrals continued to `ℂ \ (−∞, 0]`); "entire" is `Differentiable ℂ y`. That `𝒥`
satisfies both equations is Proposition Q (i) (`n58_propQ_i`); the Laurent expansion of the
entire `1`-periodic difference is `periodicLaurent_hasSum`.
[formalises: v31 Proposition U] -/
theorem n58_propU {x : ℂ} (hx : x.im < 0) {y : ℂ → ℂ} (hy : Differentiable ℂ y)
    (hL : ∀ a, y a - cexp (2 * π * I * a) * qOf x * y (a + x) -
      cexp (2 * π * I * a) * qOf x ^ 2 * y (a + 2 * x) = 1)
    (h1 : ∀ a, y a - y (a + 1) = n33_i0 x a) (a : ℂ) : y a = n33_cJ x a := by
  have hxs : x ∈ slitPlane := Or.inr hx.ne
  have hJ : Differentiable ℂ fun a ↦ n33_cJ x a := by
    have h : DifferentiableOn ℂ (fun a ↦ n33_S x a 0 1) univ :=
      (n33_S_holo 0 1).comp (f := fun a : ℂ ↦ (a, x)) (by fun_prop)
        (fun _ _ ↦ ⟨mem_univ _, hxs⟩)
    convert differentiableOn_univ.1 h using 1
    funext a; simp [n33_S]
  have hz := n58_periodic_zero hx (d := fun a ↦ y a - n33_cJ x a) (hy.sub hJ)
    (fun a ↦ by
      have h2 := (n58_propQ_i hxs a).2.2.1
      have h3 := h1 a
      linear_combination h2 - h3)
    (fun a ↦ by
      have h2 := (n58_propQ_i hxs a).1.1
      have h3 := hL a
      linear_combination h3 - h2) a
  simpa [sub_eq_zero] using hz

end MockTheta.N58
