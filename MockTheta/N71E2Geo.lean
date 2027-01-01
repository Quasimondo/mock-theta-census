module

public import MockTheta.N71E2Piece
import Mathlib.Tactic

/-!
# Step 6 of the proof of Lemma P270 (v218): elementary facts

* `n71_e2_Gi_props`: for `u ∈ G_i`, `û = u + π/2` has `0.15 < Re û < 2.13`, `|Im û| < 1.1`, so
  `π·dist(û, 2πℤ) > 0.345` (`(û, s) ∈ Ω` for `|s| ≤ 0.345`) and `1 − e^{iû} ∈ ℂ ∖ (−∞, 0]`
  (`A(û)` holomorphic);
* `n71_e2_omega_eq`: `τ/|τ| = e^{iφ}`, `φ = arctan σ`, for `τ = t(1 + iσ)`, `t > 0`;
* `n71_e2_cpow_half`, `n71_e2_cpow_two_mul`: `(e^{iφ})^{1/2} = e^{iφ/2}` and
  `(2xe^{iφ})^{1/2} = (2x)^{1/2}e^{iφ/2}` (principal roots, `|φ| < π`, `x ≥ 0`).
-/

@[expose] public section

open Complex Set Metric

noncomputable section

namespace MockTheta.N71

lemma n71_e2_Gi_props {v : ℂ} (hv : v ∈ n71_Gi) :
    0.345 < Real.pi * infDist (v + Real.pi / 2) V210.S2pi ∧
      1 - cexp (I * (v + Real.pi / 2)) ∈ slitPlane := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  set w : ℂ := v + Real.pi / 2 with hw
  have hre : w.re = v.re + Real.pi / 2 := by simp [w]
  have him : w.im = v.im := by simp [w]
  have hn2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hwp : ‖w‖ ≤ Real.pi := by
    have : ‖w‖ ^ 2 ≤ 9 := by rw [hn2, hre, him]; nlinarith
    nlinarith [norm_nonneg w]
  refine ⟨?_, ?_⟩
  · rw [V210.infDist_S2pi hwp]
    have : w.re ≤ ‖w‖ := Complex.re_le_norm w
    nlinarith
  · refine mem_slitPlane_iff.2 (Or.inr ?_)
    rw [sub_im, one_im, zero_sub, neg_ne_zero, Complex.exp_im]
    have hs : 0 < Real.sin (I * w).im := by
      refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_ <;> simp [hre] <;> linarith
    exact (mul_pos (Real.exp_pos _) hs).ne'

lemma n71_e2_omega_eq {t : ℝ} (ht : 0 < t) (σ : ℝ) :
    n71_tau t σ / (‖n71_tau t σ‖ : ℂ) = cexp ((Real.arctan σ : ℂ) * I) := by
  have hm : ‖(1 : ℂ) + σ * I‖ = √(1 + σ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring
  have hs : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [n71_e_norm_tau ht, hm, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan,
    Real.sin_arctan, n71_tau]
  have hs' : ((√(1 + σ ^ 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  push_cast
  field_simp

lemma n71_e2_eps_sq (φ : ℝ) :
    cexp (((φ / 2 : ℝ) : ℂ) * I) ^ 2 = cexp ((φ : ℂ) * I) := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n71_e2_cpow_half {φ : ℝ} (h1 : -Real.pi < φ) (h2 : φ ≤ Real.pi) :
    cexp ((φ : ℂ) * I) ^ (1 / 2 : ℂ) = cexp (((φ / 2 : ℝ) : ℂ) * I) := by
  rw [cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp (by simpa using h1)
    (by simpa using h2)]
  congr 1; push_cast; ring

lemma n71_e2_cpow_two_mul {ω ε : ℂ} (hω : ω ≠ 0) (hε : ω ^ (1 / 2 : ℂ) = ε) {x : ℝ}
    (hx : 0 ≤ x) : (2 * ((x : ℂ) * ω)) ^ (1 / 2 : ℂ) = ((√(2 * x) : ℝ) : ℂ) * ε := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp
  · have e : 2 * ((x : ℂ) * ω) = ω * ((2 * x : ℝ) : ℂ) := by push_cast; ring
    rw [e, n71_e_mul_ofReal_cpow hω (by positivity), hε,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    ring

end MockTheta.N71
