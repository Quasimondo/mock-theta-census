module

public import MockTheta.N77ECore
import Mathlib.Tactic

/-!
# v225 Lemma P285 (e): the seven inequalities in `σ`

For `0.35 ≤ σ ≤ 20`, `φ = arctan σ`, `γ = γ(σ)` (`n76_ss_gam`), `f = n71_fi`,
`x_♭ = −1.47`, `p = n76_kk_p`, `ρ* = |f(p)|`, `θ* = arg f(p)` (`n76_ss_th`). Each inequality is
reduced by `n77_e_ok_spec` to polynomial checks in `σ`; `f(x_♭)`, `f(p)` are the balls of Lemma
P285 (b) (`n76_kk_fxb`, `n76_kk_fp`), the constants `cos 59.7°`, `sin 59.7°`, `cos 66°`,
`sin 66°` come from balls for `e^{iπr}` (`n71_c3_cos_of_check`), and (e5) is `n77_e_e5`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Ball QSeries.Ball.CBall MockTheta.N71 MockTheta.N76

lemma n77_e_S : (S : ℝ) = 18446744073709551616 := by norm_num [S]

/-- `cos(α − φ) = (cos α + σ sin α)/m`. -/
lemma n77_e_cos_sub (α σ : ℝ) : Real.cos (α - Real.arctan σ) =
    (Real.cos α + Real.sin α * σ) / √(1 + σ ^ 2) := by
  rw [Real.cos_sub, Real.cos_arctan, Real.sin_arctan]; ring

/-- `‖w‖·cos(arg w − φ) = Re(e^{−iφ}w)`. -/
lemma n77_e_norm_cos (σ : ℝ) (w : ℂ) :
    ‖w‖ * Real.cos (arg w - Real.arctan σ) = n76_ss_rot σ w := by
  rw [n76_ss_rot_eq, n77_e_cos_sub, ← Complex.norm_mul_cos_arg, ← Complex.norm_mul_sin_arg]
  ring

/-- **(e1)** `Re(e^{−iφ}f(x_♭)) ≥ γ + 0.03`. -/
theorem n77_e_e1 {σ : ℝ} (h0 : 0.35 ≤ σ) (h1 : σ ≤ 20) :
    n76_ss_gam σ + 0.03 ≤ n76_ss_rot σ (n71_fi (-1.47)) := by
  obtain ⟨x1, -, x3, -⟩ := n71_c_re_im_bounds n76_kk_fxb
  simp only at x1 x3
  rw [n77_e_S] at x1 x3
  norm_num at x1 x3
  have h := n77_e_ok_spec (A := 33586 / 100000) (B := 34140 / 100000) (c := 3 / 100) (n := 12)
    (by decide +kernel) h0 h1 (a := (n71_fi (-1.47)).re) (b := (n71_fi (-1.47)).im)
    (by push_cast; linarith) (by push_cast; linarith)
  rw [n76_ss_rot_eq, mul_comm σ]
  norm_num at h ⊢
  linarith

/-- **(e2)** `ρ*·cos(θ* − φ) ≥ γ + 0.06`. -/
theorem n77_e_e2 {σ : ℝ} (h0 : 0.35 ≤ σ) (h1 : σ ≤ 20) :
    n76_ss_gam σ + 0.06 ≤ ‖n71_fi n76_kk_p‖ * Real.cos (n76_ss_th - Real.arctan σ) := by
  obtain ⟨x1, -, x3, -⟩ := n71_c_re_im_bounds n76_kk_fp
  simp only at x1 x3
  rw [n77_e_S] at x1 x3
  norm_num at x1 x3
  have h := n77_e_ok_spec (A := 234999 / 1000000) (B := 407031 / 1000000) (c := 6 / 100)
    (n := 12) (by decide +kernel) h0 h1 (a := (n71_fi n76_kk_p).re) (b := (n71_fi n76_kk_p).im)
    (by push_cast; linarith) (by push_cast; linarith)
  rw [n76_ss_th, n77_e_norm_cos, n76_ss_rot_eq, mul_comm σ]
  norm_num at h ⊢
  linarith

/-! ### (e3) -/

lemma n77_e_cos597 : (504527 / 1000000 : ℝ) ≤ Real.cos (199 / 600 * π) := by
  have h := (n71_c3_cos_of_check (n := 199) (d := 600) (pl := 504527) (ql := 1000000) (ph := 1)
    (qh := 1) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)).1
  convert h using 2; push_cast; ring

lemma n77_e_sin597 : (863395 / 1000000 : ℝ) ≤ Real.sin (199 / 600 * π) := by
  have h := (n71_c3_cos_of_check (n := 101) (d := 600) (pl := 863395) (ql := 1000000) (ph := 1)
    (qh := 1) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)).1
  rw [← Real.cos_pi_div_two_sub]
  convert h using 2; push_cast; ring

lemma n77_e_cos66 : (406736 / 1000000 : ℝ) ≤ Real.cos (11 / 30 * π) := by
  have h := (n71_c3_cos_of_check (n := 11) (d := 30) (pl := 406736) (ql := 1000000) (ph := 1)
    (qh := 1) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)).1
  convert h using 2; push_cast; ring

lemma n77_e_sin66 : (913545 / 1000000 : ℝ) ≤ Real.sin (11 / 30 * π) := by
  have h := (n71_c3_cos_of_check (n := 2) (d := 15) (pl := 913545) (ql := 1000000) (ph := 1)
    (qh := 1) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)).1
  rw [← Real.cos_pi_div_two_sub]
  convert h using 2; push_cast; ring

/-- **(e3)** `0.468·min(cos(59.7° − φ), cos(66.0° − φ)) ≥ γ + 0.06`. -/
theorem n77_e_e3 {σ : ℝ} (h0 : 0.35 ≤ σ) (h1 : σ ≤ 20) :
    n76_ss_gam σ + 0.06 ≤ 0.468 * min (Real.cos (199 / 600 * π - Real.arctan σ))
      (Real.cos (11 / 30 * π - Real.arctan σ)) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 0.468), le_min_iff, n77_e_cos_sub,
    n77_e_cos_sub]
  constructor
  · have h := n77_e_ok_spec (A := 468 / 1000 * (504527 / 1000000))
      (B := 468 / 1000 * (863395 / 1000000)) (c := 6 / 100) (n := 12) (by decide +kernel) h0 h1
      (a := 0.468 * Real.cos (199 / 600 * π)) (b := 0.468 * Real.sin (199 / 600 * π))
      (by push_cast; linarith [n77_e_cos597]) (by push_cast; linarith [n77_e_sin597])
    norm_num at h ⊢
    rw [mul_div_assoc']; convert h using 2; ring
  · have h := n77_e_ok_spec (A := 468 / 1000 * (406736 / 1000000))
      (B := 468 / 1000 * (913545 / 1000000)) (c := 6 / 100) (n := 12) (by decide +kernel) h0 h1
      (a := 0.468 * Real.cos (11 / 30 * π)) (b := 0.468 * Real.sin (11 / 30 * π))
      (by push_cast; linarith [n77_e_cos66]) (by push_cast; linarith [n77_e_sin66])
    norm_num at h ⊢
    rw [mul_div_assoc']; convert h using 2; ring

/-! ### (e4), (e6), (e7) -/

/-- **(e4)** `(π²/3)·cos φ ≥ γ + 0.09`. -/
theorem n77_e_e4 {σ : ℝ} (h0 : 0.35 ≤ σ) (h1 : σ ≤ 20) :
    n76_ss_gam σ + 0.09 ≤ π ^ 2 / 3 * Real.cos (Real.arctan σ) := by
  have hp := Real.pi_gt_d6
  have h := n77_e_ok_spec (A := 3141592 / 1000000 * (3141592 / 1000000) / 3) (B := 0)
    (c := 9 / 100) (n := 12) (by decide +kernel) h0 h1 (a := π ^ 2 / 3) (b := 0)
    (by push_cast; nlinarith) (by norm_num)
  rw [Real.cos_arctan]
  norm_num at h ⊢
  rw [← div_eq_mul_inv]; linarith

/-- **(e6)** `0.411·cos φ + (V/2)·sin φ ≥ γ + 0.2`. -/
theorem n77_e_e6 {σ : ℝ} (h0 : 0.35 ≤ σ) (h1 : σ ≤ 20) :
    n76_ss_gam σ + 0.2 ≤ 0.411 * Real.cos (Real.arctan σ) +
      V210.Vcl / 2 * Real.sin (Real.arctan σ) := by
  obtain ⟨v1, -⟩ := n76_ss_V
  have h := n77_e_ok_spec (A := 411 / 1000) (B := 50747 / 100000) (c := 2 / 10) (n := 12)
    (by decide +kernel) h0 h1 (a := 0.411) (b := V210.Vcl / 2) (by norm_num)
    (by push_cast; linarith)
  rw [Real.cos_arctan, Real.sin_arctan]
  norm_num at h ⊢
  convert h using 1; ring

/-- **(e7)** `6.5·cos φ ≥ γ + 0.3`. -/
theorem n77_e_e7 {σ : ℝ} (h0 : 0.35 ≤ σ) (h1 : σ ≤ 20) :
    n76_ss_gam σ + 0.3 ≤ 6.5 * Real.cos (Real.arctan σ) := by
  have h := n77_e_ok_spec (A := 65 / 10) (B := 0) (c := 3 / 10) (n := 12)
    (by decide +kernel) h0 h1 (a := 6.5) (b := 0) (by norm_num) (by norm_num)
  rw [Real.cos_arctan]
  norm_num at h ⊢
  rw [← div_eq_mul_inv]; linarith

/-- **Lemma P285 (e)** of v225: for `0.35 ≤ σ ≤ 20`, `φ = arctan σ`, `γ = γ(σ)`:
(e1) `Re(e^{−iφ}f(x_♭)) ≥ γ + 0.03`; (e2) `ρ*cos(θ* − φ) ≥ γ + 0.06`;
(e3) `0.468·min(cos(59.7° − φ), cos(66.0° − φ)) ≥ γ + 0.06`; (e4) `(π²/3)cos φ ≥ γ + 0.09`;
(e5) `Re(e^{−iφ}f(x)) + π·x̂·cos φ ≥ γ + 0.007` for real `x` with `x̂_♭ ≤ x̂ ≤ π/3`;
(e6) `0.411·cos φ + (V/2)·sin φ ≥ γ + 0.2`; (e7) `6.5·cos φ ≥ γ + 0.3`.

Scope: `x_♭ = −1.47`, `x̂ = x + π/2`, `ρ* = |f(p)|`, `θ* = arg f(p)` (`p = n76_kk_p`),
`γ = n76_ss_gam σ`; the checks are polynomial positivity in `σ`, not the grid of the text.

[formalises: v225 Lemma P285 (e)] -/
theorem n77_lemP285_e {σ : ℝ} (h0 : 0.35 ≤ σ) (h1 : σ ≤ 20) :
    n76_ss_gam σ + 0.03 ≤ n76_ss_rot σ (n71_fi (-1.47)) ∧
    n76_ss_gam σ + 0.06 ≤ ‖n71_fi n76_kk_p‖ * Real.cos (n76_ss_th - Real.arctan σ) ∧
    n76_ss_gam σ + 0.06 ≤ 0.468 * min (Real.cos (199 / 600 * π - Real.arctan σ))
      (Real.cos (11 / 30 * π - Real.arctan σ)) ∧
    n76_ss_gam σ + 0.09 ≤ π ^ 2 / 3 * Real.cos (Real.arctan σ) ∧
    (∀ x : ℝ, -1.47 + π / 2 ≤ x + π / 2 → x + π / 2 ≤ π / 3 →
      n76_ss_gam σ + 0.007 ≤
        n76_ss_rot σ (n71_fi x) + π * (x + π / 2) * Real.cos (Real.arctan σ)) ∧
    n76_ss_gam σ + 0.2 ≤ 0.411 * Real.cos (Real.arctan σ) +
      V210.Vcl / 2 * Real.sin (Real.arctan σ) ∧
    n76_ss_gam σ + 0.3 ≤ 6.5 * Real.cos (Real.arctan σ) := by
  have hp := Real.pi_gt_d6
  refine ⟨n77_e_e1 h0 h1, n77_e_e2 h0 h1, n77_e_e3 h0 h1, n77_e_e4 h0 h1,
    fun x hx1 hx2 ↦ n77_e_e5 h0 h1 (by linarith) hx2, n77_e_e6 h0 h1, n77_e_e7 h0 h1⟩

end MockTheta.N77
