module

public import MockTheta.N71C3Core
public import MockTheta.N48FP245
import Mathlib.Tactic

/-!
# Lemma P269 (e) of v218: the five inequalities in `σ`

For `0.4 ≤ σ ≤ 8`, `φ = arctan σ`, `γ = γ(σ)` (`n71_gam`), `f = f_i` (`n71_fi`), `x̂ = x + π/2`:

* `n71_c3_e1`: `Re(e^{−iφ}Ξ) ≥ γ + 0.016` for `Re Ξ ≥ 0.27554`, `Im Ξ ≥ 0.25455` (applied to
  `Ξ = f(x_♭) = 0.2755454 + 0.2546537i`);
* `n71_c3_e2`: `Re(e^{−iφ}Ξ) ≥ γ + 0.04` for `Re Ξ ≥ 0.18749`, `Im Ξ ≥ 0.32475` (applied to
  `Ξ* = f(p) = 0.1875 + 0.3247595i`; this is `ρ*cos(θ* − φ) ≥ γ + 0.04`);
* `n71_c3_e3`: `0.37·min(cos(55° − φ), cos(68° − φ)) ≥ γ + 0.03`, and `n71_c3_e3_arg`:
  `Re(e^{−iφ}Ξ) ≥ γ + 0.03` for `|Ξ| ≥ 0.37`, `55° ≤ arg Ξ ≤ 68°`;
* `n71_c3_e4`: `(π²/3)cos φ ≥ γ + 0.38`;
* `n71_c3_e5`: `Re(e^{−iφ}f(x)) + π·x̂·cos φ ≥ γ + 0.18` for real `x` with
  `0.19 ≤ x̂ ≤ π/3`, given `V ≥ 1.01494`.

Each is reduced by `n71_c3_ok_spec` to polynomial checks in `σ`. The constants `cos 55°`,
`sin 55°`, `cos 68°`, `sin 68°` and the values `log(2 sin(r/2))` are bounded by the ball
arithmetic of `QSeries.Ball`. For (e5) the interval `0.19 ≤ x̂ ≤ π/3` is cut at
`x̂ = 0.19 + k/50`; on `[l, r]`, `Re f + πx̂` is at least its value at `l` (it increases), and
`Im f = (V − Cl₂(x̂))/2 ≥ max(0, (V − Cl₂(r))/2)` with `Cl₂(r) ≤ r(1 − log(2 sin(r/2)))`
(`V189.Cl2_le_small`, `V189.Cl2_monotoneOn`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N71

open QSeries.Ball QSeries.Ball.CBall QSeries.Ball.RatPoly

/-! ### (e1), (e2) -/

/-- **(e1)** `γ(σ) + 0.016 ≤ Re(e^{−iφ}Ξ)` for `Re Ξ ≥ 0.27554`, `Im Ξ ≥ 0.25455`. -/
theorem n71_c3_e1 {σ : ℝ} (hσ : σ ∈ Icc (0.4 : ℝ) 8) {Ξ : ℂ} (hre : 0.27554 ≤ Ξ.re)
    (him : 0.25455 ≤ Ξ.im) :
    n71_gam σ + 0.016 ≤ (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * Ξ).re := by
  have h := n71_c3_ok_spec (A := 27554 / 100000) (B := 25455 / 100000) (k := 9 / 250) (n := 12)
    (by decide +kernel) hσ (a := Ξ.re) (b := Ξ.im) (by push_cast; linarith)
    (by push_cast; linarith)
  rw [n71_c3_rot_re, mul_comm σ]
  norm_num at h ⊢
  linarith

/-- **(e2)** `γ(σ) + 0.04 ≤ Re(e^{−iφ}Ξ)` for `Re Ξ ≥ 0.18749`, `Im Ξ ≥ 0.32475`. -/
theorem n71_c3_e2 {σ : ℝ} (hσ : σ ∈ Icc (0.4 : ℝ) 8) {Ξ : ℂ} (hre : 0.18749 ≤ Ξ.re)
    (him : 0.32475 ≤ Ξ.im) :
    n71_gam σ + 0.04 ≤ (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * Ξ).re := by
  have h := n71_c3_ok_spec (A := 18749 / 100000) (B := 32475 / 100000) (k := 3 / 50) (n := 12)
    (by decide +kernel) hσ (a := Ξ.re) (b := Ξ.im) (by push_cast; linarith)
    (by push_cast; linarith)
  rw [n71_c3_rot_re, mul_comm σ]
  norm_num at h ⊢
  linarith

/-! ### (e3) -/

lemma n71_c3_cos55 : (71697 / 125000 : ℝ) ≤ Real.cos (55 / 180 * π) := by
  have h := (n71_c3_cos_of_check (n := 11) (d := 36) (pl := 71697) (ql := 125000) (ph := 1)
    (qh := 1) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)).1
  convert h using 2; push_cast; ring

lemma n71_c3_sin55 : (51197 / 62500 : ℝ) ≤ Real.sin (55 / 180 * π) := by
  have h := (n71_c3_cos_of_check (n := 7) (d := 36) (pl := 51197) (ql := 62500) (ph := 1)
    (qh := 1) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)).1
  rw [← Real.cos_pi_div_two_sub]
  convert h using 2; push_cast; ring

lemma n71_c3_cos68 : (187303 / 500000 : ℝ) ≤ Real.cos (68 / 180 * π) := by
  have h := (n71_c3_cos_of_check (n := 17) (d := 45) (pl := 187303) (ql := 500000) (ph := 1)
    (qh := 1) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)).1
  convert h using 2; push_cast; ring

lemma n71_c3_sin68 : (927183 / 1000000 : ℝ) ≤ Real.sin (68 / 180 * π) := by
  have h := (n71_c3_cos_of_check (n := 11) (d := 90) (pl := 927183) (ql := 1000000) (ph := 1)
    (qh := 1) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)).1
  rw [← Real.cos_pi_div_two_sub]
  convert h using 2; push_cast; ring

/-- `cos(α − φ) = (cos α + σ sin α)/m`. -/
lemma n71_c3_cos_sub (α σ : ℝ) : Real.cos (α - Real.arctan σ) =
    (Real.cos α + Real.sin α * σ) / √(1 + σ ^ 2) := by
  rw [Real.cos_sub, Real.cos_arctan, Real.sin_arctan]; ring

/-- **(e3)** `γ(σ) + 0.03 ≤ 0.37·min(cos(55° − φ), cos(68° − φ))`. -/
theorem n71_c3_e3 {σ : ℝ} (hσ : σ ∈ Icc (0.4 : ℝ) 8) :
    n71_gam σ + 0.03 ≤ 0.37 * min (Real.cos (55 / 180 * π - Real.arctan σ))
      (Real.cos (68 / 180 * π - Real.arctan σ)) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 0.37), le_min_iff, n71_c3_cos_sub,
    n71_c3_cos_sub]
  constructor
  · have h := n71_c3_ok_spec (A := 37 / 100 * (71697 / 125000))
      (B := 37 / 100 * (51197 / 62500)) (k := 1 / 20) (n := 12) (by decide +kernel) hσ
      (a := 0.37 * Real.cos (55 / 180 * π)) (b := 0.37 * Real.sin (55 / 180 * π))
      (by push_cast; linarith [n71_c3_cos55]) (by push_cast; linarith [n71_c3_sin55])
    norm_num at h ⊢
    rw [mul_div_assoc']; convert h using 2; ring
  · have h := n71_c3_ok_spec (A := 37 / 100 * (187303 / 500000))
      (B := 37 / 100 * (927183 / 1000000)) (k := 1 / 20) (n := 12) (by decide +kernel) hσ
      (a := 0.37 * Real.cos (68 / 180 * π)) (b := 0.37 * Real.sin (68 / 180 * π))
      (by push_cast; linarith [n71_c3_cos68]) (by push_cast; linarith [n71_c3_sin68])
    norm_num at h ⊢
    rw [mul_div_assoc']; convert h using 2; ring

/-- `0 < φ < π/2` for `σ > 0`. -/
lemma n71_c3_arctan_mem {σ : ℝ} (hσ : 0 < σ) : 0 < Real.arctan σ ∧ Real.arctan σ < π / 2 :=
  ⟨Real.arctan_pos.2 hσ, Real.arctan_lt_pi_div_two σ⟩

/-- **(e3)**, the form used: `γ(σ) + 0.03 ≤ Re(e^{−iφ}Ξ)` for `|Ξ| ≥ 0.37` and
`55° ≤ arg Ξ ≤ 68°`. -/
theorem n71_c3_e3_arg {σ : ℝ} (hσ : σ ∈ Icc (0.4 : ℝ) 8) {Ξ : ℂ} (hn : 0.37 ≤ ‖Ξ‖)
    (ha1 : 55 / 180 * π ≤ Complex.arg Ξ) (ha2 : Complex.arg Ξ ≤ 68 / 180 * π) :
    n71_gam σ + 0.03 ≤ (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * Ξ).re := by
  have he3 := n71_c3_e3 hσ
  obtain ⟨hφ0, hφ1⟩ := n71_c3_arctan_mem (show 0 < σ by linarith [hσ.1])
  have hp := Real.pi_pos
  set φ := Real.arctan σ
  have hrot : (cexp (-((φ : ℝ) : ℂ) * I) * Ξ).re = ‖Ξ‖ * Real.cos (Complex.arg Ξ - φ) := by
    rw [n71_c3_rot_re, n71_c3_cos_sub, ← Complex.norm_mul_cos_arg, ← Complex.norm_mul_sin_arg]
    ring
  rw [hrot]
  have hmin : min (Real.cos (55 / 180 * π - φ)) (Real.cos (68 / 180 * π - φ)) ≤
      Real.cos (Complex.arg Ξ - φ) := by
    rcases le_total 0 (Complex.arg Ξ - φ) with h | h
    · exact (min_le_right _ _).trans
        (Real.cos_le_cos_of_nonneg_of_le_pi h (by linarith) (by linarith))
    · refine (min_le_left _ _).trans ?_
      rw [← Real.cos_neg (Complex.arg Ξ - φ), ← Real.cos_neg (55 / 180 * π - φ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hg := n71_c3_gam_ge σ
  have hc : 0 ≤ Real.cos (Complex.arg Ξ - φ) := by nlinarith
  nlinarith

/-! ### (e4) -/

/-- **(e4)** `γ(σ) + 0.38 ≤ (π²/3)·cos φ`. -/
theorem n71_c3_e4 {σ : ℝ} (hσ : σ ∈ Icc (0.4 : ℝ) 8) :
    n71_gam σ + 0.38 ≤ π ^ 2 / 3 * Real.cos (Real.arctan σ) := by
  have hp := Real.pi_gt_d6
  have h := n71_c3_ok_spec (A := 3141592 / 1000000 * (3141592 / 1000000) / 3) (B := 0)
    (k := 2 / 5) (n := 12) (by decide +kernel) hσ (a := π ^ 2 / 3) (b := 0)
    (by push_cast; nlinarith) (by norm_num)
  rw [Real.cos_arctan]
  norm_num at h ⊢
  rw [← div_eq_mul_inv]; linarith

end MockTheta.N71
