module

public import MockTheta.N77SSpec
import Mathlib.Tactic

/-!
# The contours of v267 Lemma P362 (`certify_contour.py`)

For a box `[j/100, (j + 1)/100]` of `a` the text fixes a direction `d` (of argument `θ`), a height
`η_L` and a case (A or B). With `w₀ = log W(a)`, `e = i·e^{iπ/3}` (the ray of zeros from `iπ`) and
`λ(w) = Re(e^{−iπ/3}(w − iπ))` the contour `C_a` is, from left to right (`n77_ss_onC`):

* the left ray `r + i·η_L`, `r ≤ Re(top)`;
* case B only: the ray `iπ + u·e` from `u_T = (η_L − π)/Im e` (height `η_L`) down to `u_B`,
  where the line meets it;
* the line `w₀ + s·d` from the real axis (`s = s_R = −Im w₀/Im d`) up to `s_T`: in case A the height
  `η_L` (`s_T = (η_L − Im w₀)/Im d`, the corner `top` is on the line), in case B the point where
  `λ = 0`, i.e. the ray of zeros (`top = iπ + u_T·e`);
* the real axis from `w₀ + s_R·d` to `+∞`.

`n77_ss_P362` is the content of the lemma for one box and one `a`. The direction is the
double-precision number `d = (d_r + i·d_i)/2⁶⁰` that `certify_contour.py` uses (its argument,
printed in degrees, is the `θ` of `contours.json`), `η_L = η/10⁶`.

Also: `n77_ss_rayAxis`, the real axis to the right of `−1/5` (`Im V′ = 2π(1 − a)`, `Re V′ ≤ 0`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-- One box of `contours.json`: `a ∈ [j/100, (j + 1)/100]`, the case (`caseB`), the direction
`d = (dr + i·di)/2⁶⁰` and the height `η_L = eta/10⁶`. -/
structure n77_ss_Box where
  j : ℕ
  caseB : Bool
  dr : ℤ
  di : ℤ
  eta : ℤ

/-- The saddle `w₀(a) = log W(a)`. -/
def n77_ss_w0 (a : ℝ) : ℂ := Complex.log (n46_W a)

/-- The direction `d` of the line through `w₀`. -/
def n77_ss_dir (b : n77_ss_Box) : ℂ := ((b.dr : ℂ) + I * b.di) / 2 ^ 60

/-- The height `η_L` of the left ray. -/
def n77_ss_etaL (b : n77_ss_Box) : ℝ := b.eta / 10 ^ 6

/-- The direction `e = i·e^{iπ/3}` of the ray of zeros from `iπ`. -/
def n77_ss_e : ℂ := I * cexp (((π / 3 : ℝ) : ℂ) * I)

/-- `λ(w) = Re(e^{−iπ/3}(w − iπ))`. -/
def n77_ss_lam (w : ℂ) : ℝ := (cexp (-(((π / 3 : ℝ) : ℂ) * I)) * (w - π * I)).re

/-- The parameter `s_R` where the line reaches the real axis. -/
def n77_ss_sR (b : n77_ss_Box) (a : ℝ) : ℝ := -(n77_ss_w0 a).im / (n77_ss_dir b).im

/-- The parameter `s_T` of the upper end of the line. -/
def n77_ss_sT (b : n77_ss_Box) (a : ℝ) : ℝ :=
  if b.caseB then -n77_ss_lam (n77_ss_w0 a) / (cexp (-(((π / 3 : ℝ) : ℂ) * I)) * n77_ss_dir b).re
  else (n77_ss_etaL b - (n77_ss_w0 a).im) / (n77_ss_dir b).im

/-- Case B: the parameter `u_B` on the ray of zeros of the point where the line meets it. -/
def n77_ss_uB (b : n77_ss_Box) (a : ℝ) : ℝ :=
  ((n77_ss_w0 a + n77_ss_sT b a * n77_ss_dir b).im - π) / n77_ss_e.im

/-- Case B: the parameter `u_T` on the ray of zeros of its point at the height `η_L`. -/
def n77_ss_uT (b : n77_ss_Box) : ℝ := (n77_ss_etaL b - π) / n77_ss_e.im

/-- The right end of the left ray. -/
def n77_ss_top (b : n77_ss_Box) (a : ℝ) : ℂ :=
  if b.caseB then π * I + n77_ss_uT b * n77_ss_e else n77_ss_w0 a + n77_ss_sT b a * n77_ss_dir b

/-- **The contour `C_a` of the text** for the box `b`. -/
def n77_ss_onC (b : n77_ss_Box) (a : ℝ) (w : ℂ) : Prop :=
  (∃ r : ℝ, r ≤ (n77_ss_top b a).re ∧ w = r + n77_ss_etaL b * I) ∨
    (b.caseB = true ∧ ∃ u ∈ Icc (n77_ss_uB b a) (n77_ss_uT b), w = π * I + u * n77_ss_e) ∨
    (∃ s ∈ Icc (n77_ss_sR b a) (n77_ss_sT b a), w = n77_ss_w0 a + s * n77_ss_dir b) ∨
    ∃ r : ℝ, (n77_ss_w0 a + n77_ss_sR b a * n77_ss_dir b).re ≤ r ∧ w = r

/-- **Lemma P362** of v267 for the box `b` and one `a`: (i) `Im D ≥ 0.05·min(|w − w₀|², |w − w₀|)`
and `Re D ≤ 0` on `C_a`; (ii) `0 ≤ Im w ≤ η_L`, `λ(w) ≤ 0` where `Im w > π`, `Im w < π` where
`Re w > 0`, `η_L < 3π − 0.1`, `π − Im w₀ > 1/2`; (iii) `s_R ≤ −0.45`, `s_T ≥ 0.45`. -/
def n77_ss_P362 (b : n77_ss_Box) (a : ℝ) : Prop :=
  (∀ w, n77_ss_onC b a w →
    1 / 20 * min (‖w - n77_ss_w0 a‖ ^ 2) ‖w - n77_ss_w0 a‖ ≤
        (n51_gV a w - n51_gV a (n77_ss_w0 a)).im ∧
      (n51_gV a w - n51_gV a (n77_ss_w0 a)).re ≤ 0) ∧
  (∀ w, n77_ss_onC b a w → 0 ≤ w.im ∧ w.im ≤ n77_ss_etaL b ∧ (π < w.im → n77_ss_lam w ≤ 0) ∧
    (0 < w.re → w.im < π)) ∧
  n77_ss_etaL b < 3 * π - 0.1 ∧ 1 / 2 < π - (n77_ss_w0 a).im ∧
  n77_ss_sR b a ≤ -0.45 ∧ 0.45 ≤ n77_ss_sT b a

/-! ### Elementary facts -/

lemma n77_ss_sqrt3 : 1.7320508 ≤ √3 ∧ √3 ≤ 1.7320509 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma n77_ss_e_re : n77_ss_e.re = -(√3 / 2) := by
  rw [n77_ss_e, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.sin_pi_div_three]
  simp

lemma n77_ss_e_im : n77_ss_e.im = 1 / 2 := by
  rw [n77_ss_e, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three]
  simp

lemma n77_ss_ep : cexp (-(((π / 3 : ℝ) : ℂ) * I)) = 1 / 2 - (√3 / 2 : ℝ) * I := by
  rw [show -(((π / 3 : ℝ) : ℂ) * I) = ((-(π / 3) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

lemma n77_ss_lam_eq (w : ℂ) : n77_ss_lam w = w.re / 2 + √3 / 2 * (w.im - π) := by
  rw [n77_ss_lam, n77_ss_ep]
  simp [mul_re]
  ring

lemma n77_ss_dir_eq (b : n77_ss_Box) :
    n77_ss_dir b = ((b.dr / 2 ^ 60 : ℝ) : ℂ) + ((b.di / 2 ^ 60 : ℝ) : ℂ) * I := by
  rw [n77_ss_dir]; push_cast; ring

lemma n77_ss_dir_re (b : n77_ss_Box) : (n77_ss_dir b).re = b.dr / 2 ^ 60 := by
  rw [n77_ss_dir_eq]; simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring

lemma n77_ss_dir_im (b : n77_ss_Box) : (n77_ss_dir b).im = b.di / 2 ^ 60 := by
  rw [n77_ss_dir_eq]; simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring

/-! ### The real axis -/

/-- **The real axis** to the right of `P ≥ −1/5`: `Im V` grows at the rate `2π(1 − a)`, `Re V`
does not grow. -/
lemma n77_ss_rayAxis (a : ℝ) {P : ℝ} (hP : -1 / 5 ≤ P) {r : ℝ} (hr : 0 ≤ r) :
    2 * π * (1 - a) * r ≤ (n51_gV a ((P + r : ℝ) : ℂ) - n51_gV a (P : ℂ)).im ∧
      (n51_gV a ((P + r : ℝ) : ℂ) - n51_gV a (P : ℂ)).re ≤ 0 := by
  have hpos : ∀ t : ℝ, (1 + cexp ((P : ℂ) + t)) = ((1 + Real.exp (P + t) : ℝ) : ℂ) := by
    intro t; push_cast; rfl
  have hsl : ∀ t : ℝ, 1 + cexp ((P : ℂ) + t) ∈ slitPlane := fun t ↦ by
    rw [hpos]; exact Complex.ofReal_mem_slitPlane.2 (by positivity)
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t : ℝ ↦ n51_gV a ((P : ℂ) + t))
      (n51_gV1 a ((P : ℂ) + t)) t := by
    intro t _
    have hc : HasDerivAt (fun z : ℂ ↦ (P : ℂ) + z) 1 (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_add (P : ℂ)
    have := ((n77_c_hasDerivAt_V a (hsl t)).comp (t : ℂ) hc).comp_ofReal
    simpa using this
  have hlog : ∀ t : ℝ, Complex.log (1 + cexp ((P : ℂ) + t)) =
      ((Real.log (1 + Real.exp (P + t)) : ℝ) : ℂ) := fun t ↦ by
    rw [hpos, Complex.ofReal_log (by positivity)]
  have hray := n77_c_ray (μ := 2 * π * (1 - a)) hderiv
    (fun t _ ↦ by
      rw [n77_c_V1_im, hlog, Complex.ofReal_im]
      simp; ring_nf; rfl)
    (fun t ht ↦ by
      rw [n77_c_V1_re, hlog, Complex.ofReal_re]
      simp only [add_re, ofReal_re]
      have hx : -1 / 5 ≤ P + t := by linarith
      have he := Real.add_one_le_exp (P + t)
      have h1 : Real.exp (-(P + t)) ≤ 1 + Real.exp (P + t) := by
        have hm : Real.exp (-(P + t)) * Real.exp (P + t) = 1 := by
          rw [← Real.exp_add]; simp
        have hp := Real.exp_pos (-(P + t))
        nlinarith
      have := (Real.le_log_iff_exp_le (by positivity)).2 h1
      linarith)
    r hr
  push_cast
  simpa using hray

end MockTheta.N77
