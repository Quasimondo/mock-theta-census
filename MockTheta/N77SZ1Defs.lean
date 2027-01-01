module

public import MockTheta.N77SBox362
public import MockTheta.N76RP365
import Mathlib.Tactic

/-!
# The contour of v270 Lemma P365 and the check of one box

For a box of `a` in `[0.95, 1]` (`z1.json`: a direction `d`, a height `η_L`) and
`w₀ = log W₀(a)` with the analytic branch `W₀ = (−1 + (1 + 4e^{−2πia})^{1/2})/2`
(`n76_r_w0`), the contour `C_a` of v270 §1 is, from left to right (`n77_ss_onZ`): the ray
`r + i·η_L` up to the line; the line `w₀ + s·d` from the height `η_L` (`s = s_T`) down to the height
`−1` (`s = s_R`); the ray `r − i` from there to `+∞`. `n77_ss_P365 b a`: the content of Lemma P365
for the box `b` and one `a`. `n77_ss_boxZ b cf`: the check of one sub-box of `a` (the core, the
two segments of the line, the first points of the two rays, the geometry in rational arithmetic).
`n77_ss_rayLow`: on the ray `r − i`, `r ≥ 0`, `Im V` grows at the rate `1` and `Re V` does not
grow.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-- The parameter of the lower end of the line (the height `−1`). -/
def n77_ss_sRZ (b : n77_ss_Box) (a : ℝ) : ℝ := -((n76_r_w0 a).im + 1) / (n77_ss_dir b).im

/-- The parameter of the upper end of the line (the height `η_L`). -/
def n77_ss_sTZ (b : n77_ss_Box) (a : ℝ) : ℝ :=
  (n77_ss_etaL b - (n76_r_w0 a).im) / (n77_ss_dir b).im

/-- **The contour `C_a` of v270 §1** for the box `b`. -/
def n77_ss_onZ (b : n77_ss_Box) (a : ℝ) (w : ℂ) : Prop :=
  (∃ r : ℝ, r ≤ (n76_r_w0 a + n77_ss_sTZ b a * n77_ss_dir b).re ∧ w = r + n77_ss_etaL b * I) ∨
    (∃ s ∈ Icc (n77_ss_sRZ b a) (n77_ss_sTZ b a), w = n76_r_w0 a + s * n77_ss_dir b) ∨
    ∃ r : ℝ, (n76_r_w0 a + n77_ss_sRZ b a * n77_ss_dir b).re ≤ r ∧ w = r - I

/-- **Lemma P365** of v270 for the box `b` and one `a`: (i) `Im D ≥ 0.05·min(|w − w₀|², |w − w₀|)`
and `Re D ≤ 0` on `C_a`; (ii) `−1 ≤ Im w ≤ η_L` on `C_a` and `η_L < π − 1.8`; (iii)
`s_R ≤ −2.2`, `s_T ≥ 2.2`. -/
def n77_ss_P365 (b : n77_ss_Box) (a : ℝ) : Prop :=
  (∀ w, n77_ss_onZ b a w →
    1 / 20 * min (‖w - n76_r_w0 a‖ ^ 2) ‖w - n76_r_w0 a‖ ≤
        (n51_gV a w - n51_gV a (n76_r_w0 a)).im ∧
      (n51_gV a w - n51_gV a (n76_r_w0 a)).re ≤ 0) ∧
  (∀ w, n77_ss_onZ b a w → -1 ≤ w.im ∧ w.im ≤ n77_ss_etaL b) ∧
  n77_ss_etaL b < π - 1.8 ∧ n77_ss_sRZ b a ≤ -2.2 ∧ 2.2 ≤ n77_ss_sTZ b a

/-- **The geometry of the box** (rational arithmetic; `B0` a ball of `w₀`). -/
def n77_ss_geoZ (b : n77_ss_Box) (cf : n77_ss_Cfg) (B0 : CBall) : Bool :=
  decide (n77_ss_qdr b < 0 ∧ 0 < n77_ss_qdi b ∧ 94 / 100 ≤ (cf.x0 : ℚ) / (S : ℚ) ∧
    (cf.x1 : ℚ) / (S : ℚ) ≤ 1 ∧ n77_ss_qeta b < n77_ss_pL - 9 / 5 ∧
    11 / 5 * n77_ss_qdi b ≤ n77_ss_qeta b - n77_ss_iH B0 ∧
    11 / 5 * n77_ss_qdi b ≤ n77_ss_iL B0 + 1 ∧
    n77_ss_qeta b - n77_ss_iL B0 ≤ (cf.SL : ℚ) / 10 ^ 4 * n77_ss_qdi b ∧
    n77_ss_iH B0 + 1 ≤ (cf.SR : ℚ) / 10 ^ 4 * n77_ss_qdi b ∧
    n77_ss_rH B0 + (n77_ss_qeta b - n77_ss_iH B0) * n77_ss_qdr b / n77_ss_qdi b ≤
      (cf.RL : ℚ) / 10 ^ 4 ∧
    (cf.RL : ℚ) / 10 ^ 4 ≤ -1 ∧
    1 / 5 ≤ n77_ss_qeta b - 2 * n77_ss_pH * (1 - (cf.x0 : ℚ) / (S : ℚ)) - 56 / 100 ∧
    0 ≤ cf.Rk ∧
    (cf.Rk : ℚ) / 10 ^ 4 ≤ n77_ss_rL B0 + (n77_ss_iL B0 + 1) * (-n77_ss_qdr b / n77_ss_qdi b) ∧
    0 < cf.sc ∧ cf.sc < cf.SL ∧ cf.sc < cf.SR)

/-- The checks given the ball `B0` of `w₀` and the context `cx`. -/
def n77_ss_boxTZ (b : n77_ss_Box) (cf : n77_ss_Cfg) (B0 : CBall) (cx : n77_ss_Ctx) : Bool :=
  n77_ss_geoZ b cf B0 &&
  n77_ss_core n77_c_P362 cx (n77_c_qB n77_ss_Dl (cf.sc * b.dr) (cf.sc * b.di)) cf.Nc cf.ku
    cf.kd &&
  n77_ss_seg n77_c_P362 cx (add B0 (n77_c_qB n77_ss_Dl (cf.sc * b.dr) (cf.sc * b.di)))
    (add B0 (n77_c_qB n77_ss_Dl (cf.SL * b.dr) (cf.SL * b.di))) cf.Nu cf.kU &&
  n77_ss_seg n77_c_P362 cx (add B0 (n77_c_qB n77_ss_Dl (-(cf.sc * b.dr)) (-(cf.sc * b.di))))
    (add B0 (n77_c_qB n77_ss_Dl (-(cf.SR * b.dr)) (-(cf.SR * b.di)))) cf.Nd cf.kD &&
  n77_ss_ptOK n77_c_P362 cx (n77_c_qB (10 ^ 6) (100 * cf.RL) b.eta) &&
  n77_ss_ptOK n77_c_P362 cx (n77_c_qB (10 ^ 4) cf.Rk (-10 ^ 4))

/-- The check of one box as an option. -/
def n77_ss_boxOZ (b : n77_ss_Box) (cf : n77_ss_Cfg) : Option Bool :=
  (n76_r_w0B cf.x0 cf.x1).bind fun B0 ↦
    (n77_ss_cx 40 cf.x0 cf.x1 B0).map fun cx ↦ n77_ss_boxTZ b cf B0 cx

/-- **The check of one box** for Lemma P365. -/
def n77_ss_boxZ (b : n77_ss_Box) (cf : n77_ss_Cfg) : Bool := (n77_ss_boxOZ b cf).getD false

/-- **The ray `r − i`** to the right of `P ≥ 0`: `Im V` grows at the rate `1` (`Im V′ =
1 + 2π(1 − a) − arg(1 + e^w) ≥ 1`), `Re V` does not grow (`Re V′ = −r − log|1 + e^w| ≤ 0`). -/
lemma n77_ss_rayLow {a : ℝ} (ha : a ≤ 1) {P : ℝ} (hP : 0 ≤ P) {r : ℝ} (hr : 0 ≤ r) :
    1 * r ≤ (n51_gV a ((P + r : ℝ) - I) - n51_gV a ((P : ℂ) - I)).im ∧
      (n51_gV a ((P + r : ℝ) - I) - n51_gV a ((P : ℂ) - I)).re ≤ 0 := by
  have hc1 : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three],
    by linarith [Real.pi_gt_three]⟩
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hre : ∀ t : ℝ, 1 ≤ (1 + cexp ((P : ℂ) - I + t)).re := by
    intro t
    rw [add_re, one_re, Complex.exp_re]
    have : ((P : ℂ) - I + t).im = -1 := by simp
    rw [this, Real.cos_neg]
    have := Real.exp_pos ((P : ℂ) - I + t).re
    nlinarith
  have him : ∀ t : ℝ, (1 + cexp ((P : ℂ) - I + t)).im < 0 := by
    intro t
    rw [add_im, one_im, Complex.exp_im]
    have : ((P : ℂ) - I + t).im = -1 := by simp
    rw [this, Real.sin_neg]
    have := Real.exp_pos ((P : ℂ) - I + t).re
    nlinarith
  have hsl : ∀ t : ℝ, 1 + cexp ((P : ℂ) - I + t) ∈ slitPlane := fun t ↦
    Complex.mem_slitPlane_iff.2 (Or.inl (by linarith [hre t]))
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t : ℝ ↦ n51_gV a ((P : ℂ) - I + t))
      (n51_gV1 a ((P : ℂ) - I + t)) t := by
    intro t _
    have hc : HasDerivAt (fun z : ℂ ↦ (P : ℂ) - I + z) 1 (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_add ((P : ℂ) - I)
    have := ((n77_c_hasDerivAt_V a (hsl t)).comp (t : ℂ) hc).comp_ofReal
    simpa using this
  have hray := n77_c_ray (μ := 1) hderiv
    (fun t _ ↦ by
      rw [n77_c_V1_im, Complex.log_im]
      have h1 : ((P : ℂ) - I + t).im = -1 := by simp
      have h2 : arg (1 + cexp ((P : ℂ) - I + t)) < 0 := Complex.arg_neg_iff.2 (him t)
      rw [h1]
      have : 0 ≤ 2 * π * (1 - a) := by have := Real.pi_pos; nlinarith
      linarith)
    (fun t ht ↦ by
      rw [n77_c_V1_re, Complex.log_re]
      have h1 : ((P : ℂ) - I + t).re = P + t := by simp
      have h2 : 1 ≤ ‖1 + cexp ((P : ℂ) - I + t)‖ := (hre t).trans (Complex.re_le_norm _)
      have := Real.log_nonneg h2
      rw [h1]; linarith)
    r hr
  have e1 : ((P + r : ℝ) : ℂ) - I = (P : ℂ) - I + (r : ℂ) := by push_cast; ring
  have e0 : (P : ℂ) - I = (P : ℂ) - I + ((0 : ℝ) : ℂ) := by simp
  rw [e1]
  simpa using hray

end MockTheta.N77
