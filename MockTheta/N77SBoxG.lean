module

public import MockTheta.N77SBox362
import Mathlib.Tactic

/-!
# The check of one box for the contours of v267 with a bound `s_m` in (iii)

The check `n77_ss_box362` of `MockTheta.N77SBox362` with three changes, for v269 Lemma P364 (c)
(`a ∈ [0.95, 0.99]`): the bound `|s| ≥ s_m` in (iii) is a parameter (`0.45` in Lemma P362,
`0.09` in Lemma P364 (c)), the first point of the real axis may lie down to `−0.45` (text:
`R ≥ log(1/φ) = −0.481`), and the rate `2π(1 − a)` on the real axis only has to be `≥ 0.05`.
`n77_ss_P362G sm b a`: the content of Lemma P362 with the bound `s_m`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-- **The geometry of the box** with the bound `s_m` (rational arithmetic). -/
def n77_ss_geoG (sm : ℚ) (b : n77_ss_Box) (cf : n77_ss_Cfg) (B0 : CBall) : Bool :=
  decide (0 < sm ∧ n77_ss_qdr b < 0 ∧ 0 < n77_ss_qdi b ∧ 0 < (cf.x0 : ℚ) / (S : ℚ) ∧
    cf.x0 < cf.x1 ∧ (cf.x1 : ℚ) / (S : ℚ) < 1 ∧ n77_ss_iH B0 < n77_ss_pL - 1 / 2 ∧
    sm * n77_ss_qdi b ≤ n77_ss_iL B0 ∧ n77_ss_iH B0 ≤ (cf.SR : ℚ) / 10 ^ 4 * n77_ss_qdi b ∧
    (cf.Rk : ℚ) / 10 ^ 4 ≤ n77_ss_rL B0 - n77_ss_iL B0 * n77_ss_qdr b / n77_ss_qdi b ∧
    n77_ss_qeta b < 3 * n77_ss_pL - 1 / 10 ∧ -9 / 20 ≤ (cf.Rk : ℚ) / 10 ^ 4 ∧
    (cf.RL : ℚ) / 10 ^ 4 ≤ -1 ∧
    1 / 5 ≤ n77_ss_qeta b - 2 * n77_ss_pH * (1 - (cf.x0 : ℚ) / (S : ℚ)) - 56 / 100 ∧
    1 / 20 ≤ 2 * n77_ss_pL * (1 - (cf.x1 : ℚ) / (S : ℚ)) ∧ 0 < cf.sc ∧ cf.sc < cf.SL ∧
    cf.sc < cf.SR ∧
    (if b.caseB then
      n77_ss_pH < n77_ss_qeta b ∧ 0 < n77_ss_qdr b / 2 + 17320508 / 10 ^ 7 / 2 * n77_ss_qdi b ∧
      (cf.sBlo : ℚ) / 10 ^ 6 * (n77_ss_qdr b / 2 + 17320509 / 10 ^ 7 / 2 * n77_ss_qdi b) ≤
        -n77_ss_rH B0 / 2 + 17320508 / 10 ^ 7 / 2 * (n77_ss_pL - n77_ss_iH B0) ∧
      -n77_ss_rL B0 / 2 + 17320509 / 10 ^ 7 / 2 * (n77_ss_pH - n77_ss_iL B0) ≤
        (cf.sBhi : ℚ) / 10 ^ 6 * (n77_ss_qdr b / 2 + 17320508 / 10 ^ 7 / 2 * n77_ss_qdi b) ∧
      sm ≤ (cf.sBlo : ℚ) / 10 ^ 6 ∧ (cf.sBhi : ℚ) / 10 ^ 6 ≤ (cf.SL : ℚ) / 10 ^ 4 ∧
      n77_ss_pH < n77_ss_iL B0 + (cf.sBlo : ℚ) / 10 ^ 6 * n77_ss_qdi b ∧
      n77_ss_iH B0 + (cf.sBhi : ℚ) / 10 ^ 6 * n77_ss_qdi b ≤ n77_ss_qeta b ∧
      (cf.U0 : ℚ) / 10 ^ 4 ≤ 2 * (n77_ss_iL B0 + (cf.sBlo : ℚ) / 10 ^ 6 * n77_ss_qdi b -
        n77_ss_pH) ∧
      (cf.U0 : ℚ) / 10 ^ 4 < 2 * (n77_ss_qeta b - n77_ss_pH) ∧
      -(17320508 / 10 ^ 7) * (n77_ss_qeta b - n77_ss_pH) ≤ (cf.RL : ℚ) / 10 ^ 4 ∧
      n77_ss_rH B0 + (n77_ss_pL - n77_ss_iH B0) * n77_ss_qdr b / n77_ss_qdi b < 0
    else
      sm * n77_ss_qdi b ≤ n77_ss_qeta b - n77_ss_iH B0 ∧
      n77_ss_qeta b - n77_ss_iL B0 ≤ (cf.SL : ℚ) / 10 ^ 4 * n77_ss_qdi b ∧
      n77_ss_rH B0 + (n77_ss_qeta b - n77_ss_iH B0) * n77_ss_qdr b / n77_ss_qdi b ≤
        (cf.RL : ℚ) / 10 ^ 4 ∧
      (n77_ss_qeta b < n77_ss_pL ∨ (n77_ss_pH < n77_ss_qeta b ∧
        n77_ss_rH B0 + (n77_ss_qeta b - n77_ss_iH B0) * n77_ss_qdr b / n77_ss_qdi b +
          17320509 / 10 ^ 7 * (n77_ss_qeta b - n77_ss_pL) ≤ 0 ∧
        n77_ss_rH B0 + (n77_ss_pL - n77_ss_iH B0) * n77_ss_qdr b / n77_ss_qdi b < 0))))

/-- The checks given the ball `B0` of `w₀` and the context `cx`. -/
def n77_ss_boxTG (sm : ℚ) (b : n77_ss_Box) (cf : n77_ss_Cfg) (B0 : CBall) (cx : n77_ss_Ctx) :
    Bool :=
  n77_ss_geoG sm b cf B0 &&
  n77_ss_core n77_c_P362 cx (n77_c_qB n77_ss_Dl (cf.sc * b.dr) (cf.sc * b.di)) cf.Nc cf.ku
    cf.kd &&
  n77_ss_seg n77_c_P362 cx (add B0 (n77_c_qB n77_ss_Dl (cf.sc * b.dr) (cf.sc * b.di)))
    (add B0 (n77_c_qB n77_ss_Dl (cf.SL * b.dr) (cf.SL * b.di))) cf.Nu cf.kU &&
  n77_ss_seg n77_c_P362 cx (add B0 (n77_c_qB n77_ss_Dl (-(cf.sc * b.dr)) (-(cf.sc * b.di))))
    (add B0 (n77_c_qB n77_ss_Dl (-(cf.SR * b.dr)) (-(cf.SR * b.di)))) cf.Nd cf.kD &&
  n77_ss_ptOK n77_c_P362 cx (n77_c_qB (10 ^ 6) (100 * cf.RL) b.eta) &&
  n77_ss_ptOK n77_c_P362 cx (n77_c_qB (10 ^ 4) cf.Rk 0) &&
  (!b.caseB || n77_ss_seg n77_c_P362 cx
    (add (mulI piB) (mul (n77_c_qB (10 ^ 4) cf.U0 0) n77_ss_eB))
    (add (mulI piB) (mul (add (n77_c_qB (10 ^ 6) (2 * b.eta) 0) (neg (add piB piB)))
      n77_ss_eB)) cf.Nr cf.kR)

/-- The check of one box as an option. -/
def n77_ss_boxOG (sm : ℚ) (b : n77_ss_Box) (cf : n77_ss_Cfg) : Option Bool :=
  (n77_c_w0B cf.x0 cf.x1).bind fun B0 ↦
    (n77_ss_cx 40 cf.x0 cf.x1 B0).map fun cx ↦ n77_ss_boxTG sm b cf B0 cx

/-- **The check of one box** with the bound `s_m` in (iii). -/
def n77_ss_boxG (sm : ℚ) (b : n77_ss_Box) (cf : n77_ss_Cfg) : Bool :=
  (n77_ss_boxOG sm b cf).getD false

/-- **Lemma P362** of v267 for the box `b` and one `a`, with `|s| ≥ s_m` in (iii). -/
def n77_ss_P362G (sm : ℝ) (b : n77_ss_Box) (a : ℝ) : Prop :=
  (∀ w, n77_ss_onC b a w →
    1 / 20 * min (‖w - n77_ss_w0 a‖ ^ 2) ‖w - n77_ss_w0 a‖ ≤
        (n51_gV a w - n51_gV a (n77_ss_w0 a)).im ∧
      (n51_gV a w - n51_gV a (n77_ss_w0 a)).re ≤ 0) ∧
  (∀ w, n77_ss_onC b a w → 0 ≤ w.im ∧ w.im ≤ n77_ss_etaL b ∧ (π < w.im → n77_ss_lam w ≤ 0) ∧
    (0 < w.re → w.im < π)) ∧
  n77_ss_etaL b < 3 * π - 0.1 ∧ 1 / 2 < π - (n77_ss_w0 a).im ∧
  n77_ss_sR b a ≤ -sm ∧ sm ≤ n77_ss_sT b a

/-- `e^x ≥ 0.95⁹ ≥ 0.63` for `x ≥ −0.45`. -/
lemma n77_ss_exp_ge {x : ℝ} (hx : -9 / 20 ≤ x) : 63 / 100 ≤ Real.exp x := by
  have h1 : (19 / 20 : ℝ) ≤ Real.exp (-1 / 20) := by
    have := Real.add_one_le_exp (-1 / 20 : ℝ); linarith
  have h9 : Real.exp (-9 / 20) = Real.exp (-1 / 20) ^ 9 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : (19 / 20 : ℝ) ^ 9 ≤ Real.exp (-1 / 20) ^ 9 := pow_le_pow_left₀ (by norm_num) h1 9
  have h3 : Real.exp (-9 / 20) ≤ Real.exp x := Real.exp_le_exp.2 hx
  norm_num at h2 h9 ⊢
  linarith

/-- **The real axis** to the right of `P ≥ −0.45`: `Im V` grows at the rate `2π(1 − a)`, `Re V`
does not grow (`Re V′(r) = −r − log(1 + e^r) ≤ 0` for `e^r ≥ 0.63 > 1/φ`). -/
lemma n77_ss_rayAxisG (a : ℝ) {P : ℝ} (hP : -9 / 20 ≤ P) {r : ℝ} (hr : 0 ≤ r) :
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
      have hx : -9 / 20 ≤ P + t := by linarith
      have h1 : Real.exp (-(P + t)) ≤ 1 + Real.exp (P + t) := by
        have hy := n77_ss_exp_ge hx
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
