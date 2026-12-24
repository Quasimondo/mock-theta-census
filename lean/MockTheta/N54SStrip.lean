module

public import MockTheta.N51Dec
public import MockTheta.N39Phi
public import MockTheta.N33EGlobal
import Mathlib.Tactic

/-!
# v26 Theorem 7′, part 1: the integrand of `I(a/b)` on the strip at complex `x`

Notation of v19 §1, §4: `x ≠ 0`, `b = √x` (`z9_b`), `t = −2πix`, `Q(w) = −w²/2 − 2πiaw`,
`Λ(w) = fadInt x w (1/2)` (Faddeev's integral), `1/Φ_b = n34_e_iPhi x` on the cut plane.

* `n54_s_F`: the integrand `e^{−πiy² + 2πuy}·(1/Φ_b)(y)` of the state integral at `y = w/(2πb)`;
* `n54_s_F_diff`: it is holomorphic in `w` on the strip `|Im w| < π` (`Re x > 0`);
* `n54_s_F_strip`: there, at `u = a/b`, it is `e^{Q(w)/t}·e^{−Λ(w)}` (`Re x > 0`,
  `Re(1/x) > ½`), the complex-`x` form of `N51.n51_dec_ident`;
* `n54_s_re_div`: `Re(z/t) = (Im x·Re z − Re x·Im z)/(2π|x|²)`;
* `n54_s_bound`: **a Gaussian bound on the strip** `max(−π, −2πa) ≤ Im w ≤ 0` for
  `|x| ≤ ¼`, `|x| ≤ 2 Re x`, `Im x ≥ 0`: `|e^{Q(w)/t}·e^{−Λ(w)}| ≤
  e^{63π}·exp((−Im x·(Re w)²/2 + 2πa·Re x·|Re w| + 3π²|x|)/(2π|x|²))`, from Lemma B (i) in its
  two halves (`n49_B_left` with `|Li₂| ≤ π²/6`, `n49_B_right` with the reflected `Li₂`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N54

open MockTheta.Z9 MockTheta.N29 MockTheta.N34 MockTheta.N39 MockTheta.N49 MockTheta.N46
  MockTheta.N51 MockTheta.V189 QSeries.Analytic

/-- `F(w) = e^{−πiy² + 2πuy}·(1/Φ_b)(y)` at `y = w/(2πb)`. -/
def n54_s_F (x u w : ℂ) : ℂ :=
  cexp (-(π * I * (w / (2 * π * z9_b x)) ^ 2) + 2 * π * u * (w / (2 * π * z9_b x))) *
    n34_e_iPhi x (w / (2 * π * z9_b x))

lemma n54_s_F_diff {x : ℂ} (hx : 0 < x.re) (u : ℂ) {w : ℂ} (hw : |w.im| < π) :
    DifferentiableAt ℂ (n54_s_F x u) w := by
  have hg := n49_good hx hw
  have hslit : x ∈ slitPlane := Or.inl hx
  have hP : DifferentiableAt ℂ (fun w : ℂ ↦ n34_e_iPhi x (w / (2 * π * z9_b x))) w :=
    (n39_iPhi_diff hslit hg).comp w
      (f := fun w : ℂ ↦ (x, w / (2 * π * z9_b x))) (by fun_prop)
  exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (-(π * I * (w / (2 * π * z9_b x)) ^ 2) +
    2 * π * u * (w / (2 * π * z9_b x)))) w).mul hP

/-- **The integrand on the strip** at complex `x`: `F(w) = e^{Q(w)/t}·e^{−Λ(w)}` at `u = a/b`. -/
lemma n54_s_F_strip {x : ℂ} (hx : 0 < x.re) (hcx : (1 / 2 : ℝ) < (x⁻¹).re) (a : ℂ) {w : ℂ}
    (hw : |w.im| < π) :
    n54_s_F x (a / z9_b x) w =
      cexp ((-(w ^ 2 / 2) - 2 * π * I * a * w) / (-2 * π * I * x)) *
        cexp (-fadInt x w (1 / 2)) := by
  unfold n54_s_F
  rw [n34_e_iPhi_eq_Psi hx (c := 1 / 2) (by norm_num) (by norm_num) hcx (n49_good hx hw),
    n49_Psi_strip hx hw]
  congr 2
  have hb := n29_b_ne hx
  have hb2 := n29_b_sq hx
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  generalize z9_b x = b at hb hb2 ⊢
  subst hb2
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- `Re(z/t) = (Im x·Re z − Re x·Im z)/(2π|x|²)`, `t = −2πix`. -/
lemma n54_s_re_div (z : ℂ) {x : ℂ} (hx : x ≠ 0) :
    (z / (-2 * π * I * x)).re = (x.im * z.re - x.re * z.im) / (2 * π * ‖x‖ ^ 2) := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [div_re, ← Complex.normSq_eq_norm_sq]
  have hN : normSq (-2 * π * I * x) = 4 * π ^ 2 * normSq x := by
    rw [show (-2 * π * I * x) = ((-2 * π : ℝ) : ℂ) * I * x by push_cast; ring, normSq_mul,
      normSq_mul, normSq_ofReal, normSq_I]; ring
  have hq : 0 < normSq x := normSq_pos.2 hx
  rw [hN]
  simp only [mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
    im_ofNat]
  field_simp
  ring

lemma n54_s_Q_re (a : ℝ) (w : ℂ) :
    (-(w ^ 2 / 2) - 2 * π * I * a * w).re = -(w.re ^ 2 - w.im ^ 2) / 2 + 2 * π * a * w.im := by
  simp [sq]; ring

lemma n54_s_Q_im (a : ℝ) (w : ℂ) :
    (-(w ^ 2 / 2) - 2 * π * I * a * w).im = -(w.re * w.im) - 2 * π * a * w.re := by
  simp [sq]; ring

lemma n54_s_abs_re_im_le {z : ℂ} {M : ℝ} (h : ‖z‖ ≤ M) : |z.re| ≤ M ∧ |z.im| ≤ M :=
  ⟨(abs_re_le_norm z).trans h, (abs_im_le_norm z).trans h⟩

/-- **The Gaussian bound on the strip** `max(−π, −2πa) ≤ Im w ≤ 0` (Lemma B (i)). -/
theorem n54_s_bound {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re)
    (hxi : 0 ≤ x.im) {a : ℝ} (ha : 0 ≤ a) {w : ℂ} (h0 : w.im ≤ 0) (h1 : -(2 * π * a) ≤ w.im)
    (h2 : -π ≤ w.im) :
    ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * a * w) / (-2 * π * I * x)) *
        cexp (-fadInt x w (1 / 2))‖ ≤
      Real.exp (63 * π) * Real.exp ((-(x.im * w.re ^ 2 / 2) + 2 * π * a * x.re * |w.re| +
        3 * π ^ 2 * ‖x‖) / (2 * π * ‖x‖ ^ 2)) := by
  have hpi := Real.pi_pos
  have hxr := n49_re_pos hx0 hcone
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxr1 : x.re ≤ ‖x‖ := re_le_norm x
  have hxi1 : x.im ≤ ‖x‖ := (le_abs_self _).trans (abs_im_le_norm x)
  have him : |w.im| ≤ π := abs_le.2 ⟨h2, by linarith⟩
  set Q : ℂ := -(w ^ 2 / 2) - 2 * π * I * a * w with hQ
  set t : ℂ := -2 * π * I * x with ht
  set R := w.re
  set v := w.im
  have hv2 : v ^ 2 ≤ π ^ 2 := by nlinarith
  have hav : 2 * π * a * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
  have hden : 0 < 2 * π * ‖x‖ ^ 2 := by positivity
  -- the final step shared by both halves
  have fin : ∀ (Y : ℂ) (E : ℝ), ‖cexp (-fadInt x w (1 / 2))‖ ≤ Real.exp E * ‖cexp (Y / t)‖ →
      E ≤ 63 * π →
      x.im * (Q + Y).re - x.re * (Q + Y).im ≤
        -(x.im * R ^ 2 / 2) + 2 * π * a * x.re * |R| + 3 * π ^ 2 * ‖x‖ →
      ‖cexp (Q / t) * cexp (-fadInt x w (1 / 2))‖ ≤ Real.exp (63 * π) *
        Real.exp ((-(x.im * R ^ 2 / 2) + 2 * π * a * x.re * |R| + 3 * π ^ 2 * ‖x‖) /
          (2 * π * ‖x‖ ^ 2)) := by
    intro Y E hB hE hnum
    rw [norm_mul]
    calc ‖cexp (Q / t)‖ * ‖cexp (-fadInt x w (1 / 2))‖
        ≤ ‖cexp (Q / t)‖ * (Real.exp E * ‖cexp (Y / t)‖) := by gcongr
      _ = Real.exp E * Real.exp (((Q + Y) / t).re) := by
          rw [Complex.norm_exp, Complex.norm_exp, add_div, add_re, Real.exp_add]; ring
      _ ≤ _ := by
          gcongr
          rw [ht, n54_s_re_div _ hx0]
          exact div_le_div_of_nonneg_right hnum hden.le
  rcases le_total R 0 with hR | hR
  · -- the left half: `|Li₂(−e^w)| ≤ π²/6`
    have hneg : ‖-cexp w‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hR
    have hY := n46_norm_Li2_le hneg
    rw [← n49_Li2c_eq_Li2_disc hneg] at hY
    obtain ⟨hYr, hYi⟩ := n54_s_abs_re_im_le hY
    rw [abs_le] at hYr hYi
    refine fin (Li2c (-cexp w)) (21 * π) (n49_B_left hx0 hx hcone hR him) (by linarith) ?_
    rw [add_re, add_im, hQ, n54_s_Q_re, n54_s_Q_im]
    have e1 : x.re * (R * (v + 2 * π * a)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hxr.le (mul_nonpos_of_nonpos_of_nonneg hR (by linarith))
    have e2 : x.im * v ^ 2 ≤ ‖x‖ * π ^ 2 := by
      calc x.im * v ^ 2 ≤ ‖x‖ * v ^ 2 := by gcongr
        _ ≤ ‖x‖ * π ^ 2 := by gcongr
    have e3 : x.im * (2 * π * a * v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxi hav
    have e4 : x.im * (Li2c (-cexp w)).re ≤ ‖x‖ * (π ^ 2 / 6) := by
      calc x.im * (Li2c (-cexp w)).re ≤ x.im * (π ^ 2 / 6) := by gcongr; linarith
        _ ≤ ‖x‖ * (π ^ 2 / 6) := by gcongr
    have e5 : -(x.re * (Li2c (-cexp w)).im) ≤ ‖x‖ * (π ^ 2 / 6) := by
      calc -(x.re * (Li2c (-cexp w)).im) ≤ x.re * (π ^ 2 / 6) := by nlinarith
        _ ≤ ‖x‖ * (π ^ 2 / 6) := by gcongr
    have e6 : 0 ≤ 2 * π * a * x.re * |R| := by positivity
    nlinarith
  · -- the right half: the reflected dilogarithm `n49_G`
    have hmem := n49_mem_ball_neg hR
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hL := n46_norm_Li2_le hmem
    obtain ⟨hLr, hLi⟩ := n54_s_abs_re_im_le hL
    rw [abs_le] at hLr hLi
    refine fin (n49_G w) (63 * π) (n49_B_right hx0 hx hcone hR him) le_rfl ?_
    have hGre : (Q + n49_G w).re = -(R ^ 2 - v ^ 2) + 2 * π * a * v -
        (V210.Li2 (-cexp (-w))).re - π ^ 2 / 6 := by
      rw [add_re, hQ, n54_s_Q_re, n49_G]
      have : ((π : ℂ) ^ 2 / 6).re = π ^ 2 / 6 := by
        rw [show (π : ℂ) ^ 2 / 6 = ((π ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
      simp only [sub_re, neg_re, div_re, sq, mul_re, mul_im]
      simp; ring
    have hGim : (Q + n49_G w).im = -(2 * R * v) - 2 * π * a * R -
        (V210.Li2 (-cexp (-w))).im := by
      rw [add_im, hQ, n54_s_Q_im, n49_G]
      have : ((π : ℂ) ^ 2 / 6).im = 0 := by
        rw [show (π : ℂ) ^ 2 / 6 = ((π ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring, ofReal_im]
      simp only [sub_im, neg_im, this]
      simp [sq]; ring
    rw [hGre, hGim, abs_of_nonneg hR]
    have e1 : x.re * (R * v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hxr.le (mul_nonpos_of_nonneg_of_nonpos hR h0)
    have e2 : x.im * v ^ 2 ≤ ‖x‖ * π ^ 2 := by
      calc x.im * v ^ 2 ≤ ‖x‖ * v ^ 2 := by gcongr
        _ ≤ ‖x‖ * π ^ 2 := by gcongr
    have e3 : x.im * (2 * π * a * v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxi hav
    have e4 : -(x.im * (V210.Li2 (-cexp (-w))).re) ≤ ‖x‖ * (π ^ 2 / 6) := by
      calc -(x.im * (V210.Li2 (-cexp (-w))).re) ≤ x.im * (π ^ 2 / 6) := by nlinarith
        _ ≤ ‖x‖ * (π ^ 2 / 6) := by gcongr
    have e5 : x.re * (V210.Li2 (-cexp (-w))).im ≤ ‖x‖ * (π ^ 2 / 6) := by
      calc x.re * (V210.Li2 (-cexp (-w))).im ≤ x.re * (π ^ 2 / 6) := by gcongr; linarith
        _ ≤ ‖x‖ * (π ^ 2 / 6) := by gcongr
    have e6 : 0 ≤ x.im * R ^ 2 := by positivity
    have e7 : 0 ≤ x.im * (π ^ 2 / 6) := by positivity
    nlinarith

end MockTheta.N54
