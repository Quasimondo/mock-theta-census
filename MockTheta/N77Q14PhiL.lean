module

public import MockTheta.N77M9PhiW
public import MockTheta.N77Q12Rem
import Mathlib.Tactic

/-!
# `1/Φ_b` and `H_a` off the straight rays for `Im x > 0` (for v280 Lemma P386 (2))

Notation: `x = b²`, `t = −2πix` (`Re t = 2π Im x > 0`), `w = 2πxs = its`, `ε = arg x`.

* `n77_q14_Xh s₀ x`: `x ≠ 0`, `0 < s₀ ≤ 1`, `|x| ≤ s₀/200`, `s₀|x| ≤ Im x`;
* `n77_q14_PhiW`: `|C₀e^{−v²/(2t)}(1/Φ_b)(v/(2πb))| ≤ K e^{Re(G(v)/t)}`, `G = n49_GL`, at every
  point `v` with the cone condition of v15 Lemma 1′ (`n66_cone μ t v`), `Re(v/x) ≤ 0` and
  `Re v ≤ 0` (the proof of `n77_m9_Wleft` at an arbitrary point, v15 Lemmas 1′ and 2′);
* `n77_q14_H_pt`: `|H_a(s)| ≤ K c_K(θ) exp((Re(ie^{−iε}G(w)) + 2πa Re(we^{−iε}))/|t|)` when
  moreover `−Re s ≥ |s| cos θ`; `n77_q14_good`, `n77_q14_H_diff`: no pole of `1/Φ_b` at `bs` for
  `Re w ≤ 0`, and holomorphy of `H_a` there.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N39 MockTheta.N49
  MockTheta.N54 MockTheta.N62 MockTheta.N66 MockTheta.N67 MockTheta.N69 MockTheta.V189

/-- The hypotheses on `x` in the upper half-plane. -/
def n77_q14_Xh (s0 : ℝ) (x : ℂ) : Prop :=
  x ≠ 0 ∧ 0 < s0 ∧ s0 ≤ 1 ∧ ‖x‖ ≤ s0 / 200 ∧ s0 * ‖x‖ ≤ x.im

variable {s0 μ : ℝ} {x : ℂ}

lemma n77_q14_Xh_im (hx : n77_q14_Xh s0 x) : 0 < x.im :=
  lt_of_lt_of_le (mul_pos hx.2.1 (norm_pos_iff.2 hx.1)) hx.2.2.2.2

lemma n77_q14_Xh_small (hx : n77_q14_Xh s0 x) : ‖x‖ ≤ 1 / 200 :=
  hx.2.2.2.1.trans (by linarith [hx.2.2.1])

lemma n77_q14_Xh_t_le (hx : n77_q14_Xh s0 x) : ‖n62_s_t x‖ ≤ 1 / 30 := by
  rw [n62_s_norm_t]
  have := n77_q14_Xh_small hx
  have hpi := Real.pi_lt_d2
  nlinarith [norm_nonneg x]

lemma n77_q14_nome (hx : n77_q14_Xh s0 x) :
    Real.exp (-(π * x.im / Complex.normSq x)) ≤ 1 / 2 := by
  have hx0 := hx.1
  have hn := norm_pos_iff.2 hx0
  have hns : Complex.normSq x = ‖x‖ ^ 2 := Complex.normSq_eq_norm_sq x
  have h1 : 1 ≤ π * x.im / Complex.normSq x := by
    rw [hns, le_div_iff₀ (by positivity)]
    have h2 := hx.2.2.2.2
    have h3 := hx.2.2.2.1
    have hs := hx.2.2.1
    have hpi := Real.pi_gt_three
    have h4 : ‖x‖ ^ 2 ≤ ‖x‖ * (s0 / 200) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left h3 hn.le
    have h5 : ‖x‖ * (s0 / 200) ≤ x.im / 200 := by nlinarith
    nlinarith [n77_q14_Xh_im hx]
  calc Real.exp (-(π * x.im / Complex.normSq x)) ≤ Real.exp (-1) :=
        Real.exp_le_exp.2 (by linarith)
    _ ≤ 1 / 2 := by
        have := Real.exp_one_gt_d9
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith

/-- The dual product for `Im x > 0` at a point with `Re(v/x) ≤ 0`. -/
lemma n77_q14_dual (hx : n77_q14_Xh s0 x) {v : ℂ} (hv : (v / x).re ≤ 0) :
    Real.exp (-2) ≤
      ‖qPochhammerInf (-cexp (-(π * I / x)) * cexp (v / x)) (cexp (-(2 * π * I / x)))‖ ∧
    ‖qPochhammerInf (-cexp (-(π * I / x)) * cexp (v / x)) (cexp (-(2 * π * I / x)))‖ ≤
      Real.exp 1 := by
  have hd := n77_q14_nome hx
  have hi := n77_q14_Xh_im hx
  have ha : ‖-cexp (-(π * I / x)) * cexp (v / x)‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_neg, show -(π * I / x) = ((-π : ℝ) : ℂ) * I / x by push_cast; ring,
      n66_norm_exp_I_div, Complex.norm_exp]
    have : Real.exp (v / x).re ≤ 1 := Real.exp_le_one_iff.2 hv
    have e : -π * x.im / Complex.normSq x = -(π * x.im / Complex.normSq x) := by ring
    rw [e]
    nlinarith [Real.exp_pos (-(π * x.im / Complex.normSq x)), Real.exp_pos (v / x).re]
  have hq : ‖cexp (-(2 * π * I / x))‖ ≤ 1 / 2 := by
    rw [show -(2 * π * I / x) = ((-(2 * π)) : ℝ) * I / x by push_cast; ring, n66_norm_exp_I_div]
    refine le_trans (Real.exp_le_exp.2 ?_) hd
    rw [show -(2 * π) * x.im / Complex.normSq x = -(2 * (π * x.im / Complex.normSq x)) by ring]
    have : 0 ≤ π * x.im / Complex.normSq x :=
      div_nonneg (mul_nonneg Real.pi_pos.le hi.le) (Complex.normSq_nonneg _)
    linarith
  constructor
  · have := norm_qPochhammerInf_ge_exp_of_le ha (by norm_num) hq (by norm_num)
    norm_num at this ⊢; exact this
  · have := norm_qPochhammerInf_le_exp_of_le ha hq (by norm_num)
    norm_num at this ⊢; exact this

/-- The `q`-product by Lemma 1′ at a point `v` with the cone condition. -/
lemma n77_q14_qprod (hx : n77_q14_Xh s0 x) (hμ : 0 < μ) {v : ℂ}
    (hc : n66_cone μ (n62_s_t x) v) :
    ∃ E : ℂ, ‖E‖ ≤ n77_m9_WB0 μ s0 ∧
      qPochhammerInf (-cexp (v - n62_s_t x / 2)) (cexp (-n62_s_t x)) =
      cexp (-(Li2c (-cexp v) / n62_s_t x) + E) := by
  have hpi := Real.pi_pos
  have hi := n77_q14_Xh_im hx
  have hre : 0 < (n62_s_t x).re := by rw [n66_t_re]; exact mul_pos (by positivity) hi
  have hle : (n62_s_t x).re ≤ 1 :=
    (re_le_norm _).trans ((n77_q14_Xh_t_le hx).trans (by norm_num))
  have h2 : s0 * ‖n62_s_t x‖ ≤ (n62_s_t x).re := by
    rw [n62_s_norm_t, n66_t_re]; have := hx.2.2.2.2; nlinarith
  obtain ⟨E, hE, -, hq⟩ := n66_lemma1 hμ hre hc
  exact ⟨E, hE.trans (n77_m9_W_bound_le hμ hx.2.1 hre hle h2), hq⟩

lemma n77_q14_w_div (hx0 : x ≠ 0) (v : ℂ) : 2 * π * z9_b x * (v / (2 * π * z9_b x)) = v := by
  have hb := n77_q12_b_ne hx0
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp

lemma n77_q14_y_div_b (hx0 : x ≠ 0) (v : ℂ) : 2 * π * (v / (2 * π * z9_b x)) / z9_b x = v / x := by
  have hb := n77_q12_b_ne hx0
  have hb2 : z9_b x ^ 2 = x := n77_q12_b_sq hx0
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  calc 2 * π * (v / (2 * π * z9_b x)) / z9_b x = v / z9_b x ^ 2 := by field_simp
    _ = v / x := by rw [hb2]

/-- **`1/Φ_b` at a point** `v`: `(1/Φ_b)(v/(2πb)) = e^{Li₂(−e^v)/t + E}·D`. -/
theorem n77_q14_Psi_form (hx : n77_q14_Xh s0 x) (hμ : 0 < μ) {v : ℂ}
    (hc : n66_cone μ (n62_s_t x) v) (hv : (v / x).re ≤ 0) :
    ∃ E D : ℂ, ‖E‖ ≤ n77_m9_WB0 μ s0 ∧ Real.exp (-2) ≤ ‖D‖ ∧ ‖D‖ ≤ Real.exp 2 ∧
      n34_e_iPhi x (v / (2 * π * z9_b x)) =
        cexp (Li2c (-cexp v) / n62_s_t x + E) * D := by
  set y := v / (2 * π * z9_b x)
  have hi := n77_q14_Xh_im hx
  obtain ⟨E, hE, hq⟩ := n77_q14_qprod hx hμ hc
  obtain ⟨hd1, hd2⟩ := n77_q14_dual hx hv
  have hN : z9_N x y = qPochhammerInf (-cexp (v - n62_s_t x / 2)) (cexp (-n62_s_t x)) := by
    unfold z9_N z9_aN z9_Q
    congr 1
    · rw [neg_mul, ← Complex.exp_add, n77_q14_w_div hx.1]
      congr 2; rw [n62_s_t]; ring
    · rw [n62_s_t]; congr 1; ring
  have hD : z9_D x y = qPochhammerInf (-cexp (-(π * I / x)) * cexp (v / x))
      (cexp (-(2 * π * I / x))) := by
    unfold z9_D z9_aD z9_Qt
    rw [n77_q14_y_div_b hx.1]
  have hN0 : z9_N x y ≠ 0 := by rw [hN, hq]; exact Complex.exp_ne_zero _
  have hpsi := n34_e_iPhi_upper hi hN0
  refine ⟨-E, z9_D x y, by rwa [norm_neg], ?_, ?_, ?_⟩
  · rw [hD]; exact hd1
  · rw [hD]; exact hd2.trans (Real.exp_le_exp.2 (by norm_num))
  · rw [hpsi, z9_Phi, inv_div, hN, hq, div_eq_mul_inv, ← Complex.exp_neg, mul_comm]
    congr 2; ring

/-- **The `Φ_b` bound at a point** (v15 Lemmas 1′ and 2′): for `Im x > 0` and `v` with the cone
condition, `Re(v/x) ≤ 0` and `Re v ≤ 0`, `|C₀e^{−v²/(2t)}(1/Φ_b)(v/(2πb))| ≤ K e^{Re(G(v)/t)}`. -/
theorem n77_q14_PhiW (hx : n77_q14_Xh s0 x) (hμ : 0 < μ) {v : ℂ}
    (hc : n66_cone μ (n62_s_t x) v) (hv : (v / x).re ≤ 0) (hre : v.re ≤ 0) :
    ‖n62_s_C0 x * cexp (-(v ^ 2 / (2 * n62_s_t x))) * n34_e_iPhi x (v / (2 * π * z9_b x))‖ ≤
      n77_m9_WK μ s0 * Real.exp ((n49_GL v / n62_s_t x).re) := by
  obtain ⟨E, D, hE, -, hD2, hPsi⟩ := n77_q14_Psi_form hx hμ hc hv
  have ht := n62_s_t_ne hx.1
  have hL := n66_Li2_eq hre
  have hkey : n62_s_C0 x * cexp (-(v ^ 2 / (2 * n62_s_t x))) *
      n34_e_iPhi x (v / (2 * π * z9_b x)) =
      cexp (n49_GL v / n62_s_t x + (n62_s_t x / 24 + E)) * (D / ((√2 : ℝ) : ℂ)) := by
    rw [hPsi, n62_s_C0, hL]
    have he : (π : ℂ) ^ 2 / (12 * n62_s_t x) + n62_s_t x / 24 + -(v ^ 2 / (2 * n62_s_t x)) +
        (V210.Li2 (-cexp v) / n62_s_t x + E) = n49_GL v / n62_s_t x + (n62_s_t x / 24 + E) := by
      simp only [n49_GL]; field_simp; ring
    rw [← he]
    simp only [Complex.exp_add]
    ring
  rw [hkey, norm_mul]
  have hB : 0 ≤ n77_m9_WB0 μ s0 :=
    div_nonneg zero_le_one (mul_pos (n66_c_pos hμ) hx.2.1).le
  have ht24 : ‖n62_s_t x / 24‖ ≤ 1 :=
    n62_s_norm_t_div ((n77_q14_Xh_small hx).trans (by norm_num))
  have hb := n49_norm_exp_le_of (a := n49_GL v / n62_s_t x + (n62_s_t x / 24 + E))
    (b := n49_GL v / n62_s_t x) (E := n62_s_t x / 24 + E) rfl (M := 1 + n77_m9_WB0 μ s0)
    ((norm_add_le _ _).trans (by linarith))
  rw [Complex.norm_exp (n49_GL v / n62_s_t x)] at hb
  have hs : ‖D / ((√2 : ℝ) : ℂ)‖ ≤ Real.exp 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 two_pos)]
    have : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    exact (div_le_self (norm_nonneg _) this).trans hD2
  calc ‖cexp (n49_GL v / n62_s_t x + (n62_s_t x / 24 + E))‖ * ‖D / ((√2 : ℝ) : ℂ)‖
      ≤ (Real.exp (1 + n77_m9_WB0 μ s0) * Real.exp ((n49_GL v / n62_s_t x).re)) *
          Real.exp 2 := by gcongr
    _ = Real.exp (3 + n77_m9_WB0 μ s0) * Real.exp ((n49_GL v / n62_s_t x).re) := by
        rw [mul_comm _ (Real.exp 2), ← mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
        unfold n77_m9_WK
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le

/-- `|1/(1 + e^{2πs})| ≤ c_K(θ)` when `−Re s ≥ |s| cos θ`. -/
lemma n77_q14_kern {θ : ℝ} (hθ : 0 < Real.cos θ) {s : ℂ} (hs : ‖s‖ * Real.cos θ ≤ -s.re) :
    ‖(1 + cexp (2 * π * s))⁻¹‖ ≤ n77_m9_cK θ := by
  have h := n77_q12_kern hθ (s := -s) (by rw [norm_neg, neg_re]; exact hs)
  have e : cexp (2 * π * -s) / (1 + cexp (2 * π * -s)) = (1 + cexp (2 * π * s))⁻¹ := by
    have h1 : cexp (2 * π * s) ≠ 0 := Complex.exp_ne_zero _
    rw [show (2 * π * -s : ℂ) = -(2 * π * s) by ring, Complex.exp_neg]
    field_simp
    ring
  rwa [e] at h

/-- **No pole of `1/Φ_b`** at `bs` when `Re w ≤ 0`, `Im x > 0`. -/
theorem n77_q14_good (hx0 : x ≠ 0) (him : 0 < x.im) {s : ℂ} (h : (2 * π * x * s).re ≤ 0) :
    n29_good x (z9_b x * s) := by
  intro m n hmn
  have hpi := Real.pi_pos
  have hw : 2 * π * x * s = -(I * π * (2 * m + 1)) - 2 * π * I * x * (n + 1 / 2) := by
    rw [← n77_q12_b_sq hx0, show 2 * π * z9_b x ^ 2 * s = 2 * π * z9_b x * (z9_b x * s) by ring,
      hmn]
    have hb := n77_q12_b_ne hx0
    field_simp; ring_nf
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hre : (2 * π * x * s).re = 2 * π * x.im * (n + 1 / 2) := by
    rw [hw]; simp
  rw [hre] at h
  have : 0 < 2 * π * x.im * (n + 1 / 2) := by positivity
  linarith

/-- **The pointwise bound for `H_a`** for `Im x > 0` at a point `s` with `w = 2πxs` satisfying
the hypotheses of `n77_q14_PhiW` and `−Re s ≥ |s| cos θ`. -/
theorem n77_q14_H_pt (hx : n77_q14_Xh s0 x) (hμ : 0 < μ) {θ : ℝ} (hθ : 0 < Real.cos θ) {s : ℂ}
    (hs : ‖s‖ * Real.cos θ ≤ -s.re) (hc : n66_cone μ (n62_s_t x) (2 * π * x * s))
    (hre : (2 * π * x * s).re ≤ 0) (a : ℝ) :
    ‖n77_m9_H x a s‖ ≤ n77_m9_WK μ s0 * n77_m9_cK θ *
      Real.exp (((I * cexp (-((arg x : ℂ) * I)) * n49_GL (2 * π * x * s)).re +
        2 * π * a * (2 * π * x * s * cexp (-((arg x : ℂ) * I))).re) / ‖n62_s_t x‖) := by
  have hpi := Real.pi_pos
  have hx0 := hx.1
  have hv : (2 * π * x * s / x).re ≤ 0 := by
    rw [show 2 * π * x * s / x = ((2 * π : ℝ) : ℂ) * s by field_simp; push_cast; ring,
      re_ofReal_mul]
    have := norm_nonneg s
    nlinarith [mul_nonneg this hθ.le]
  have hΦ := n77_q14_PhiW hx hμ hc hv hre
  rw [n77_q12_w_div hx0] at hΦ
  have hsplit : n77_m9_H x a s = (I * cexp (-(π * I * (a : ℂ)))) *
      (n62_s_C0 x * cexp (-((2 * π * x * s) ^ 2 / (2 * n62_s_t x))) *
        n34_e_iPhi x (z9_b x * s)) * cexp (2 * π * a * s) * (1 + cexp (2 * π * s))⁻¹ := by
    unfold n77_m9_H
    rw [← n62_s_gauss hx0 s, Complex.exp_add]
    ring
  have hI : ‖I * cexp (-(π * I * (a : ℂ)))‖ = 1 := by
    rw [norm_mul, norm_I, one_mul, Complex.norm_exp]; simp
  have hE : ‖cexp (2 * π * a * s)‖ = Real.exp (2 * π * a * s.re) := by
    rw [Complex.norm_exp]; congr 1
    rw [show (2 * π * a * s : ℂ) = ((2 * π * a : ℝ) : ℂ) * s by push_cast; ring, re_ofReal_mul]
  obtain ⟨r1, r2⟩ := n77_q12_re_t hx0 (n49_GL (2 * π * x * s)) s
  have hk := n77_q14_kern hθ hs
  have hK0 : 0 ≤ n77_m9_WK μ s0 := (Real.exp_pos _).le
  rw [hsplit, norm_mul, norm_mul, norm_mul, hI, one_mul, hE]
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  have e : Real.exp (((I * cexp (-((arg x : ℂ) * I)) * n49_GL (2 * π * x * s)).re +
        2 * π * a * (2 * π * x * s * cexp (-((arg x : ℂ) * I))).re) / ‖n62_s_t x‖) =
      Real.exp ((n49_GL (2 * π * x * s) / n62_s_t x).re) * Real.exp (2 * π * a * s.re) := by
    rw [← Real.exp_add, r1, r2]; congr 1; field_simp
  rw [e]
  calc _ ≤ n77_m9_WK μ s0 * Real.exp ((n49_GL (2 * π * x * s) / n62_s_t x).re) *
        Real.exp (2 * π * a * s.re) * n77_m9_cK θ := by gcongr
    _ = _ := by ring

/-- `G = n49_GL` with `Li2c` for `Re w ≤ 0`. -/
lemma n77_q14_GL_eq {w : ℂ} (hw : w.re ≤ 0) :
    n49_GL w = -(w ^ 2 / 2) + Li2c (-cexp w) + (π : ℂ) ^ 2 / 12 := by
  rw [n49_GL, n66_Li2_eq hw]; ring

/-- The exponent of `n77_q14_H_pt` is `ψ_L(ε, a, w)` for `Re w ≤ 0`. -/
lemma n77_q14_psiL_eq {w : ℂ} (hw : w.re ≤ 0) (a : ℝ) :
    (I * cexp (-((arg x : ℂ) * I)) * n49_GL w).re +
      2 * π * a * (w * cexp (-((arg x : ℂ) * I))).re = n77_q9_psiL (arg x) a w := by
  rw [n77_q14_GL_eq hw]; rfl

/-- **`H_a` is holomorphic** at `s` with `Re w ≤ 0` and `Re s ≠ 0` or `s = 0`, `Im x > 0`. -/
theorem n77_q14_H_diff (hx0 : x ≠ 0) (him : 0 < x.im) {s : ℂ} (h : (2 * π * x * s).re ≤ 0)
    (hs : s.re ≠ 0 ∨ s = 0) (a : ℝ) : DifferentiableAt ℂ (n77_m9_H x a) s :=
  n77_q12_H_diff (Or.inr him.ne') (n77_q14_good hx0 him h) hs a

end MockTheta.N77
