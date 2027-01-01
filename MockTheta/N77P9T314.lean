module

public import MockTheta.N77P9EL
public import MockTheta.N77P9P384b
public import MockTheta.N77KThm
public import MockTheta.N76HZ1
public import MockTheta.N76HCor136
import Mathlib.Tactic

/-!
# v279 Theorem 314 for `0.14 ≤ a ≤ 1` and `60° ≤ arg x ≤ ε_max < 90°`

The saddle point method (`n77_p9_engine`, the N76 engine on the sector `|arg x| ≤ ε_max`) on the
horizontal line `Im w = η₀(a)` through `w₀ = log W₀`, with condition (L1) from Lemma P384
(`n77_p9_lemmaP384`) for `0.14 ≤ a < 1`; at `a = 1` (`W₀ = φ⁻¹`, `w₀` real) the line is the
real axis, where `D` is real and `Re D ≤ −(r − r₀)²/2` (`V″ ≤ −1`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N51 MockTheta.N53
  MockTheta.N67 MockTheta.N76

/-- `W₀(a)`: `n46_W a` for `a < 1` and the analytic branch `n76_h_W1 a` (`= φ⁻¹` at `a = 1`)
otherwise. -/
def n77_p9_W0 (a : ℝ) : ℂ := if a < 1 then n46_W a else n76_h_W1 a

/-- The horizontal line through `log W` as a contour of the engine, when (L1) holds on it. -/
lemma n77_p9_hpath {a c : ℝ} {x W : ℂ} (hη0 : 0 ≤ (Complex.log W).im)
    (hηπ : (Complex.log W).im < π)
    (hg : ∀ w : ℂ, w.im = (Complex.log W).im → n76_h_good a c x (Complex.log W) w) :
    n77_p9_e_path a c x 10 (1 / 50) 1 W (-1) := by
  set w₀ := Complex.log W
  set p : ℕ → ℂ := fun i ↦ w₀ + (((2 * (i : ℝ) - 1) * (1 / 50) : ℝ) : ℂ) with hp
  have hpim : ∀ i, (p i).im = w₀.im := fun i ↦ by simp [p]
  refine ⟨1, 0, p, le_rfl, zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [p]; push_cast; ring
  · simp only [p]; push_cast; ring
  · rw [hpim]; exact hη0
  · rw [hpim]; exact hηπ
  · intro i hi
    have e : p i - w₀ = (((2 * (i : ℝ) - 1) * (1 / 50) : ℝ) : ℂ) := by simp only [p]; ring
    rw [e, Complex.norm_real]
    interval_cases i <;> norm_num
  · intro i hi τ _
    apply hg
    simp [hpim]
  · intro r _
    exact ⟨hg _ (by simp [hpim]), hg _ (by simp [hpim])⟩
  · intro i hi hij
    omega
  · intro r hr
    have e0 : p 0 - r - w₀ = ((-(1 / 50) - r : ℝ) : ℂ) := by simp only [p]; push_cast; ring
    have e1 : p 1 + r - w₀ = ((1 / 50 + r : ℝ) : ℂ) := by simp only [p]; push_cast; ring
    rw [e0, e1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    constructor <;> linarith

/-- (L1) on the line `Im w = η₀(a)` for `0.14 ≤ a < 1`, `60° ≤ arg x ≤ 90°` (Lemma P384). -/
lemma n77_p9_good_line {a : ℝ} (h0 : 7 / 50 ≤ a) (h1 : a < 1) {x : ℂ} (hx0 : x ≠ 0)
    (hε1 : π / 3 ≤ arg x) (hε2 : arg x ≤ π / 2) (w : ℂ)
    (hw : w.im = (Complex.log (n46_W a)).im) :
    n76_h_good a (1 / 12000) x (Complex.log (n46_W a)) w := by
  have ha0 : 0 < a := by linarith
  have hη0 := n53_vv_eta0_pos ha0 h1
  have hηπ := n53_vv_eta0_lt ha0 h1
  have him : (Complex.log (n46_W a)).im = n46_eta0 a := by simp [n46_eta0, Complex.log_im]
  rw [him] at hw
  have hwv : w = n53_vc_vt w.re (n46_eta0 a) := by
    apply Complex.ext <;> simp [n53_vc_vt, hw]
  refine ⟨by linarith, by linarith, fun h ↦ absurd h (by linarith), ?_⟩
  rw [n76_h_kt hx0, mul_comm, n76_E_eq, n76_h_gV_eq, neg_le_neg_iff]
  have := n77_p9_lemmaP384 h0 h1 hε1 hε2 w.re
  rw [← hwv] at this
  exact this

/-- `W₀(1) = n76_h_W1 1` is real and positive. -/
lemma n77_p9_W1_one : (n76_h_W1 1).im = 0 ∧ 0 < (n76_h_W1 1).re := by
  obtain ⟨-, -, hW, -, hpos⟩ := n77_kk_good_W1 (a := 1) (by norm_num) le_rfl
  have he : cexp (-(2 * π * ((1 : ℝ) : ℂ) * I)) = 1 := by
    rw [show -(2 * π * ((1 : ℝ) : ℂ) * I) = ((-1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-1)
  rw [he] at hW
  set W := n76_h_W1 1
  have hi := congrArg Complex.im hW
  have hr := congrArg Complex.re hW
  simp only [sq, add_im, mul_im, add_re, mul_re, one_im, one_re] at hi hr
  have hq : W.im = 0 := by
    have h2 : W.im * (2 * W.re + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · have : W.re = -1 / 2 := by linarith
      rw [this] at hr
      nlinarith [sq_nonneg W.im]
  refine ⟨hq, ?_⟩
  rcases hpos with h | h
  · exact h
  · rw [hq] at h; exact absurd h (lt_irrefl 0)

/-- `Re V₁(r) − Re V₁(r₁) ≤ −(r − r₁)²/2` on the real line at the critical point `r₁`. -/
lemma n77_p9_concave1 {r1 : ℝ} (hc : -r1 - Real.log (1 + Real.exp r1) = 0) (r : ℝ) :
    (n53_V 1 (r : ℂ)).re - (n53_V 1 (r1 : ℂ)).re ≤ -((r - r1) ^ 2 / 2) := by
  set g : ℝ → ℝ := fun r ↦ (n53_V 1 (r : ℂ)).re + (r - r1) ^ 2 / 2 with hg
  have hd : ∀ y, HasDerivAt g (-Real.log (1 + Real.exp y) - r1) y := by
    intro y
    have h1 := n53_vc_hasDerivAt_reV_real 1 y
    have h2 : HasDerivAt (fun r : ℝ ↦ (r - r1) ^ 2 / 2) (y - r1) y := by
      have := (((hasDerivAt_id y).sub_const r1).pow 2).div_const 2
      refine this.congr_deriv ?_
      simp only [id]; norm_num
    convert h1.add h2 using 1; ring
  have hsign : ∀ y, (-Real.log (1 + Real.exp y) - r1 ≤ 0 ↔ r1 ≤ y) := by
    intro y
    constructor
    · intro h
      by_contra hy
      push Not at hy
      have : Real.log (1 + Real.exp y) < Real.log (1 + Real.exp r1) :=
        Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_exp.2 hy])
      linarith
    · intro hy
      have : Real.log (1 + Real.exp r1) ≤ Real.log (1 + Real.exp y) :=
        Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.2 hy])
      linarith
  have hcont : Continuous g := continuous_iff_continuousAt.2 fun y ↦ (hd y).continuousAt
  have key : g r ≤ g r1 := by
    rcases le_total r1 r with h | h
    · have hA : AntitoneOn g (Icc r1 r) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn
          (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
        rw [interior_Icc] at hy
        rw [(hd y).deriv]
        exact (hsign y).2 hy.1.le
      exact hA ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    · have hM : MonotoneOn g (Icc r r1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn
          (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
        rw [interior_Icc] at hy
        rw [(hd y).deriv]
        have : Real.log (1 + Real.exp y) ≤ Real.log (1 + Real.exp r1) :=
          Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.2 hy.2.le])
        linarith
      exact hM ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  simp only [g, sub_self] at key
  linarith

/-- (L1) on the real axis at `a = 1` for `60° ≤ arg x ≤ 90°` (`D` real, `Re D ≤ −d²/2`). -/
lemma n77_p9_good_one {x : ℂ} (hx0 : x ≠ 0) (hε1 : π / 3 ≤ arg x) (hε2 : arg x ≤ π / 2)
    (w : ℂ) (hw : w.im = (Complex.log (n76_h_W1 1)).im) :
    n76_h_good 1 (1 / 12000) x (Complex.log (n76_h_W1 1)) w := by
  have hpi := Real.pi_pos
  obtain ⟨hi, hr⟩ := n77_p9_W1_one
  obtain ⟨-, -, -, -, hVp⟩ := n76_h_W1_facts (a := 1) (by norm_num) le_rfl
  set W := n76_h_W1 1
  have hWr : W = ((W.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi])
  set r1 := Real.log W.re
  have hlog : Complex.log W = (r1 : ℂ) := by
    conv_lhs => rw [hWr]
    exact (Complex.ofReal_log hr.le).symm
  rw [hlog] at hw hVp ⊢
  have hw0 : w.im = 0 := by rw [hw]; simp
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, w = r := ⟨w.re, Complex.ext (by simp) (by simp [hw0])⟩
  have hc : -r1 - Real.log (1 + Real.exp r1) = 0 := by
    have := congrArg Complex.re hVp
    rw [n53_vc_Vp_re, zero_re, Complex.ofReal_re, ← Complex.ofReal_exp, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    exact this
  refine ⟨by rw [hw0]; linarith, by rw [hw0]; linarith, fun h ↦ absurd h (by rw [hw0]; linarith),
    ?_⟩
  rw [n76_h_kt hx0, mul_comm, n76_E_eq, n76_h_gV_eq, n76_im_rot, neg_le_neg_iff]
  have hDi : (n53_V 1 (r : ℂ) - n53_V 1 (r1 : ℂ)).im = 0 := by
    rw [sub_im, n53_vc_C5_im, n53_vc_C5_im]; ring
  have hDr := n77_p9_concave1 hc r
  rw [hDi, sub_re]
  have hn : ‖(r : ℂ) - (r1 : ℂ)‖ = |r - r1| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hn]
  have hm : min (|r - r1| ^ 2) |r - r1| ≤ (r - r1) ^ 2 := by
    rw [sq_abs]; exact min_le_left _ _
  have hs : 1 / 2 ≤ Real.sin (arg x) := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hε2 (by linarith)
  have hm0 : 0 ≤ min (|r - r1| ^ 2) |r - r1| := le_min (by positivity) (abs_nonneg _)
  nlinarith [sq_nonneg (r - r1)]

/-- `η₀(a) ≤ π − 2/25` for `0.14 ≤ a < 1`. -/
lemma n77_p9_eta0_le {a : ℝ} (h0 : 7 / 50 ≤ a) (h1 : a < 1) : n46_eta0 a ≤ π - 2 / 25 := by
  have hpi3 := Real.pi_gt_three
  have ha0 : 0 < a := by linarith
  obtain ⟨hq, hW⟩ := n77_p9_W_link ha0 h1
  have hxle := n77_p9_x_le h0 h1
  set x := ‖n46_W a‖ ^ 2
  have hx0 : 0 < x := n77_p9_x_pos hq
  unfold n46_eta0
  rw [← hW]
  set u := n77_p9_u x
  set v := n77_p9_v x
  have hre : (n77_p9_W x).re = u := by simp [n77_p9_W, u]
  have him : (n77_p9_W x).im = v := by simp [n77_p9_W, v]
  have hv : 0 < v := Real.sqrt_pos.2 hq
  have hv2 : v ^ 2 = x - u ^ 2 := Real.sq_sqrt hq.le
  rcases le_or_gt 0 u with hu | hu
  · have : arg (n77_p9_W x) ≤ π / 2 :=
      Complex.arg_le_pi_div_two_iff.2 (Or.inl (by rw [hre]; exact hu))
    linarith
  · rw [Complex.arg_of_re_neg_of_im_nonneg (by rw [hre]; exact hu) (by rw [him]; exact hv.le),
      neg_im, him, neg_div, Real.arcsin_neg]
    have hux := n77_p9_ux hx0
    have hpos : 0 < x ^ 2 + x - 1 := by nlinarith
    have hpoly : 26 / 25 * (x ^ 2 + x - 1) ^ 2 ≤ 4 * x ^ 3 := by
      nlinarith [mul_pos hpos hpos, mul_pos hx0 hpos, sq_nonneg (x - 1)]
    have hu2 : u ^ 2 / 25 ≤ v ^ 2 := by
      have h4 : 4 * u ^ 2 * x ^ 2 = (x ^ 2 + x - 1) ^ 2 := by nlinarith
      have : 26 / 25 * (4 * u ^ 2 * x ^ 2) ≤ 4 * x * x ^ 2 := by rw [h4]; nlinarith
      have : 26 / 25 * u ^ 2 ≤ x := by
        have hx2 : 0 < 4 * x ^ 2 := by positivity
        nlinarith
      linarith
    have hWn : ‖n77_p9_W x‖ ^ 2 = x := n77_p9_W_norm hq
    have hWp : 0 < ‖n77_p9_W x‖ :=
      norm_pos_iff.2 fun h ↦ by rw [h, norm_zero] at hWn; linarith
    have hs : 2 / 25 ≤ v / ‖n77_p9_W x‖ := by
      rw [le_div_iff₀ hWp]
      nlinarith
    have hsin : Real.sin (2 / 25) ≤ 2 / 25 := Real.sin_le (by norm_num)
    have h1 : 2 / 25 ≤ Real.arcsin (2 / 25) := by
      have := Real.monotone_arcsin hsin
      rwa [Real.arcsin_sin (by linarith) (by linarith)] at this
    have := Real.monotone_arcsin hs
    linarith

/-- `‖log W‖ ≤ 10` when `|W|·|1 + W| = 1`. -/
lemma n77_p9_logW_le {W : ℂ} (h : ‖W‖ * ‖1 + W‖ = 1) : ‖Complex.log W‖ ≤ 10 := by
  have hpi4 := Real.pi_lt_four
  have hW0 : 0 < ‖W‖ := by
    rcases (norm_nonneg W).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h; simp at h
  have hup : ‖1 + W‖ ≤ 1 + ‖W‖ := (norm_add_le _ _).trans (by simp)
  have hlo : ‖W‖ - 1 ≤ ‖1 + W‖ := by
    have := norm_sub_norm_le W (-1)
    simp only [norm_neg, norm_one, sub_neg_eq_add] at this
    rw [add_comm]; exact this
  have hW2 : ‖W‖ ≤ 2 := by nlinarith
  have hW3 : 1 / 3 ≤ ‖W‖ := by nlinarith
  have hl1 : Real.log ‖W‖ ≤ 1 := by
    have := Real.log_le_sub_one_of_pos hW0; linarith
  have hl2 : -2 ≤ Real.log ‖W‖ := by
    have h3 : Real.log ‖W‖⁻¹ ≤ ‖W‖⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hW0)
    rw [Real.log_inv] at h3
    have : ‖W‖⁻¹ ≤ 3 := by
      rw [inv_le_comm₀ hW0 (by norm_num)]; linarith
    linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  have := Complex.abs_arg_le_pi W
  have : |Real.log ‖W‖| ≤ 2 := abs_le.2 ⟨hl2, by linarith⟩
  linarith

/-- The facts on `W₀ = n77_p9_W0 a` used by the engine, and the line as its contour. -/
lemma n77_p9_W0_facts {a : ℝ} (h0 : 7 / 50 ≤ a) (h1 : a ≤ 1) :
    n77_kk_good a (n77_p9_W0 a) ∧
    n77_p9_W0 a ≠ 0 ∧ 0 ≤ (n77_p9_W0 a).im ∧ 1 + n77_p9_W0 a ≠ 0 ∧ 1 + 2 * n77_p9_W0 a ≠ 0 ∧
      n53_vc_Vp a (Complex.log (n77_p9_W0 a)) = 0 ∧ ‖Complex.log (n77_p9_W0 a)‖ ≤ 10 ∧
      |(Complex.log (n77_p9_W0 a)).im| ≤ π - 2 * (1 / 25) ∧
      ∀ x : ℂ, x ≠ 0 → π / 3 ≤ arg x → arg x ≤ π / 2 →
        n77_p9_e_path a (1 / 12000) x 10 (1 / 50) 1 (n77_p9_W0 a) (-1) := by
  have hpi3 := Real.pi_gt_three
  rcases h1.lt_or_eq with h1 | rfl
  · have ha0 : 0 < a := by linarith
    have hW : n77_p9_W0 a = n46_W a := by simp [n77_p9_W0, h1]
    rw [hW]
    have him : (Complex.log (n46_W a)).im = n46_eta0 a := by simp [n46_eta0, Complex.log_im]
    have hη0 := n53_vv_eta0_pos ha0 h1
    have hηπ := n53_vv_eta0_lt ha0 h1
    have hηle := n77_p9_eta0_le h0 h1
    obtain ⟨f1, f2, f3, f4, f5⟩ := n76_h_W_facts ha0 h1
    refine ⟨n77_kk_good_W ha0 h1, f1, f2, f3, f4, f5, n77_p9_logW_le (n46_norm_W_mul a), ?_,
      fun x hx0 hε1 hε2 ↦ ?_⟩
    · rw [him, abs_of_pos hη0]; linarith
    · exact n77_p9_hpath (by rw [him]; exact hη0.le) (by rw [him]; exact hηπ)
        (n77_p9_good_line h0 h1 hx0 hε1 hε2)
  · have hW : n77_p9_W0 1 = n76_h_W1 1 := by simp [n77_p9_W0]
    rw [hW]
    obtain ⟨hi, hr⟩ := n77_p9_W1_one
    have hg := n77_kk_good_W1 (a := 1) (by norm_num) le_rfl
    obtain ⟨f1, f2, f3, f4, f5⟩ := n76_h_W1_facts (a := 1) (by norm_num) le_rfl
    have him : (Complex.log (n76_h_W1 1)).im = 0 := by
      rw [Complex.log_im, Complex.arg_eq_zero_iff.2 ⟨hr.le, hi⟩]
    have hmul : ‖n76_h_W1 1‖ * ‖1 + n76_h_W1 1‖ = 1 := by
      obtain ⟨-, -, hWe, -, -⟩ := hg
      rw [← norm_mul, show n76_h_W1 1 * (1 + n76_h_W1 1) = n76_h_W1 1 ^ 2 + n76_h_W1 1 by ring,
        hWe, Complex.norm_exp]
      simp
    refine ⟨hg, f1, f2, f3, f4, f5, n77_p9_logW_le hmul, ?_, fun x hx0 hε1 hε2 ↦ ?_⟩
    · rw [him, abs_zero]; linarith
    · exact n77_p9_hpath (by rw [him]) (by rw [him]; linarith)
        (n77_p9_good_one hx0 hε1 hε2)

/-- **Theorem 314 for `0.14 ≤ a ≤ 1` and `60° ≤ arg x ≤ ε_max`** (the piece (3) of the proof). -/
theorem n77_p9_thm314_hi {εm : ℝ} (hεm1 : π / 3 ≤ εm) (hεm : εm < π / 2) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (7 / 50 : ℝ) 1, ∀ x : ℂ, x ≠ 0 → π / 3 ≤ arg x →
      arg x ≤ εm → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 2 - εm / 2 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n77_p9_W0 a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n77_p9_W0 a) x‖ ∧
      ‖-(I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x ((a - 1) / z9_b x)) -
          n77_kk_Tgrow a (n77_p9_W0 a) x‖ ≤ C * ‖x‖ * ‖n77_kk_Tgrow a (n77_p9_W0 a) x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨x₁, K, hx₁, hK⟩ := n77_p9_engine (εm := εm) (by linarith) hεm (c := 1 / 12000)
    (ρ := 1 / 25) (B := 10) (s₀ := 1 / 50) 1 (by norm_num) (by norm_num)
    (by linarith [Real.pi_gt_three]) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max K (2 * |K| + 3), min x₁ (1 / 4), lt_min hx₁ (by norm_num),
    fun a ha x hx0 hε1 hε2 hxx δ hδ hδ3 ↦ ?_⟩
  obtain ⟨hg, f1, f2, f3, f4, f5, hB, hρ, hpath⟩ := n77_p9_W0_facts ha.1 ha.2
  have hpath := hpath x hx0 hε1 (by linarith)
  have h0 : 0 ≤ arg x := by linarith
  have harg : |arg x| ≤ εm := by rw [abs_of_nonneg h0]; exact hε2
  have hxi : 0 < x.im := by
    have hs : 0 < Real.sin (arg x) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Complex.sin_arg] at hs
    exact (div_pos_iff_of_pos_right (norm_pos_iff.2 hx0)).1 hs
  have h2 := hK a (by linarith [ha.1]) ha.2 (n77_p9_W0 a) (-1) x δ hxi harg
    (hxx.trans (min_le_left _ _)) hδ hδ3 f1 f2 f3 f4 f5 hB hρ (by simp) (by simp) (by simp)
    hpath
  refine ⟨h2.trans ?_, (n77_kk_first hg hx0 h0 (by linarith) (hxx.trans (min_le_right _ _))
    h2).trans ?_⟩
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _

/-- **Theorem 314** of v279 for `0.14 ≤ a ≤ 1`: uniformly for `a ∈ [0.14, 1]`,
`0 ≤ arg x ≤ ε_max < 90°`, `0 < |x| ≤ x₁`: `|G/T_grow − 1| ≤ C|x|`, and the second form
`I((a − 1)/b) = M(1 + O(|x|))`.

Scope: pieces (2) and (3) of the proof, i.e. the theorem for `a ≥ 0.14` (piece (1),
`a ∈ [a₀, 0.14]` on the five-piece contour of Lemma P383, is not formalised).
`G = −i·P·e^{−πia}·I((a−1)/b)` with `P = n33_P x`, `I = n29_FI δ x` for every line angle
`0 < δ < 90° − ε_max/2` (the text does not restrict `δ`; for `δ` near `60°` the line shift fails
at `arg x` near `90°`), `T_grow = n77_kk_Tgrow a W₀ x` with `W₀ = n77_p9_W0 a` (`= n46_W a` for
`a < 1`, `= φ⁻¹` at `a = 1`), stated for `60° ≤ ε_max`. Piece (2) is Theorems 299–302
(`n77_kk_thm301`, `n77_kk_thm302`); piece (3) is `n77_p9_thm314_hi`: the saddle point method on
the sector (`n77_p9_engine`) on the horizontal line `Im w = η₀(a)` with (L1) from Lemma P384
(`c₀ = 1/12000`), at `a = 1` on the real axis by concavity.
[formalises: v279 Theorem 314 (for 0.14 ≤ a ≤ 1)] -/
theorem n77_p9_thm314_a {εm : ℝ} (hεm1 : π / 3 ≤ εm) (hεm : εm < π / 2) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (7 / 50 : ℝ) 1, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ εm → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 2 - εm / 2 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n77_p9_W0 a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n77_p9_W0 a) x‖ ∧
      ‖-(I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x ((a - 1) / z9_b x)) -
          n77_kk_Tgrow a (n77_p9_W0 a) x‖ ≤ C * ‖x‖ * ‖n77_kk_Tgrow a (n77_p9_W0 a) x‖ := by
  obtain ⟨C1, y1, hy1, h1⟩ := n77_p9_thm314_hi hεm1 hεm
  obtain ⟨-, -, ⟨C2, y2, hy2, h2⟩⟩ := n77_kk_thm301
  obtain ⟨C3, y3, hy3, h3⟩ := n77_kk_thm302
  refine ⟨max C1 (max C2 C3), min y1 (min y2 y3), lt_min hy1 (lt_min hy2 hy3),
    fun a ha x hx0 h0 hε hxx δ hδ hδ3 ↦ ?_⟩
  have hδ3' : δ < π / 3 := by linarith
  have hy1' := hxx.trans (min_le_left _ _)
  have hy2' := hxx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hy3' := hxx.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hC1 : C1 ≤ max C1 (max C2 C3) := le_max_left _ _
  have hC2 : C2 ≤ max C1 (max C2 C3) := (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : C3 ≤ max C1 (max C2 C3) := (le_max_right _ _).trans (le_max_right _ _)
  have mono : ∀ {C C' : ℝ}, C ≤ C' → ∀ {A B : ℝ}, 0 ≤ B → A ≤ C * ‖x‖ * B →
      A ≤ C' * ‖x‖ * B := fun hC _ _ hB h ↦ h.trans (by gcongr)
  rcases le_or_gt (π / 3) (arg x) with hx | hx
  · obtain ⟨e1, e2⟩ := h1 a ha x hx0 hx hε hy1' δ hδ hδ3
    exact ⟨mono hC1 (norm_nonneg _) e1, mono hC1 (norm_nonneg _) e2⟩
  · rcases le_or_gt a 0.99 with ha99 | ha99
    · have hW : n77_p9_W0 a = n46_W a := by
        simp [n77_p9_W0, show a < 1 by linarith]
      rw [hW]
      obtain ⟨e1, e2⟩ := h2 a ⟨by linarith [ha.1], ha99⟩ x hx0 h0 hx.le hy2' δ hδ hδ3'
      exact ⟨mono hC2 (norm_nonneg _) e1, mono hC2 (norm_nonneg _) e2⟩
    · have hW : n77_p9_W0 a = n76_h_W1 a := by
        unfold n77_p9_W0
        split_ifs with h
        · exact (n76_h_W1_eq (by linarith) h).symm
        · rfl
      rw [hW]
      obtain ⟨e1, e2⟩ := h3 a ⟨by linarith, ha.2⟩ x hx0 h0 hx.le hy3' δ hδ hδ3'
      exact ⟨mono hC3 (norm_nonneg _) e1, mono hC3 (norm_nonneg _) e2⟩

end MockTheta.N77
