module

public import MockTheta.N76HCor
import Mathlib.Tactic

/-!
# The closed form `T_grow` of v267 and the first form of Theorems 299–302

Notation of v267: `t = −2πix`, `W₀` the root of `W² + W = e^{−2πia}` with `Im W₀ > 0` (at `a = 1`
the value `1/φ` of the analytic branch), `w₀ = Log W₀`, `V(w) = −w²/2 − 2πi(a−1)w + Li₂(−e^w)`,
`T_grow = (1 + W₀)·W₀^{1/2}·(π/(t(1 + 2W₀)))^{1/2}·e^{(V(w₀) + π²/12)/t}` (principal roots,
`W₀^{1/2} = e^{w₀/2}`): `n77_kk_Tgrow a W₀ x`.

`n77_kk_Tg_eq`: the growing term `T_g = n76_h_Tg a W₀ x = −i·P·e^{−πia}·n67_u_M a W₀ x` of the
`N76H` files equals `e^{t/6}·T_grow` exactly, for `0 ≤ arg x ≤ 90°`. The proof is the text's
"root" step made explicit: every principal logarithm is split with `log_exp` (the imaginary
parts stay in `(−π, π]`), and `Log W₀ + Log(1 + W₀) = 2πi(1 − a)` (`n77_kk_log_sum`) fixes the
sign. Hence `n77_kk_first`: the second form `|I − M| ≤ C|x||M|` of the theorems gives the first
form `|G − T_grow| ≤ C′|x||T_grow|`, `G = −i·P·e^{−πia}·I((a−1)/b)`; and `n77_kk_swap`:
`T_g·(1 + η) = T_grow·(1 + η′)` with `|η′| ≤ (2|C| + 3)|x|` when `|η| ≤ C|x|`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N67 MockTheta.N76
  MockTheta.Z7 QSeries.Modular

/-- `T_grow = (1 + W)·e^{(Log W)/2}·(π/(t(1 + 2W)))^{1/2}·e^{(V(w₀) + π²/12)/t}`, `t = −2πix`,
`w₀ = Log W`, `V(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)` (v267 §0). -/
def n77_kk_Tgrow (a : ℝ) (W x : ℂ) : ℂ :=
  (1 + W) * cexp (Complex.log W / 2) * (π / (-2 * π * I * x * (1 + 2 * W))) ^ (1 / 2 : ℂ) *
    cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
      Li2c (-cexp (Complex.log W)) + π ^ 2 / 12) / (-2 * π * I * x))

/-- `Im u ≥ 0`, `u` not real `≤ 0`: `0 ≤ arg u < π`. -/
lemma n77_kk_arg_mem {u : ℂ} (h0 : 0 ≤ u.im) (h1 : 0 < u.re ∨ 0 < u.im) :
    0 ≤ arg u ∧ arg u < π := by
  refine ⟨arg_nonneg_iff.2 h0, arg_lt_pi_iff.2 ?_⟩
  rcases h1 with h | h
  · exact Or.inl h.le
  · exact Or.inr h.ne'

/-- A number with positive real or imaginary part is not `0`. -/
lemma n77_kk_ne {u : ℂ} (h1 : 0 < u.re ∨ 0 < u.im) : u ≠ 0 := by
  rintro rfl; simp at h1

/-- `Log W + Log(1 + W) = 2πi(1 − a)` (both arguments lie in `[0, π)`). -/
lemma n77_kk_log_sum {a : ℝ} {W : ℂ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * a * I))) (h0 : 0 ≤ W.im) (h1 : 0 < W.re ∨ 0 < W.im) :
    Complex.log W + Complex.log (1 + W) = 2 * π * I * (1 - a) := by
  have hpi := Real.pi_pos
  have hW0 := n77_kk_ne h1
  have h1' : 0 < (1 + W).re ∨ 0 < (1 + W).im := by
    rcases h1 with h | h
    · left; simp; linarith
    · right; simpa using h
  have hW1 := n77_kk_ne h1'
  obtain ⟨a0, a1⟩ := n77_kk_arg_mem h0 h1
  obtain ⟨b0, b1⟩ := n77_kk_arg_mem (by simpa using h0) h1'
  have he : cexp (Complex.log W + Complex.log (1 + W)) = cexp (2 * π * I * (1 - a)) := by
    rw [Complex.exp_add, exp_log hW0, exp_log hW1,
      show 2 * π * I * (1 - a) = -(2 * π * a * I) + 2 * π * I by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one, ← hW]
    ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have him := congrArg Complex.im hn
  simp only [add_im, log_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_re, sub_im,
    one_re, one_im, intCast_re, intCast_im, mul_re, re_ofNat, im_ofNat] at him
  have hn0 : n = 0 := by
    have h2 : (n : ℝ) * (2 * π) = arg W + arg (1 + W) - 2 * π * (1 - a) := by
      rw [him]; ring
    have hlt : (n : ℝ) < 1 := by
      by_contra hc; push Not at hc; nlinarith
    have hgt : (-1 : ℝ) < n := by
      by_contra hc; push Not at hc; nlinarith
    have : n < 1 := by exact_mod_cast hlt
    have : -1 < n := by exact_mod_cast hgt
    omega
  rw [hn, hn0]; simp

/-- `Im((1 + 2W)/(1 + W)) = Im W/|1 + W|² ≥ 0`. -/
lemma n77_kk_im_u {W : ℂ} (h0 : 0 ≤ W.im) : 0 ≤ ((1 + 2 * W) / (1 + W)).im := by
  have key : ((1 + 2 * W) / (1 + W)).im = W.im / normSq (1 + W) := by
    rw [div_im]; simp; ring
  rw [key]; have := normSq_nonneg (1 + W); positivity

/-- **`T_g = e^{t/6}·T_grow`** for `W² + W = e^{−2πia}`, `Im W ≥ 0`, `W` not real `≤ 0`,
`0 < a ≤ 1`, and `Re x, Im x ≥ 0`. -/
theorem n77_kk_Tg_eq {a : ℝ} {W x : ℂ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * a * I))) (h0 : 0 ≤ W.im) (h1 : 0 < W.re ∨ 0 < W.im)
    (hx0 : x ≠ 0) (hxre : 0 ≤ x.re) (hxim : 0 ≤ x.im) :
    n76_h_Tg a W x = cexp (-2 * π * I * x / 6) * n77_kk_Tgrow a W x := by
  have hpi := Real.pi_pos
  have hpi0 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by simp [t, hpi0, hx0, I_ne_zero]
  have htre : 0 ≤ t.re := by simp [t]; positivity
  have htim : t.im ≤ 0 := by simp [t]; nlinarith
  have hat0 : -(π / 2) ≤ arg t := neg_pi_div_two_le_arg_iff.2 (Or.inl htre)
  have hat1 : arg t ≤ 0 := by
    rw [arg_of_re_nonneg htre]
    exact Real.arcsin_nonpos.2 (div_nonpos_of_nonpos_of_nonneg htim (norm_nonneg _))
  have hW0 := n77_kk_ne h1
  have h1' : 0 < (1 + W).re ∨ 0 < (1 + W).im := by
    rcases h1 with h | h
    · left; simp; linarith
    · right; simpa using h
  have hW10 := n77_kk_ne h1'
  set S := 1 + 2 * W with hS
  have h1S : 0 < S.re ∨ 0 < S.im := by
    rcases h1 with h | h
    · left; simp [S]; linarith
    · right; simp [S]; linarith
  have hS0 := n77_kk_ne h1S
  obtain ⟨b0, b1⟩ := n77_kk_arg_mem (by simpa using h0) h1'
  obtain ⟨s0, s1⟩ := n77_kk_arg_mem (by simp [S]; linarith) h1S
  -- `log u = log S − log(1 + W)`, so `arg S − arg(1 + W) = arg u ≥ 0`
  have hu : Complex.log (S / (1 + W)) = Complex.log S - Complex.log (1 + W) := by
    rw [← log_exp (x := Complex.log S - Complex.log (1 + W))]
    · rw [Complex.exp_sub, exp_log hS0, exp_log hW10]
    · simp only [sub_im, log_im]; linarith
    · simp only [sub_im, log_im]; linarith
  have hus : 0 ≤ arg S - arg (1 + W) := by
    have := congrArg Complex.im hu
    simp only [sub_im, log_im] at this
    rw [← this]; exact arg_nonneg_iff.2 (n77_kk_im_u h0)
  have hl2 : Complex.log (2 * π) = Real.log 2 + Real.log π := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← ofReal_log (by positivity),
      Real.log_mul (by norm_num) hpi.ne']
    push_cast; ring
  have hlp : Complex.log π = Real.log π := (ofReal_log hpi.le).symm
  have hA : Complex.log (2 * π * t / (-(1 + 2 * W) / (1 + W))) =
      Real.log 2 + Real.log π + Complex.log t + Complex.log (1 + W) - Complex.log S + π * I := by
    rw [← log_exp (x := (Real.log 2 + Real.log π + Complex.log t + Complex.log (1 + W) -
      Complex.log S + π * I : ℂ))]
    · congr 1
      rw [Complex.exp_add, Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_add,
        exp_log ht0, exp_log hW10, exp_log hS0, Complex.exp_pi_mul_I, ← ofReal_exp,
        ← ofReal_exp, Real.exp_log (by norm_num), Real.exp_log hpi]
      simp only [S]; push_cast
      field_simp
    · simp only [add_im, sub_im, log_im, ofReal_im, mul_im, ofReal_re, I_re, I_im]
      linarith
    · simp only [add_im, sub_im, log_im, ofReal_im, mul_im, ofReal_re, I_re, I_im]
      linarith
  have hB : Complex.log (π / (t * S)) = Real.log π - Complex.log t - Complex.log S := by
    rw [← log_exp (x := (Real.log π - Complex.log t - Complex.log S : ℂ))]
    · congr 1
      rw [Complex.exp_sub, Complex.exp_sub, exp_log ht0, exp_log hS0, ← ofReal_exp,
        Real.exp_log hpi]
      field_simp
    · simp only [sub_im, log_im, ofReal_im]; linarith
    · simp only [sub_im, log_im, ofReal_im]; linarith
  have hsum := n77_kk_log_sum ha0 ha1 hW h0 h1
  have hb2 : z9_b x * z9_b x = x := by rw [← sq]; exact z7_sqrt_sq hx0
  have hb0 : z9_b x ≠ 0 := by rintro h; rw [h, mul_zero] at hb2; exact hx0 hb2.symm
  have hz1 : 2 * π * t / (-(1 + 2 * W) / (1 + W)) ≠ 0 := by
    have : -(1 + 2 * W) ≠ 0 := neg_ne_zero.2 hS0
    exact div_ne_zero (by simp [hpi0, ht0]) (div_ne_zero this hW10)
  have hz2 : (π : ℂ) / (t * S) ≠ 0 := by simp [hpi0, ht0, hS0]
  unfold n76_h_Tg n33_P n67_u_M n77_kk_Tgrow qOf
  rw [← ht, cpow_def_of_ne_zero hz1, cpow_def_of_ne_zero hz2, hA, hB]
  set s2 := cexp (Real.log 2 / 2) with hs2
  set sp := cexp (Real.log π / 2) with hsp
  set st := cexp (Complex.log t / 2) with hst
  set sW1 := cexp (Complex.log (1 + W) / 2) with hsW1
  set sS := cexp (Complex.log S / 2) with hsS
  set sW := cexp (Complex.log W / 2) with hsW
  set E := cexp (-(π * I * a)) with hE
  have eA : cexp ((Real.log 2 + Real.log π + Complex.log t + Complex.log (1 + W) -
      Complex.log S + π * I) * (1 / 2)) = s2 * sp * st * sW1 * I / sS := by
    rw [show (Real.log 2 + Real.log π + Complex.log t + Complex.log (1 + W) -
      Complex.log S + π * I) * (1 / 2) = Real.log 2 / 2 + Real.log π / 2 + Complex.log t / 2 +
      Complex.log (1 + W) / 2 + π / 2 * I - Complex.log S / 2 by ring]
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      exp_pi_div_two_mul_I]
  have eB : cexp ((Real.log π - Complex.log t - Complex.log S) * (1 / 2)) = sp / st / sS := by
    rw [show (Real.log π - Complex.log t - Complex.log S) * (1 / 2) = Real.log π / 2 -
      Complex.log t / 2 - Complex.log S / 2 by ring, Complex.exp_sub, Complex.exp_sub]
  rw [eA, eB]
  set V : ℂ := -(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
      Li2c (-cexp (Complex.log W)) with hV
  have hst2 : st * st = t := by rw [hst, ← Complex.exp_add, add_halves, exp_log ht0]
  have hW12 : sW1 * sW1 = 1 + W := by rw [hsW1, ← Complex.exp_add, add_halves, exp_log hW10]
  have hWW : sW * sW1 = -E := by
    rw [hsW, hsW1, ← Complex.exp_add, ← add_div, hsum, hE,
      show 2 * π * I * (1 - a) / 2 = -(π * I * a) + π * I by ring, Complex.exp_add,
      Complex.exp_pi_mul_I]; ring
  have h22 : s2 * s2 = 2 := by
    rw [hs2, ← Complex.exp_add, add_halves, ← ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  have hpp : sp * sp = π := by
    rw [hsp, ← Complex.exp_add, add_halves, ← ofReal_exp, Real.exp_log hpi]
  have hsq : ((√2 : ℝ) : ℂ) = s2 := by
    rw [hs2, show ((Real.log 2 : ℝ) / 2 : ℂ) = ((Real.log 2 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have hq1 : cexp (2 * π * I * (-x / 6)) = cexp (t / 6) := by congr 1; rw [ht]; ring
  have hq2 : cexp (2 * π * I * (1 / (48 * x))) = cexp (π ^ 2 / 12 / t) := by
    congr 1; rw [ht]; field_simp; ring_nf; rw [I_sq]; ring
  rw [hq1, hq2, hsq, show (V + π ^ 2 / 12) / t = V / t + π ^ 2 / 12 / t by ring, Complex.exp_add]
  rw [show -2 * π * I * x / 6 = t / 6 by rw [ht]]
  have hrel : st * st = -2 * π * I * (z9_b x * z9_b x) := by rw [hst2, hb2]
  have hE' : E = -(sW * sW1) := by rw [hWW]; ring
  have hs20 : s2 ≠ 0 := Complex.exp_ne_zero _
  have hst0 : st ≠ 0 := Complex.exp_ne_zero _
  have hsS0 : sS ≠ 0 := Complex.exp_ne_zero _
  rw [hE', ← hW12]
  field_simp
  linear_combination (-(I ^ 3) * sW * sW1 ^ 2 * sp) * hrel +
    (2 * π * sW * sW1 ^ 2 * sp * z9_b x ^ 2 * (I ^ 2 - 1)) * I_sq

/-- `|e^{t/6} − 1| ≤ 3|x|` and `|e^{t/6}| ≤ 2` for `|x| ≤ 1/4`, `t = −2πix`. -/
lemma n77_kk_e_bounds {x : ℂ} (hx : ‖x‖ ≤ 1 / 4) :
    ‖cexp (-2 * π * I * x / 6) - 1‖ ≤ 3 * ‖x‖ ∧ ‖cexp (-2 * π * I * x / 6)‖ ≤ 2 := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hn : ‖-2 * π * I * x / 6‖ = π / 3 * ‖x‖ := by
    simp only [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, norm_I,
      Real.norm_of_nonneg hpi.le]
    ring
  have h1 : ‖-2 * π * I * x / 6‖ ≤ 1 := by rw [hn]; nlinarith [norm_nonneg x]
  have h2 := Complex.norm_exp_sub_one_le h1
  rw [hn] at h2
  have h3 : ‖cexp (-2 * π * I * x / 6) - 1‖ ≤ 3 * ‖x‖ := by nlinarith [norm_nonneg x]
  refine ⟨h3, ?_⟩
  calc ‖cexp (-2 * π * I * x / 6)‖ = ‖(cexp (-2 * π * I * x / 6) - 1) + 1‖ := by ring_nf
    _ ≤ ‖cexp (-2 * π * I * x / 6) - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith

/-- The hypotheses of `n77_kk_Tg_eq` on `W` and `a`. -/
def n77_kk_good (a : ℝ) (W : ℂ) : Prop :=
  0 < a ∧ a ≤ 1 ∧ W ^ 2 + W = cexp (-(2 * π * a * I)) ∧ 0 ≤ W.im ∧ (0 < W.re ∨ 0 < W.im)

/-- `0 ≤ arg x ≤ 90°`: `Re x ≥ 0` and `Im x ≥ 0`. -/
lemma n77_kk_quadrant {x : ℂ} (h0 : 0 ≤ arg x) (h1 : arg x ≤ π / 2) : 0 ≤ x.re ∧ 0 ≤ x.im :=
  ⟨abs_arg_le_pi_div_two_iff.1 (by rw [abs_of_nonneg h0]; exact h1), arg_nonneg_iff.1 h0⟩

/-- **First form from the second form.** If `|I((a−1)/b) − M| ≤ C|x||M|` with
`M = n67_u_M a W x`, then `|G − T_grow| ≤ (2|C| + 3)|x|·|T_grow|` for
`G = −i·P·e^{−πia}·I((a−1)/b)`, `0 ≤ arg x ≤ 90°`, `0 < |x| ≤ 1/4`. -/
theorem n77_kk_first {a C δ : ℝ} {W x : ℂ} (hg : n77_kk_good a W) (hx0 : x ≠ 0)
    (h0 : 0 ≤ arg x) (h1 : arg x ≤ π / 2) (hx : ‖x‖ ≤ 1 / 4)
    (h : ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a W x‖ ≤ C * ‖x‖ * ‖n67_u_M a W x‖) :
    ‖-(I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x ((a - 1) / z9_b x)) -
        n77_kk_Tgrow a W x‖ ≤ (2 * |C| + 3) * ‖x‖ * ‖n77_kk_Tgrow a W x‖ := by
  obtain ⟨ha0, ha1, hW, hWi, hW1⟩ := hg
  obtain ⟨hre, him⟩ := n77_kk_quadrant h0 h1
  have hT := n77_kk_Tg_eq ha0 ha1 hW hWi hW1 hx0 hre him
  obtain ⟨he1, he2⟩ := n77_kk_e_bounds hx
  set c := I * n33_P x * cexp (-(π * I * a))
  set e := cexp (-2 * π * I * x / 6)
  set T := n77_kk_Tgrow a W x
  have hTg : n76_h_Tg a W x = -(c * n67_u_M a W x) := rfl
  have hxn := norm_nonneg x
  have hTn := norm_nonneg T
  have hCa := le_abs_self C
  have hA : ‖-(c * n29_FI δ x ((a - 1) / z9_b x)) - n76_h_Tg a W x‖ ≤
      |C| * ‖x‖ * (2 * ‖T‖) := by
    rw [hTg, show -(c * n29_FI δ x ((a - 1) / z9_b x)) - -(c * n67_u_M a W x) =
      -(c * (n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a W x)) by ring, norm_neg, norm_mul]
    calc ‖c‖ * ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a W x‖ ≤
        ‖c‖ * (C * ‖x‖ * ‖n67_u_M a W x‖) := by gcongr
      _ ≤ ‖c‖ * (|C| * ‖x‖ * ‖n67_u_M a W x‖) := by gcongr
      _ = |C| * ‖x‖ * ‖n76_h_Tg a W x‖ := by rw [hTg, norm_neg, norm_mul c]; ring
      _ ≤ |C| * ‖x‖ * (2 * ‖T‖) := by
        rw [hT, norm_mul]; gcongr
  have hB : ‖n76_h_Tg a W x - T‖ ≤ 3 * ‖x‖ * ‖T‖ := by
    rw [hT, show e * T - T = (e - 1) * T by ring, norm_mul]; gcongr
  calc _ = ‖(-(c * n29_FI δ x ((a - 1) / z9_b x)) - n76_h_Tg a W x) + (n76_h_Tg a W x - T)‖ := by
        ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ |C| * ‖x‖ * (2 * ‖T‖) + 3 * ‖x‖ * ‖T‖ := add_le_add hA hB
    _ = _ := by ring

/-- `T_g·(1 + η) = T_grow·(1 + η′)` with `|η′| ≤ (2|C| + 3)|x|` when `|η| ≤ C|x|`,
`0 ≤ arg x ≤ 90°`, `0 < |x| ≤ 1/4`. -/
theorem n77_kk_swap {a C : ℝ} {W x η : ℂ} (hg : n77_kk_good a W) (hx0 : x ≠ 0)
    (h0 : 0 ≤ arg x) (h1 : arg x ≤ π / 2) (hx : ‖x‖ ≤ 1 / 4) (hη : ‖η‖ ≤ C * ‖x‖) :
    ∃ η' : ℂ, n76_h_Tg a W x * (1 + η) = n77_kk_Tgrow a W x * (1 + η') ∧
      ‖η'‖ ≤ (2 * |C| + 3) * ‖x‖ := by
  obtain ⟨ha0, ha1, hW, hWi, hW1⟩ := hg
  obtain ⟨hre, him⟩ := n77_kk_quadrant h0 h1
  have hT := n77_kk_Tg_eq ha0 ha1 hW hWi hW1 hx0 hre him
  obtain ⟨he1, he2⟩ := n77_kk_e_bounds hx
  set e := cexp (-2 * π * I * x / 6)
  refine ⟨(e - 1) + e * η, by rw [hT]; ring, ?_⟩
  have hxn := norm_nonneg x
  have hCa := le_abs_self C
  calc ‖(e - 1) + e * η‖ ≤ ‖e - 1‖ + ‖e‖ * ‖η‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul]
    _ ≤ 3 * ‖x‖ + 2 * (|C| * ‖x‖) := by
        gcongr; exact hη.trans (by gcongr)
    _ = _ := by ring

/-- `W₀ = n46_W a` satisfies the hypotheses for `0 < a < 1`. -/
lemma n77_kk_good_W {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : n77_kk_good a (MockTheta.N46.n46_W a) :=
  ⟨h0, h1.le, MockTheta.N46.n46_W_eq a, (MockTheta.N46.n46_W_im_pos h0 h1).le,
    Or.inr (MockTheta.N46.n46_W_im_pos h0 h1)⟩

/-- The analytic branch `W₀ = n76_h_W1 a` satisfies the hypotheses for `0.95 ≤ a ≤ 1`
(`Re W₀ > 0`). -/
lemma n77_kk_good_W1 {a : ℝ} (h0 : 0.95 ≤ a) (h1 : a ≤ 1) : n77_kk_good a (n76_h_W1 a) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set z : ℂ := 1 + 4 * cexp (-(2 * π * I * a)) with hz
  have hW : n76_h_W1 a = (-1 + z ^ (2⁻¹ : ℂ)) / 2 := by simp only [n76_h_W1, z, one_div]
  set θ : ℝ := 2 * π * (1 - a) with hθ
  have hθ0 : 0 ≤ θ := by simp only [θ]; nlinarith
  have hθ1 : θ ≤ π / 10 := by simp only [θ]; nlinarith
  have he : cexp (-(2 * π * I * a)) = cexp (θ * I) := by
    rw [show (θ : ℂ) * I = -(2 * π * I * a) + 2 * π * I by simp only [θ]; push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hzre : 1 < z.re := by
    simp only [z, he]
    rw [add_re, one_re, mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    norm_num; linarith
  have hzim : 0 ≤ z.im := by
    simp only [z, he]
    rw [add_im, one_im, mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    norm_num; linarith
  have hsq : (z ^ (2⁻¹ : ℂ)) ^ 2 = z := Complex.cpow_ofNat_inv_pow z 2
  have hre1 : 1 < (z ^ (2⁻¹ : ℂ)).re := by
    rw [Complex.cpow_inv_two_re]
    have := Complex.re_le_norm z
    rw [Real.lt_sqrt (by norm_num)]; linarith
  refine ⟨by linarith, h1, ?_, ?_, Or.inl ?_⟩
  · rw [hW, show -(2 * π * a * I : ℂ) = -(2 * π * I * a) by ring]
    linear_combination hsq / 4 - hz / 4
  · rw [hW]; simp only [div_im, neg_im, add_im, one_im, re_ofNat, im_ofNat]
    rw [Complex.cpow_inv_two_im_eq_sqrt hzim]; simp; positivity
  · rw [hW]; simp only [div_re, add_re, neg_re, one_re, re_ofNat, im_ofNat]; simp; linarith

end MockTheta.N77
