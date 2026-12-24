module

public import MockTheta.N53T284
public import MockTheta.N51T15Fin
public import MockTheta.N53VVol
import Mathlib.Tactic

/-!
# v254 Theorem 283: the volume rule for the period sum `S_X(z)` at odd `X`

Notation of v254 §0, §3 and `N53Base.lean`: `X` odd, `x = 1/X` (`N46.n46_xX X`), `b = √x`,
`z = e^{2πia}` with `0 < a < 1`, `W = W(a) = N46.n46_W a`, `t = −2πi/X`,
`S_X(z) = Σ_{n<X} zⁿζ^{n(n+1)/2}(−ζ; ζ)_n` (`N50.n50_t282_S X z`), `Vol = n53_Vol a`, and
`Π(a, X) = (1 + W)·W^{1/2}·(π/(t(1 + 2W)))^{1/2}·e^{(V(w₀) + π²/12)/t}` (`n53_Pi a X`).

* `n56_Pi_eq`: `Π(a, X)` is the main term `N51.n51_Main15 a W (1/X)` of v23 Theorem 15;
* `n56_thm283_bound`: `|S_X − Π| ≤ (K/X)|Π| + 3/(2√2·sin πa) + K·X^{1/2}·e^{−Vol·X/2π}` for odd
  `X ≥ X₀` (the proof of v23 Theorem 15, `N51.n51_thm15_of`, with v254 Theorem 282 in the form
  `N53.n53_t284_one` in place of v22 Theorem 14);
* `n56_thm283`: **v254 Theorem 283**, the bound and `(1/X)·log|S_X(z)| → Vol/2π` along odd `X`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N56

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N46 MockTheta.N50
  MockTheta.N51 MockTheta.N53

/-- `Π(a, X) = Main₁₅(a, W, 1/X)`. -/
lemma n56_Pi_eq {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (X : ℝ) :
    n53_Pi a X = n51_Main15 a (n46_W a) (1 / X) := by
  have hW0 := n46_W_ne h0 h1
  have ht : n53_t X = n51_t (1 / X) := by
    rw [n53_t, n51_t]; push_cast; ring
  have hV : n53_V a (n53_w0 a) = n51_V13 a (Complex.log (n46_W a)) := by
    simp only [n53_V, n53_Va, n53_w0, n51_V13]; push_cast; ring
  rw [n53_Pi, n51_Main15, ht, hV, cpow_def_of_ne_zero hW0,
    show Complex.log (n46_W a) * (1 / 2) = Complex.log (n46_W a) / 2 by ring]

/-- `Im V(w₀) = −Vol(a)` in the notation of `N51`. -/
lemma n56_V13_im {a : ℝ} : (n51_V13 a (Complex.log (n46_W a))).im = -n53_Vol a := by
  have : n53_V a (n53_w0 a) = n51_V13 a (Complex.log (n46_W a)) := by
    simp only [n53_V, n53_Va, n53_w0, n51_V13]; push_cast; ring
  rw [n53_Vol, this, neg_neg]

set_option maxHeartbeats 1000000 in
-- the decomposition of `S_X − Π` into four terms, each estimated separately
/-- **The bound of v254 Theorem 283**: for odd `X ≥ X₀`,
`|S_X − Π| ≤ (K/X)|Π| + 3/(2√2·sin πa) + K·X^{1/2}·e^{−Vol·X/2π}`. -/
theorem n56_thm283_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ K : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, Odd X → X₀ ≤ X →
      ‖n50_t282_S X (cexp (2 * π * I * a)) - n53_Pi a X‖ ≤
        K / X * ‖n53_Pi a X‖ + 3 / (2 * Real.sqrt 2 * Real.sin (π * a)) +
        K * Real.sqrt X * Real.exp (-(n53_Vol a * X / (2 * π))) := by
  have hpi := Real.pi_pos
  set W := n46_W a with hWdef
  have hW : W ^ 2 + W = cexp (-(2 * π * I * a)) := by
    rw [hWdef, n46_W_eq]; congr 1; ring
  have hWi : 0 < W.im := n46_W_im_pos ha0 ha1
  obtain ⟨C1, x1, hx1, h1⟩ := n51_I13_bound ha0 ha1 hW hWi
  obtain ⟨C2, x2, hx2, h2⟩ := n51_PI_bound ha0 ha1 hW hWi
  set K := |C1| + π + |C2| with hK
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / min x1 x2)
  refine ⟨K, M₀ + 1, fun X hX hXX ↦ ?_⟩
  have hX1 : 0 < X := by omega
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX1
  have hXr : (M₀ : ℝ) + 1 ≤ X := by exact_mod_cast hXX
  set x : ℝ := n46_xX X with hxdef
  have hx1X : x = 1 / X := by rw [hxdef, n46_xX, one_div]
  have hx : 0 < x := by rw [hx1X]; positivity
  have hm : 0 < min x1 x2 := lt_min hx1 hx2
  have hxle : x ≤ min x1 x2 := by
    rw [hx1X, div_le_iff₀ hX0]
    rw [div_lt_iff₀ hm] at hM₀
    nlinarith
  have hxa : x ≤ x1 := hxle.trans (min_le_left _ _)
  have hxb : x ≤ x2 := hxle.trans (min_le_right _ _)
  obtain ⟨d1, -, dJ⟩ := n53_t284_one hX ha0 ha1
  have hPi : n53_Pi a X = n51_Main15 a W x := by rw [n56_Pi_eq ha0 ha1, hx1X]
  have hmain := n51_main15_eq ha0 ha1 hW hWi hx
  set P := n33_P x
  set e := cexp (-(π * I * a)) with hedef
  set z := cexp (2 * π * I * a) with hzdef
  set J := n29_FJ (π / 18) x (a / z9_b x)
  set I1 := n29_FI (π / 18) x ((a - 1) / z9_b x)
  set I2 := n29_FI (π / 18) x (a / z9_b x)
  set M13 := n51_M13 a W x
  set Mn := n51_Main15 a W x
  have he : ‖e‖ = 1 := by
    rw [hedef, show -((π : ℂ) * I * a) = ((-(π * a)) : ℝ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hz : ‖z‖ = 1 := by
    rw [hzdef, show 2 * (π : ℂ) * I * a = ((2 * π * a) : ℝ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hE6 : ‖cexp (n51_t x / 6)‖ = 1 := n51_norm_exp_t6 x
  have hE6s : ‖cexp (n51_t x / 6) - 1‖ ≤ π * x := by
    have e1 : n51_t x / 6 = I * ((-(π * x / 3) : ℝ) : ℂ) := by rw [n51_t]; push_cast; ring
    rw [e1]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(π * x / 3))).trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have := mul_pos hpi hx; linarith
  -- the pieces
  have hPM : ‖P * M13‖ = ‖Mn‖ := by
    have := congrArg norm hmain
    rw [norm_mul, norm_mul, norm_mul, norm_mul, he, hE6, norm_neg, norm_I] at this
    rw [norm_mul]; linarith
  have hI1 : ‖P * (I1 - M13)‖ ≤ C1 * x * ‖Mn‖ := by
    rw [norm_mul, ← hPM, norm_mul]
    have := h1 x hx hxa
    calc ‖P‖ * ‖I1 - M13‖ ≤ ‖P‖ * (C1 * x * ‖M13‖) := by gcongr
      _ = C1 * x * (‖P‖ * ‖M13‖) := by ring
  have hI2 := h2 x hx hxb
  have hsq : Real.sqrt (1 / x) = Real.sqrt X := by rw [hx1X]; congr 1; field_simp
  have hex : (n51_V13 a (Complex.log W)).im / (2 * π * x) = -(n53_Vol a * X / (2 * π)) := by
    rw [hWdef, n56_V13_im, hx1X]; field_simp
  rw [hsq, hex] at hI2
  -- the kernel term
  have hs : 0 < Real.sin (π * a) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hJ : ‖I * P * e * (1 - 2 * z ^ X) * J‖ ≤ 3 / (2 * Real.sqrt 2 * Real.sin (π * a)) := by
    refine dJ.trans ?_
    have h12 : ‖1 - 2 * z ^ X‖ ≤ 3 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_two, norm_pow, hz, one_pow]; norm_num
    have hTJ := n53_TJ_mul_norm_Pi ha0 ha1 hX0
    have hTJ0 : 0 ≤ n53_TJ a X := by unfold n53_TJ; positivity
    calc ‖1 - 2 * z ^ X‖ * n53_TJ a X * ‖n53_Pi a X‖ =
        ‖1 - 2 * z ^ X‖ * (n53_TJ a X * ‖n53_Pi a X‖) := by ring
      _ ≤ 3 * (1 / (2 * Real.sqrt 2 * Real.sin (π * a))) := by
        rw [hTJ]; gcongr
      _ = _ := by ring
  have dec : n50_t282_S X z - Mn = -I * e * (P * (I1 - M13)) +
      Mn * (cexp (n51_t x / 6) - 1) + I * e * z ^ X * (P * I2) +
      I * P * e * (1 - 2 * z ^ X) * J := by
    rw [d1]; linear_combination hmain
  rw [hPi, dec]
  have n2 : ‖-I * e * (P * (I1 - M13))‖ = ‖P * (I1 - M13)‖ := by
    rw [norm_mul, norm_mul, norm_neg, norm_I, he]; ring
  have n4 : ‖I * e * z ^ X * (P * I2)‖ = ‖P * I2‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, he, norm_pow, hz]; ring
  have hKx : K / X = K * x := by rw [hx1X]; ring
  rw [hKx]
  have hMn0 : 0 ≤ ‖Mn‖ := norm_nonneg _
  have t1 : C1 * x * ‖Mn‖ ≤ |C1| * x * ‖Mn‖ := by gcongr; exact le_abs_self _
  have t2 : C2 * Real.sqrt X * Real.exp (-(n53_Vol a * X / (2 * π))) ≤
      K * Real.sqrt X * Real.exp (-(n53_Vol a * X / (2 * π))) := by
    rw [mul_assoc, mul_assoc]; gcongr
    rw [hK]; linarith [le_abs_self C2, abs_nonneg C1]
  have t3 : ‖Mn * (cexp (n51_t x / 6) - 1)‖ ≤ π * x * ‖Mn‖ := by
    rw [norm_mul]; nlinarith
  have t4 : (|C1| + π) * x * ‖Mn‖ ≤ K * x * ‖Mn‖ := by
    have : |C1| + π ≤ K := by rw [hK]; linarith [abs_nonneg C2]
    gcongr
  calc ‖-I * e * (P * (I1 - M13)) + Mn * (cexp (n51_t x / 6) - 1) + I * e * z ^ X * (P * I2) +
        I * P * e * (1 - 2 * z ^ X) * J‖
      ≤ ‖-I * e * (P * (I1 - M13))‖ + ‖Mn * (cexp (n51_t x / 6) - 1)‖ +
        ‖I * e * z ^ X * (P * I2)‖ + ‖I * P * e * (1 - 2 * z ^ X) * J‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ _ := by rw [n2, n4]; nlinarith

/-- [formalises: v254 Theorem 283]

Scope: the first statement `S_X = Π(1 + O(1/X)) + E`, `|E| ≤ 3/(2√2 sin πa) +
O(X^{1/2}e^{−Vol·X/2π})`, is written as one bound
`|S_X − Π| ≤ (K/X)|Π| + 3/(2√2 sin πa) + K·X^{1/2}·e^{−Vol·X/2π}` for odd `X ≥ X₀`; the limit
is along odd `X = 2k + 1`. `S_X = n50_t282_S X`, `Π = n53_Pi a X`, `Vol = n53_Vol a`,
`W = n46_W a`, principal roots (`W^{1/2} = e^{w₀/2}`), `Li₂ = V189.Li2c`. Proof as in the text:
v254 Theorem 282 multiplied by `1 − 2z^X` (`N53.n53_t284_one`), v22 Theorem 13 (a)
(`N51.n51_I13_bound`), Lemma J of v23 (`|1 − 2z^X| ≤ 3`), v19 Theorem 7 (`N51.n51_PI_bound`). -/
theorem n56_thm283 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∃ K : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, Odd X → X₀ ≤ X →
      ‖n50_t282_S X (cexp (2 * π * I * a)) - n53_Pi a X‖ ≤
        K / X * ‖n53_Pi a X‖ + 3 / (2 * Real.sqrt 2 * Real.sin (π * a)) +
        K * Real.sqrt X * Real.exp (-(n53_Vol a * X / (2 * π)))) ∧
    Tendsto (fun k : ℕ ↦ Real.log ‖n50_t282_S (2 * k + 1) (cexp (2 * π * I * a))‖ /
      (2 * k + 1 : ℕ)) atTop (𝓝 (n53_Vol a / (2 * π))) := by
  refine ⟨n56_thm283_bound ha0 ha1, ?_⟩
  have hpi := Real.pi_pos
  obtain ⟨K, X₀, hK⟩ := n56_thm283_bound ha0 ha1
  set κ := n53_Vol a / (2 * π) with hκ
  have hκ0 : 0 < κ := div_pos (n53_vv_Vol_pos ha0 ha1) (by positivity)
  set W := n46_W a with hWdef
  have hWi : 0 < W.im := n46_W_im_pos ha0 ha1
  have h1i : 0 < (1 + W).im := by simp only [add_im, one_im, zero_add]; exact hWi
  have n1 : 1 + W ≠ 0 := fun h ↦ by rw [h] at h1i; simp at h1i
  have hW0 : W ≠ 0 := fun h ↦ by rw [h] at hWi; simp at hWi
  set c := ‖1 + W‖ * Real.sqrt ‖W‖ / Real.sqrt (2 * ‖1 + 2 * W‖) with hc
  have hc0 : 0 < c := by
    have : 0 < ‖1 + 2 * W‖ := norm_pos_iff.2 fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have : 0 < ‖W‖ := norm_pos_iff.2 hW0
    have : 0 < ‖1 + W‖ := norm_pos_iff.2 n1
    positivity
  set B := 3 / (2 * Real.sqrt 2 * Real.sin (π * a)) with hB
  have hB0 : 0 ≤ B := by
    have : 0 < Real.sin (π * a) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    positivity
  -- `|Π| = c·√X·e^{κX}`
  have hPin : ∀ X : ℝ, 0 < X → ‖n53_Pi a X‖ = c * Real.sqrt X * Real.exp (κ * X) := by
    intro X hX
    have hv := n56_V13_im (a := a)
    rw [← hWdef] at hv
    rw [n56_Pi_eq ha0 ha1, n51_norm_Main15 a hWi hX, hv, neg_neg]
  set Xk : ℕ → ℝ := fun k ↦ ((2 * k + 1 : ℕ) : ℝ) with hXk
  have hXt : Tendsto Xk atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_
    exact tendsto_atTop_mono (fun k ↦ show k ≤ 2 * k + 1 by omega) tendsto_id
  have hexp : Tendsto (fun k : ℕ ↦ c * Real.exp (κ * Xk k)) atTop atTop :=
    Tendsto.const_mul_atTop hc0 (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hκ0 hXt))
  have ev1 := hexp.eventually_ge_atTop (4 * B + 4 * |K| + 4)
  have ev2 : ∀ᶠ k : ℕ in atTop, 4 * |K| + 1 ≤ Xk k := hXt.eventually_ge_atTop _
  have ev3 : ∀ᶠ k : ℕ in atTop, X₀ ≤ 2 * k + 1 :=
    (eventually_ge_atTop X₀).mono fun k hk ↦ by omega
  have hbd : ∀ᶠ k : ℕ in atTop,
      Real.log (c / 2) + Real.log (Real.sqrt (Xk k)) + κ * Xk k ≤
        Real.log ‖n50_t282_S (2 * k + 1) (cexp (2 * π * I * a))‖ ∧
      Real.log ‖n50_t282_S (2 * k + 1) (cexp (2 * π * I * a))‖ ≤
        Real.log (3 * c) + Real.log (Real.sqrt (Xk k)) + κ * Xk k := by
    filter_upwards [ev1, ev2, ev3] with k h1 h2 h3
    have hX : (0 : ℝ) < Xk k := by linarith [abs_nonneg K]
    have hk := hK (2 * k + 1) (odd_two_mul_add_one k) h3
    set S := n50_t282_S (2 * k + 1) (cexp (2 * π * I * a))
    have hXe : (((2 * k + 1 : ℕ) : ℝ)) = Xk k := rfl
    rw [hXe] at hk
    set A := ‖n53_Pi a (Xk k)‖ with hAdef
    set s := Real.sqrt (Xk k) with hs
    have hs1 : 1 ≤ s := by
      rw [hs, Real.one_le_sqrt]; linarith [abs_nonneg K]
    have hAeq : A = c * Real.exp (κ * Xk k) * s := by rw [hAdef, hPin _ hX]; ring
    have hEv : Real.exp (-(n53_Vol a * Xk k / (2 * π))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      have := n53_vv_Vol_pos ha0 ha1
      positivity
    have hKX : K / Xk k ≤ 1 / 4 := by
      rw [div_le_iff₀ hX]; linarith [le_abs_self K]
    have hKs : K * s * Real.exp (-(n53_Vol a * Xk k / (2 * π))) ≤ |K| * s := by
      calc K * s * Real.exp (-(n53_Vol a * Xk k / (2 * π))) ≤
          |K| * s * Real.exp (-(n53_Vol a * Xk k / (2 * π))) := by
            gcongr; exact le_abs_self K
        _ ≤ |K| * s * 1 := by gcongr
        _ = |K| * s := by ring
    have hbig : 4 * B + 4 * |K| * s ≤ A := by
      rw [hAeq]; nlinarith [abs_nonneg K]
    have hdiff := norm_sub_norm_le S (n53_Pi a (Xk k))
    have hdiff2 := norm_sub_norm_le (n53_Pi a (Xk k)) S
    rw [norm_sub_rev] at hdiff2
    have hA0 : 0 ≤ A := norm_nonneg _
    have hKA : K / Xk k * A ≤ A / 4 := by nlinarith
    have hlow : c / 2 * s * Real.exp (κ * Xk k) ≤ ‖S‖ := by
      have : A / 2 ≤ ‖S‖ := by nlinarith
      calc c / 2 * s * Real.exp (κ * Xk k) = A / 2 := by rw [hAeq]; ring
        _ ≤ _ := this
    have hup : ‖S‖ ≤ 3 * c * s * Real.exp (κ * Xk k) := by
      have : ‖S‖ ≤ 3 * A := by nlinarith
      calc ‖S‖ ≤ 3 * A := this
        _ = _ := by rw [hAeq]; ring
    have hpos : 0 < c / 2 * s * Real.exp (κ * Xk k) := by positivity
    constructor
    · have := Real.log_le_log hpos hlow
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_exp] at this
    · have := Real.log_le_log (hpos.trans_le hlow) hup
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_exp] at this
  -- the squeeze
  have hlog : Tendsto (fun k : ℕ ↦ Real.log (Xk k) / Xk k) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hXt
  have hinv : Tendsto (fun k : ℕ ↦ 1 / Xk k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hXt
  have hg : ∀ C0 : ℝ, Tendsto (fun k : ℕ ↦
      (C0 + Real.log (Real.sqrt (Xk k)) + κ * Xk k) / Xk k) atTop (𝓝 κ) := by
    intro C0
    have hlim : Tendsto (fun k : ℕ ↦ C0 * (1 / Xk k) +
        Real.log (Xk k) / Xk k / 2 + κ) atTop (𝓝 (C0 * 0 + 0 / 2 + κ)) :=
      ((hinv.const_mul C0).add (hlog.div_const 2)).add tendsto_const_nhds
    rw [mul_zero, zero_div, zero_add, zero_add] at hlim
    refine hlim.congr' (Eventually.of_forall fun k ↦ ?_)
    have hX0 : (0 : ℝ) < Xk k := by simp only [Xk]; positivity
    dsimp only
    rw [Real.log_sqrt hX0.le]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hg (Real.log (c / 2)))
    (hg (Real.log (3 * c))) ?_ ?_
  · filter_upwards [hbd] with k h
    have hX0 : (0 : ℝ) < Xk k := by simp only [Xk]; positivity
    exact div_le_div_of_nonneg_right h.1 hX0.le
  · filter_upwards [hbd] with k h
    have hX0 : (0 : ℝ) < Xk k := by simp only [Xk]; positivity
    exact div_le_div_of_nonneg_right h.2 hX0.le

end MockTheta.N56
