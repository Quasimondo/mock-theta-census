module

public import MockTheta.N51T15Pre
public import MockTheta.N51T14
public import MockTheta.N51Vol
import Mathlib.Tactic

/-!
# v23 Theorem 15: the volume rule at even roots of unity

For `0 < a < 1`, `z = e^{2πia}`, `W` the root of `W² + W = 1/z` with `Im W > 0` and even
`X = 2M`, `x = 1/X`, `t = −2πix`:

  `F(z; e^{2πi/X}) = Main·(1 + O(1/X)) + E`,
  `|E| ≤ 1/(2√2·sin πa) + O(X^{1/2}·e^{Im V(w₀)·X/2π})`,

`Main = (1 + W)·W^{1/2}·(π/(t(1 + 2W)))^{1/2}·e^{(V(w₀) + π²/12)/t}` (`n51_Main15`).
`n51_thm15_of` derives this from Theorem 14 of v22 (`n51_thm14`), Lemma J of v23
(`n43_lemmaJ`), Theorem 13 (a) of v22 for `I((a − 1)/b)` and the bound on `P·I(a/b)` from
Theorem 7 of v19, which are hypotheses here.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N51

open MockTheta.N33 MockTheta.N29 MockTheta.N47 MockTheta.N43 MockTheta.Z9 QSeries.Modular

/-- `F(z; q₀) = Σ_{n<M} q₀^{n(n+1)/2}zⁿ(−q₀; q₀)_n` at `q₀ = e^{2πi/(2M)}`. -/
def n51_F (a : ℝ) (M : ℕ) : ℂ :=
  ∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
    (-n47_q0 (2 * M); n47_q0 (2 * M))_n

lemma n51_norm_P {x : ℝ} (hx : 0 < x) : ‖n33_P x‖ = 1 / (Real.sqrt 2 * Real.sqrt x) := by
  rw [n33_P, norm_div, norm_mul, norm_qOf, norm_qOf, norm_mul, n29_b_real hx,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x),
    Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have h1 : (-(x : ℂ) / 6).im = 0 := by simp
  have h2 : (1 / (48 * (x : ℂ))).im = 0 := by
    rw [show (1 / (48 * (x : ℂ))) = ((1 / (48 * x) : ℝ) : ℂ) by push_cast; ring, ofReal_im]
  rw [h1, h2]; simp

/-- **Theorem 15 of v23, given Theorem 13 (a) of v22 and the bound from Theorem 7 of v19.** -/
theorem n51_thm15_of {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {W : ℂ}
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im)
    (h13 : ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI (π / 18) x ((a - 1) / z9_b x) - n51_M13 a W x‖ ≤ C * x * ‖n51_M13 a W x‖)
    (hPI : ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n33_P x * n29_FI (π / 18) x (a / z9_b x)‖ ≤
        C * Real.sqrt (1 / x) * Real.exp ((n51_V13 a (Complex.log W)).im / (2 * π * x))) :
    ∃ K : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ‖n51_F a M - n51_Main15 a W (1 / (2 * M))‖ ≤
        K / (2 * M) * ‖n51_Main15 a W (1 / (2 * M))‖ + 1 / (2 * Real.sqrt 2 * Real.sin (π * a)) +
        K * Real.sqrt (2 * M) *
          Real.exp ((n51_V13 a (Complex.log W)).im * (2 * M) / (2 * π)) := by
  have hpi := Real.pi_pos
  obtain ⟨C1, x1, hx1, h1⟩ := h13
  obtain ⟨C2, x2, hx2, h2⟩ := hPI
  set K := |C1| + π + |C2| with hK
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / (2 * min x1 x2))
  refine ⟨K, M₀ + 1, fun M hM ↦ ?_⟩
  have hM1 : 0 < M := by omega
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have hMr : (M₀ : ℝ) + 1 ≤ M := by exact_mod_cast hM
  set x : ℝ := 1 / (2 * M) with hxdef
  have hx : 0 < x := by positivity
  have hm : 0 < min x1 x2 := lt_min hx1 hx2
  have hxle : x ≤ min x1 x2 := by
    rw [hxdef, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hM₀
    nlinarith
  have hxa : x ≤ x1 := hxle.trans (min_le_left _ _)
  have hxb : x ≤ x2 := hxle.trans (min_le_right _ _)
  have hcast : n47_x0 M = (x : ℂ) := rfl
  have T14 := n51_thm14 hM1 ha1.le
  rw [hcast] at T14
  have hF : n51_F a M = I * n33_P x * cexp (-(π * I * a)) *
      (n29_FJ (π / 18) x (a / z9_b x) - n29_FI (π / 18) x ((a - 1) / z9_b x) +
        cexp (2 * π * I * a) ^ (2 * M) * n29_FI (π / 18) x (a / z9_b x)) := T14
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
  have hJ : ‖P * J‖ ≤ 1 / (2 * Real.sqrt 2 * Real.sin (π * a)) :=
    (n43_lemmaJ hx (by positivity) (by linarith) ha0 ha1).2.2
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
  have dec : n51_F a M - Mn = I * e * (P * J) - I * e * (P * (I1 - M13)) +
      Mn * (cexp (n51_t x / 6) - 1) + I * e * z ^ (2 * M) * (P * I2) := by
    rw [hF]; linear_combination hmain
  rw [dec]
  have n1 : ‖I * e * (P * J)‖ = ‖P * J‖ := by rw [norm_mul, norm_mul, norm_I, he]; ring
  have n2 : ‖I * e * (P * (I1 - M13))‖ = ‖P * (I1 - M13)‖ := by
    rw [norm_mul, norm_mul, norm_I, he]; ring
  have n4 : ‖I * e * z ^ (2 * M) * (P * I2)‖ = ‖P * I2‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, he, norm_pow, hz]; ring
  have hsq : Real.sqrt (1 / x) = Real.sqrt (2 * M) := by rw [hxdef]; congr 1; field_simp
  have hex : (n51_V13 a (Complex.log W)).im / (2 * π * x) =
      (n51_V13 a (Complex.log W)).im * (2 * M) / (2 * π) := by
    rw [hxdef]; field_simp
  rw [hsq, hex] at hI2
  have hKx : K / (2 * M) = K * x := by rw [hxdef]; ring
  rw [hKx]
  have hMn0 : 0 ≤ ‖Mn‖ := norm_nonneg _
  have hexp0 : 0 ≤ Real.sqrt (2 * M) *
      Real.exp ((n51_V13 a (Complex.log W)).im * (2 * M) / (2 * π)) := by positivity
  have t1 : C1 * x * ‖Mn‖ ≤ |C1| * x * ‖Mn‖ := by gcongr; exact le_abs_self _
  have t2 : C2 * Real.sqrt (2 * M) *
      Real.exp ((n51_V13 a (Complex.log W)).im * (2 * M) / (2 * π)) ≤
      K * Real.sqrt (2 * M) *
        Real.exp ((n51_V13 a (Complex.log W)).im * (2 * M) / (2 * π)) := by
    rw [mul_assoc, mul_assoc]; gcongr
    rw [hK]; linarith [le_abs_self C2, abs_nonneg C1]
  have t3 : ‖Mn * (cexp (n51_t x / 6) - 1)‖ ≤ π * x * ‖Mn‖ := by
    rw [norm_mul]; nlinarith
  have t4 : (|C1| + π) * x * ‖Mn‖ ≤ K * x * ‖Mn‖ := by
    have : |C1| + π ≤ K := by rw [hK]; linarith [abs_nonneg C2]
    gcongr
  calc ‖I * e * (P * J) - I * e * (P * (I1 - M13)) + Mn * (cexp (n51_t x / 6) - 1) +
        I * e * z ^ (2 * M) * (P * I2)‖
      ≤ ‖I * e * (P * J)‖ + ‖I * e * (P * (I1 - M13))‖ + ‖Mn * (cexp (n51_t x / 6) - 1)‖ +
        ‖I * e * z ^ (2 * M) * (P * I2)‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ _ := by rw [n1, n2, n4]; nlinarith

/-- `|Main| = c·X^{1/2}·e^{κX}` at `x = 1/X`, `c = |1 + W|·|W|^{1/2}/(2|1 + 2W|)^{1/2}`,
`κ = −Im V(w₀)/(2π)`. -/
lemma n51_norm_Main15 (a : ℝ) {W : ℂ} (hWi : 0 < W.im) {X : ℝ} (hX : 0 < X) :
    ‖n51_Main15 a W (1 / X)‖ = ‖1 + W‖ * Real.sqrt ‖W‖ / Real.sqrt (2 * ‖1 + 2 * W‖) *
      Real.sqrt X * Real.exp (-(n51_V13 a (Complex.log W)).im / (2 * π) * X) := by
  have hpi := Real.pi_pos
  have h2i : 0 < (1 + 2 * W).im := by simp; linarith
  have n2 : 1 + 2 * W ≠ 0 := fun h ↦ by rw [h] at h2i; simp at h2i
  have hr2 : 0 < ‖1 + 2 * W‖ := norm_pos_iff.2 n2
  have hW0 : W ≠ 0 := fun h ↦ by rw [h] at hWi; simp at hWi
  rw [n51_Main15, norm_mul, norm_mul, norm_mul]
  have e1 : ‖cexp (Complex.log W / 2)‖ = Real.sqrt ‖W‖ := by
    rw [Complex.norm_exp, show (Complex.log W / 2).re = Real.log ‖W‖ / 2 by simp [Complex.log_re],
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos (norm_pos_iff.2 hW0)]
    ring_nf
  have e2 : ‖(π / (n51_t (1 / X) * (1 + 2 * W))) ^ (1 / 2 : ℂ)‖ =
      Real.sqrt X / Real.sqrt (2 * ‖1 + 2 * W‖) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real,
      ← Real.sqrt_eq_rpow, norm_div, norm_mul, n51_t]
    have : ‖(-2 * π * I * ((1 / X : ℝ) : ℂ))‖ = 2 * π / X := by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, norm_I, Complex.norm_real,
        Real.norm_of_nonneg hpi.le, Real.norm_of_nonneg (by positivity)]
      simp; field_simp
    rw [this, Complex.norm_real, Real.norm_of_nonneg hpi.le,
      show π / (2 * π / X * ‖1 + 2 * W‖) = X / (2 * ‖1 + 2 * W‖) by field_simp,
      Real.sqrt_div' _ (by positivity)]
  have e3 : ‖cexp ((n51_V13 a (Complex.log W) + π ^ 2 / 12) / n51_t (1 / X))‖ =
      Real.exp (-(n51_V13 a (Complex.log W)).im / (2 * π) * X) := by
    rw [Complex.norm_exp]
    congr 1
    set V := n51_V13 a (Complex.log W)
    have : (V + π ^ 2 / 12) / n51_t (1 / X) =
        (V + ((π ^ 2 / 12 : ℝ) : ℂ)) * (I * ((X / (2 * π) : ℝ) : ℂ)) := by
      rw [n51_t]; push_cast; field_simp; ring_nf; rw [I_sq]; ring
    rw [this]
    simp only [mul_re, mul_im, add_re, add_im, I_re, I_im, ofReal_re, ofReal_im]
    field_simp
    ring
  rw [e1, e2, e3]
  ring

/-- **Volume growth**: `(1/X)·log|F(z; e^{2πi/X})| → Vol(z)/2π` along even `X`, given the
hypotheses of `n51_thm15_of`. -/
theorem n51_thm15_lim_of {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {W : ℂ}
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im)
    (h13 : ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI (π / 18) x ((a - 1) / z9_b x) - n51_M13 a W x‖ ≤ C * x * ‖n51_M13 a W x‖)
    (hPI : ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n33_P x * n29_FI (π / 18) x (a / z9_b x)‖ ≤
        C * Real.sqrt (1 / x) * Real.exp ((n51_V13 a (Complex.log W)).im / (2 * π * x))) :
    Tendsto (fun M : ℕ ↦ Real.log ‖n51_F a M‖ / (2 * M)) atTop
      (𝓝 (-(n51_V13 a (Complex.log W)).im / (2 * π))) := by
  have hpi := Real.pi_pos
  obtain ⟨K, M₀, hK⟩ := n51_thm15_of ha0 ha1 hW hWi h13 hPI
  set V := n51_V13 a (Complex.log W) with hV
  set κ := -V.im / (2 * π) with hκ
  have hκ0 : 0 < κ := by
    have := n51_vol_pos ha0 ha1 hW hWi
    rw [hκ]; apply div_pos _ (by positivity)
    have h' : V.im < 0 := by rw [hV, n51_V13]; exact this
    linarith
  have h1i : 0 < (1 + W).im := by simp; exact hWi
  have n1 : 1 + W ≠ 0 := fun h ↦ by rw [h] at h1i; simp at h1i
  have hW0 : W ≠ 0 := fun h ↦ by rw [h] at hWi; simp at hWi
  set c := ‖1 + W‖ * Real.sqrt ‖W‖ / Real.sqrt (2 * ‖1 + 2 * W‖) with hc
  have hc0 : 0 < c := by
    have : 0 < ‖1 + 2 * W‖ := norm_pos_iff.2 fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have : 0 < ‖W‖ := norm_pos_iff.2 hW0
    have : 0 < ‖1 + W‖ := norm_pos_iff.2 n1
    positivity
  set B := 1 / (2 * Real.sqrt 2 * Real.sin (π * a)) with hB
  have hB0 : 0 ≤ B := by
    have : 0 < Real.sin (π * a) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    positivity
  -- eventually: X ≥ 4|K| + 1 and c·e^{κX} ≥ 4B + 4|K| + 4
  have hexp : Tendsto (fun M : ℕ ↦ c * Real.exp (κ * (2 * M))) atTop atTop := by
    refine Tendsto.const_mul_atTop hc0 (Real.tendsto_exp_atTop.comp ?_)
    refine Tendsto.const_mul_atTop hκ0 ?_
    exact Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have ev1 := hexp.eventually_ge_atTop (4 * B + 4 * |K| + 4)
  have ev2 : ∀ᶠ M : ℕ in atTop, 4 * |K| + 1 ≤ 2 * (M : ℝ) :=
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have ev3 : ∀ᶠ M : ℕ in atTop, M₀ ≤ M := eventually_ge_atTop M₀
  -- bounds on log|F|
  have hbd : ∀ᶠ M : ℕ in atTop,
      Real.log (c / 2) + Real.log (Real.sqrt (2 * M)) + κ * (2 * M) ≤ Real.log ‖n51_F a M‖ ∧
      Real.log ‖n51_F a M‖ ≤ Real.log (3 * c) + Real.log (Real.sqrt (2 * M)) + κ * (2 * M) := by
    filter_upwards [ev1, ev2, ev3] with M h1 h2 h3
    have hX : (0 : ℝ) < 2 * M := by linarith [abs_nonneg K]
    have hk := hK M h3
    have hA := n51_norm_Main15 a hWi hX
    rw [show (1 : ℝ) / (2 * M) = 1 / (2 * M) from rfl] at hk
    set A := ‖n51_Main15 a W (1 / (2 * M))‖ with hAdef
    set s := Real.sqrt (2 * M) with hs
    have hs1 : 1 ≤ s := by
      rw [hs, Real.one_le_sqrt]; linarith [abs_nonneg K]
    have hAeq : A = c * Real.exp (κ * (2 * M)) * s := by
      rw [hA]; ring
    have hEv : Real.exp (V.im * (2 * M) / (2 * π)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : V.im < 0 := by
        have := hκ0; rw [hκ] at this
        by_contra h; push Not at h
        have : -V.im / (2 * π) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        linarith
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      nlinarith
    have hKX : K / (2 * M) ≤ 1 / 4 := by
      rw [div_le_iff₀ hX]; linarith [le_abs_self K]
    have hKs : K * s * Real.exp (V.im * (2 * M) / (2 * π)) ≤ |K| * s := by
      calc K * s * Real.exp (V.im * (2 * M) / (2 * π)) ≤
          |K| * s * Real.exp (V.im * (2 * M) / (2 * π)) := by
            gcongr; exact le_abs_self K
        _ ≤ |K| * s * 1 := by gcongr
        _ = |K| * s := by ring
    have hbig : 4 * B + 4 * |K| * s ≤ A := by
      rw [hAeq]; nlinarith [abs_nonneg K]
    have hdiff := norm_sub_norm_le (n51_F a M) (n51_Main15 a W (1 / (2 * M)))
    have hdiff2 := norm_sub_norm_le (n51_Main15 a W (1 / (2 * M))) (n51_F a M)
    rw [norm_sub_rev] at hdiff2
    have hA0 : 0 ≤ A := norm_nonneg _
    have hKA : K / (2 * M) * A ≤ A / 4 := by nlinarith
    have hlow : c / 2 * s * Real.exp (κ * (2 * M)) ≤ ‖n51_F a M‖ := by
      have : A / 2 ≤ ‖n51_F a M‖ := by nlinarith
      calc c / 2 * s * Real.exp (κ * (2 * M)) = A / 2 := by rw [hAeq]; ring
        _ ≤ _ := this
    have hup : ‖n51_F a M‖ ≤ 3 * c * s * Real.exp (κ * (2 * M)) := by
      have : ‖n51_F a M‖ ≤ 3 * A := by nlinarith
      calc ‖n51_F a M‖ ≤ 3 * A := this
        _ = _ := by rw [hAeq]; ring
    have hpos : 0 < c / 2 * s * Real.exp (κ * (2 * M)) := by positivity
    constructor
    · have := Real.log_le_log hpos hlow
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_exp] at this
    · have := Real.log_le_log (hpos.trans_le hlow) hup
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_exp] at this
  -- the squeeze
  have hX : Tendsto (fun M : ℕ ↦ 2 * (M : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun M : ℕ ↦ Real.log (2 * (M : ℝ)) / (2 * M)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hX
  have hinv : Tendsto (fun M : ℕ ↦ 1 / (2 * (M : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hX
  have hg : ∀ C0 : ℝ, Tendsto (fun M : ℕ ↦
      (C0 + Real.log (Real.sqrt (2 * M)) + κ * (2 * M)) / (2 * M)) atTop (𝓝 κ) := by
    intro C0
    have hlim : Tendsto (fun M : ℕ ↦ C0 * (1 / (2 * (M : ℝ))) +
        Real.log (2 * (M : ℝ)) / (2 * M) / 2 + κ) atTop (𝓝 (C0 * 0 + 0 / 2 + κ)) :=
      ((hinv.const_mul C0).add (hlog.div_const 2)).add tendsto_const_nhds
    rw [mul_zero, zero_div, zero_add, zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    rw [Real.log_sqrt (by positivity)]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hg (Real.log (c / 2)))
    (hg (Real.log (3 * c))) ?_ ?_
  · filter_upwards [hbd, eventually_gt_atTop 0] with M h hM
    have hM0 : (0 : ℝ) < 2 * M := by
      have : (0 : ℝ) < M := by exact_mod_cast hM
      linarith
    exact div_le_div_of_nonneg_right h.1 hM0.le
  · filter_upwards [hbd, eventually_gt_atTop 0] with M h hM
    have hM0 : (0 : ℝ) < 2 * M := by
      have : (0 : ℝ) < M := by exact_mod_cast hM
      linarith
    exact div_le_div_of_nonneg_right h.2 hM0.le

end MockTheta.N51
