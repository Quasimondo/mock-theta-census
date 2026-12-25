module

public import MockTheta.N51T15Fin
import Mathlib.Tactic

/-!
# v27 Theorem 15′: Theorem 15 with the error written out

Notation of v22, v23, v27 §1 (`MockTheta.N51`): `0 < a < 1`, `z = e^{2πia}`, `W` the root of
`W² + W = 1/z` with `Im W > 0`, `w₀ = Log W`, `V(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)`
(`n51_V13 a`), `Vol = −Im V(w₀)`, `X = 2M` even, `x = 1/X`, `t = −2πi/X`,
`Π = (1 + W)·W^{1/2}·(π/(t(1 + 2W)))^{1/2}·e^{(V(w₀) + π²/12)/t}` (`n51_Main15 a W x`),
`κ = X·Vol/2π`, and the three pieces of Theorem 14 of v22
`F = −iPe^{−πia}·I((a−1)/b) + iPe^{−πia}·J(a/b) + iPe^{−πia}·z^X·I(a/b)`.

* `n54_a_dec`: `|P·I(a/b)| = (X/2)^{1/2}·(|W|/|1 + 2W|)^{1/2}·e^{−κ}·(1 + O(1/X))` (Theorem 7 of
  v19 at the lower root `−1 − W`, and `Im V₇(Log(−1 − W)) = −Im V(w₀)`);
* `n54_a_grow`: `−iPe^{−πia}·I((a−1)/b) = Π·(1 + O(1/X))` (Theorem 13 (a) of v22 and
  `−iPe^{−πia}·M₁₃ = Π·e^{t/6}`);
* `n54_a_thm15p`: **Theorem 15′**.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N54

open MockTheta.N33 MockTheta.N29 MockTheta.N47 MockTheta.N43 MockTheta.N51 MockTheta.Z9
  QSeries.Modular

/-- The asymptotics of `|P·I(a/b)|` at real `x → 0⁺`:
`| |P·I(a/b)| − D(x) | ≤ C·x·D(x)`,
`D(x) = (1/(2x))^{1/2}·(|W|/|1 + 2W|)^{1/2}·e^{Im V(w₀)/(2πx)}`. -/
theorem n54_a_dec {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {W : ℂ}
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      |‖n33_P x * n29_FI (π / 18) x (a / z9_b x)‖ - Real.sqrt (1 / (2 * x)) *
          Real.sqrt (‖W‖ / ‖1 + 2 * W‖) *
          Real.exp ((n51_V13 a (Complex.log W)).im / (2 * π * x))| ≤
        C * x * (Real.sqrt (1 / (2 * x)) * Real.sqrt (‖W‖ / ‖1 + 2 * W‖) *
          Real.exp ((n51_V13 a (Complex.log W)).im / (2 * π * x))) := by
  have hpi := Real.pi_pos
  have hW7 : (-1 - W) ^ 2 + (-1 - W) = cexp (-(2 * π * I * a)) := by rw [← hW]; ring
  have hW7i : (-1 - W).im < 0 := by simp; linarith
  obtain ⟨C, x₁, hx₁, h⟩ := n51_dec_thm7 ha0 ha1 hW7 hW7i (δ := π / 18) (by positivity)
    (by linarith)
  have hrel := n51_vol_rel ha0 ha1 hW hWi
  set r := ‖1 + (-1 - W)‖ / ‖1 + 2 * (-1 - W)‖ with hr
  have hr' : r = ‖W‖ / ‖1 + 2 * W‖ := by
    rw [hr, show 1 + (-1 - W) = -W by ring, show 1 + 2 * (-1 - W) = -(1 + 2 * W) by ring,
      norm_neg, norm_neg]
  refine ⟨C, x₁, hx₁, fun x hx hxx ↦ ?_⟩
  have hk := h x hx hxx
  set Mx := 1 / (2 * π * z9_b x) *
      (2 * π * (-2 * π * I * x) * (1 + (-1 - W)) / (1 + 2 * (-1 - W))) ^ (1 / 2 : ℂ) *
      cexp ((-(Complex.log (-1 - W) ^ 2 / 2) - 2 * π * I * a * Complex.log (-1 - W) +
        MockTheta.V189.Li2c (-cexp (Complex.log (-1 - W)))) / (-2 * π * I * x)) with hMx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hnM : ‖Mx‖ = Real.sqrt r *
      Real.exp ((n51_V13 a (Complex.log W)).im / (2 * π * x)) := by
    rw [hMx, norm_mul, norm_mul]
    have e1 : ‖1 / (2 * π * z9_b x)‖ = 1 / (2 * π * Real.sqrt x) := by
      rw [n29_b_real hx, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hpi.le, Real.norm_of_nonneg hs.le]
      simp
    have e2 : ‖(2 * π * (-2 * π * I * x) * (1 + (-1 - W)) / (1 + 2 * (-1 - W))) ^
        (1 / 2 : ℂ)‖ = 2 * π * Real.sqrt x * Real.sqrt r := by
      have hn : ‖2 * π * (-2 * π * I * x) * (1 + (-1 - W)) / (1 + 2 * (-1 - W))‖ =
          (2 * π) ^ 2 * x * r := by
        have : (2 : ℂ) * π * (-2 * π * I * x) = ((-(2 * π) ^ 2 * x : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [this, norm_div, norm_mul, norm_mul, norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by nlinarith [sq_nonneg (2 * π)]), hr]
        ring
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real,
        ← Real.sqrt_eq_rpow, hn, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have e3 : ‖cexp ((-(Complex.log (-1 - W) ^ 2 / 2) - 2 * π * I * a * Complex.log (-1 - W) +
        MockTheta.V189.Li2c (-cexp (Complex.log (-1 - W)))) / (-2 * π * I * x))‖ =
        Real.exp ((n51_V13 a (Complex.log W)).im / (2 * π * x)) := by
      rw [Complex.norm_exp]
      congr 1
      set V := -(Complex.log (-1 - W) ^ 2 / 2) - 2 * π * I * a * Complex.log (-1 - W) +
        MockTheta.V189.Li2c (-cexp (Complex.log (-1 - W))) with hV
      have : V / (-2 * π * I * x) = V * (I * ((1 / (2 * π * x) : ℝ) : ℂ)) := by
        push_cast; field_simp; ring_nf; rw [I_sq]; ring
      rw [this]
      simp only [mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_im]
      rw [hrel, n51_V13]
      field_simp
      ring
    rw [e1, e2, e3]
    field_simp
  have hP := n51_norm_P hx
  have hD : ‖n33_P x‖ * ‖Mx‖ = Real.sqrt (1 / (2 * x)) * Real.sqrt (‖W‖ / ‖1 + 2 * W‖) *
      Real.exp ((n51_V13 a (Complex.log W)).im / (2 * π * x)) := by
    rw [hP, hnM, ← hr', show (1 : ℝ) / (2 * x) = 1 / 2 * (1 / x) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_div' _ hx.le]
    have hs2 : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
      rw [Real.sqrt_div' _ (by norm_num), Real.sqrt_one]
    rw [hs2]
    simp only [Real.sqrt_one]
    field_simp
  rw [← hD, norm_mul]
  have h1 := abs_norm_sub_norm_le (n29_FI (π / 18) x (a / z9_b x)) Mx
  rw [← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg _)]
  calc ‖n33_P x‖ * |‖n29_FI (π / 18) x (a / z9_b x)‖ - ‖Mx‖|
      ≤ ‖n33_P x‖ * (C * x * ‖Mx‖) := by gcongr; exact h1.trans hk
    _ = C * x * (‖n33_P x‖ * ‖Mx‖) := by ring

/-- `−iPe^{−πia}·I((a−1)/b) = Π·(1 + ρ₁)`, `|ρ₁| ≤ C·x`, at real `x → 0⁺`. -/
theorem n54_a_grow {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {W : ℂ}
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖-I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x ((a - 1) / z9_b x) -
          n51_Main15 a W x‖ ≤ C * x * ‖n51_Main15 a W x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, x₁, hx₁, h⟩ := n51_I13_bound ha0 ha1 hW hWi
  refine ⟨|C| + π, x₁, hx₁, fun x hx hxx ↦ ?_⟩
  have hmain := n51_main15_eq ha0 ha1 hW hWi hx
  set P := n33_P x
  set e := cexp (-(π * I * a)) with hedef
  set I1 := n29_FI (π / 18) x ((a - 1) / z9_b x)
  set M13 := n51_M13 a W x
  set Mn := n51_Main15 a W x
  have he : ‖e‖ = 1 := by
    rw [hedef, show -((π : ℂ) * I * a) = ((-(π * a)) : ℝ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hE6 : ‖cexp (n51_t x / 6)‖ = 1 := n51_norm_exp_t6 x
  have hE6s : ‖cexp (n51_t x / 6) - 1‖ ≤ π * x := by
    have e1 : n51_t x / 6 = I * ((-(π * x / 3) : ℝ) : ℂ) := by rw [n51_t]; push_cast; ring
    rw [e1]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(π * x / 3))).trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have := mul_pos hpi hx; linarith
  have hPM : ‖P * M13‖ = ‖Mn‖ := by
    have := congrArg norm hmain
    rw [norm_mul, norm_mul, norm_mul, norm_mul, he, hE6, norm_neg, norm_I] at this
    rw [norm_mul]; linarith
  have hI1 : ‖P * (I1 - M13)‖ ≤ C * x * ‖Mn‖ := by
    rw [norm_mul, ← hPM, norm_mul]
    have := h x hx hxx
    calc ‖P‖ * ‖I1 - M13‖ ≤ ‖P‖ * (C * x * ‖M13‖) := by gcongr
      _ = C * x * (‖P‖ * ‖M13‖) := by ring
  have dec : -I * P * e * I1 - Mn = -I * e * (P * (I1 - M13)) +
      Mn * (cexp (n51_t x / 6) - 1) := by linear_combination hmain
  rw [dec]
  have n2 : ‖-I * e * (P * (I1 - M13))‖ = ‖P * (I1 - M13)‖ := by
    rw [norm_mul, norm_mul, norm_neg, norm_I, he]; ring
  have t1 : C * x * ‖Mn‖ ≤ |C| * x * ‖Mn‖ := by gcongr; exact le_abs_self _
  have t3 : ‖Mn * (cexp (n51_t x / 6) - 1)‖ ≤ π * x * ‖Mn‖ := by
    rw [norm_mul]; nlinarith [norm_nonneg Mn]
  calc ‖-I * e * (P * (I1 - M13)) + Mn * (cexp (n51_t x / 6) - 1)‖
      ≤ ‖-I * e * (P * (I1 - M13))‖ + ‖Mn * (cexp (n51_t x / 6) - 1)‖ := norm_add_le _ _
    _ ≤ _ := by rw [n2]; nlinarith

/-- `κ = X·Vol(z)/2π`, `X = 2M`, `Vol(z) = −Im V(w₀)`. -/
def n54_a_kap (a : ℝ) (W : ℂ) (M : ℕ) : ℝ :=
  (2 * M : ℝ) * (-(n51_V13 a (Complex.log W)).im) / (2 * π)

/-- The prefactor `i·P·e^{−πia}` at `x = 1/(2M)`. -/
def n54_a_pre (a : ℝ) (M : ℕ) : ℂ := I * n33_P (n47_x0 M) * cexp (-(π * I * a))

/-- `E_J = i·P·e^{−πia}·J(a/b)` at `x = 1/(2M)`. -/
def n54_a_EJ (a : ℝ) (M : ℕ) : ℂ :=
  n54_a_pre a M * n29_FJ (π / 18) (n47_x0 M) (a / z9_b (n47_x0 M))

/-- `E_dec = i·P·e^{−πia}·z^X·I(a/b)` at `x = 1/(2M)`. -/
def n54_a_Edec (a : ℝ) (M : ℕ) : ℂ :=
  n54_a_pre a M * cexp (2 * π * I * a) ^ (2 * M) *
    n29_FI (π / 18) (n47_x0 M) (a / z9_b (n47_x0 M))

/-- `Π·(1 + ρ₁) = −i·P·e^{−πia}·I((a−1)/b)` at `x = 1/(2M)`. -/
def n54_a_Egrow (a : ℝ) (M : ℕ) : ℂ :=
  -n54_a_pre a M * n29_FI (π / 18) (n47_x0 M) ((a - 1) / z9_b (n47_x0 M))

lemma n54_a_norm_e (a : ℝ) : ‖cexp (-(π * I * a))‖ = 1 := by
  rw [show -((π : ℂ) * I * a) = ((-(π * a)) : ℝ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

lemma n54_a_norm_z (a : ℝ) : ‖cexp (2 * π * I * a)‖ = 1 := by
  rw [show 2 * (π : ℂ) * I * a = ((2 * π * a) : ℝ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

/-- `|W|·|1 + W| = 1`. -/
lemma n54_a_WW {a : ℝ} {W : ℂ} (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) :
    ‖W‖ * ‖1 + W‖ = 1 := by
  rw [← norm_mul, show W * (1 + W) = W ^ 2 + W by ring, hW,
    show -(2 * (π : ℂ) * I * a) = ((-(2 * π * a)) : ℝ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]


lemma n54_a_alg {u w v X : ℝ} (hu : 0 < u) (hv : 0 < v) (hX : 0 ≤ X) (hwu : w * u = 1) :
    u * Real.sqrt w / Real.sqrt (2 * v) * Real.sqrt X =
      Real.sqrt (X / 2) * Real.sqrt (u / v) := by
  have hw : 0 < w := by
    rcases lt_or_ge 0 w with h | h
    · exact h
    · nlinarith
  have h1 : Real.sqrt w * Real.sqrt u = 1 := by
    rw [← Real.sqrt_mul hw.le, hwu, Real.sqrt_one]
  have h2 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div' _ hv.le,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  linear_combination (Real.sqrt X * Real.sqrt u) * h1 - (Real.sqrt X * Real.sqrt w) * h2

/-- **Theorem 15′** of v27 (Theorem 15 with `κ = X·Vol/2π` as the parameter). Let `0 < a < 1`,
`z = e^{2πia}`, `W` the root of `W² + W = 1/z` with `Im W > 0`, `X = 2M`, `x = 1/X`,
`κ = X·Vol(z)/2π`. Then `F(z; e^{2πi/X}) = Π·(1 + ρ₁) + E_J + E_dec` with
(i) `|Π| = (X/2)^{1/2}·|(1 + W)/(1 + 2W)|^{1/2}·e^κ`;
(ii) `Π·(1 + ρ₁) = −iPe^{−πia}·I((a−1)/b)`, `|ρ₁| ≤ C/X`;
(iii) `E_J = iPe^{−πia}·J(a/b)`, `|E_J| ≤ 1/(2√2·sin πa)` for every `X`;
(iv) `E_dec = iPe^{−πia}·z^X·I(a/b)`, `|E_dec| = (X/2)^{1/2}(|W|/|1 + 2W|)^{1/2}e^{−κ}(1 + ρ₂)`,
`|ρ₂| ≤ C′/X`; hence `|F/Π − 1| ≤ C/X + T_J + T_dec·(1 + C′/X)`,
`T_J = e^{−κ}·|(1 + 2W)/(1 + W)|^{1/2}/(2X^{1/2} sin πa)`, `T_dec = |W|·e^{−2κ}`.

Scope: the bounds on `ρ₁`, `ρ₂` and the final inequality for `X ≥ X₀` (`M ≥ M₀`), with
constants depending on `a` (as Theorems 13 (a), 7 give them); `(i)`, the decomposition and
`(iii)` for every even `X ≥ 2`. `F = n51_F a M`, `Π = n51_Main15 a W (1/X)`, `P = n33_P x`,
`I`, `J` are `n29_FI (π/18)`, `n29_FJ (π/18)` at real `x = 1/X`.
[formalises: v27 Theorem 15′] -/
theorem n54_a_thm15p {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {W : ℂ}
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) :
    (∀ M : ℕ, 0 < M → n51_F a M = n54_a_Egrow a M + n54_a_EJ a M + n54_a_Edec a M) ∧
    (∀ M : ℕ, 0 < M → ‖n51_Main15 a W (1 / (2 * M))‖ =
      Real.sqrt (2 * M / 2) * Real.sqrt (‖1 + W‖ / ‖1 + 2 * W‖) *
        Real.exp (n54_a_kap a W M)) ∧
    (∀ M : ℕ, 0 < M → ‖n54_a_EJ a M‖ ≤ 1 / (2 * Real.sqrt 2 * Real.sin (π * a))) ∧
    ∃ C C' : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ‖n54_a_Egrow a M / n51_Main15 a W (1 / (2 * M)) - 1‖ ≤ C / (2 * M) ∧
      |‖n54_a_Edec a M‖ / (Real.sqrt (2 * M / 2) * Real.sqrt (‖W‖ / ‖1 + 2 * W‖) *
          Real.exp (-n54_a_kap a W M)) - 1| ≤ C' / (2 * M) ∧
      ‖n51_F a M / n51_Main15 a W (1 / (2 * M)) - 1‖ ≤ C / (2 * M) +
        Real.exp (-n54_a_kap a W M) * Real.sqrt (‖1 + 2 * W‖ / ‖1 + W‖) /
          (2 * Real.sqrt (2 * M) * Real.sin (π * a)) +
        ‖W‖ * Real.exp (-(2 * n54_a_kap a W M)) * (1 + C' / (2 * M)) := by
  have hpi := Real.pi_pos
  have hW0 : W ≠ 0 := fun h ↦ by rw [h] at hWi; simp at hWi
  have h1i : 0 < (1 + W).im := by simp; exact hWi
  have h2i : 0 < (1 + 2 * W).im := by simp; linarith
  have hu : 0 < ‖1 + W‖ := norm_pos_iff.2 fun h ↦ by rw [h] at h1i; simp at h1i
  have hv : 0 < ‖1 + 2 * W‖ := norm_pos_iff.2 fun h ↦ by rw [h] at h2i; simp at h2i
  have hw : 0 < ‖W‖ := norm_pos_iff.2 hW0
  have hwu := n54_a_WW hW
  have hsin : 0 < Real.sin (π * a) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  -- (i)
  have hI : ∀ M : ℕ, 0 < M → ‖n51_Main15 a W (1 / (2 * M))‖ =
      Real.sqrt (2 * M / 2) * Real.sqrt (‖1 + W‖ / ‖1 + 2 * W‖) *
        Real.exp (n54_a_kap a W M) := by
    intro M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    rw [n51_norm_Main15 a hWi (X := 2 * M) (by positivity),
      n54_a_alg hu hv (by positivity) hwu, n54_a_kap]
    congr 2; ring
  -- the decomposition
  have hdec : ∀ M : ℕ, 0 < M →
      n51_F a M = n54_a_Egrow a M + n54_a_EJ a M + n54_a_Edec a M := by
    intro M hM
    have T14 := n51_thm14 hM ha1.le
    rw [n51_F, T14]
    simp only [n54_a_Egrow, n54_a_EJ, n54_a_Edec, n54_a_pre]
    ring
  -- (iii)
  have hJ : ∀ M : ℕ, 0 < M → ‖n54_a_EJ a M‖ ≤ 1 / (2 * Real.sqrt 2 * Real.sin (π * a)) := by
    intro M hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have hx : (0 : ℝ) < 1 / (2 * M) := by positivity
    have := (n43_lemmaJ hx (δ := π / 18) (by positivity) (by linarith) ha0 ha1).2.2
    have e : ‖n54_a_EJ a M‖ = ‖n33_P (1 / (2 * M) : ℝ) *
        n29_FJ (π / 18) (1 / (2 * M) : ℝ) (a / z9_b (1 / (2 * M) : ℝ))‖ := by
      rw [n54_a_EJ, n54_a_pre, norm_mul, norm_mul, norm_mul, norm_I, n54_a_norm_e, norm_mul]
      simp only [one_mul, mul_one]
      rfl
    rw [e]; exact this
  refine ⟨hdec, hI, hJ, ?_⟩
  -- the asymptotic part
  obtain ⟨C1, x1, hx1, h1⟩ := n54_a_grow ha0 ha1 hW hWi
  obtain ⟨C2, x2, hx2, h2⟩ := n54_a_dec ha0 ha1 hW hWi
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / (2 * min x1 x2))
  refine ⟨C1, C2, M₀ + 1, fun M hM ↦ ?_⟩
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
  have hCx : ∀ C : ℝ, C / (2 * M) = C * x := fun C ↦ by rw [hxdef]; ring
  set Pi := n51_Main15 a W x with hPidef
  set κ := n54_a_kap a W M with hκ
  have hPin : ‖Pi‖ = Real.sqrt (2 * M / 2) * Real.sqrt (‖1 + W‖ / ‖1 + 2 * W‖) * Real.exp κ :=
    hI M hM1
  have hPipos : 0 < ‖Pi‖ := by rw [hPin]; positivity
  have hPi0 : Pi ≠ 0 := norm_pos_iff.1 hPipos
  -- (ii)
  have hgrow : ‖n54_a_Egrow a M / Pi - 1‖ ≤ C1 * x := by
    have e : n54_a_Egrow a M = -I * n33_P x * cexp (-(π * I * a)) *
        n29_FI (π / 18) x ((a - 1) / z9_b x) := by
      simp only [n54_a_Egrow, n54_a_pre, hcast]; ring
    rw [e, div_sub_one hPi0, norm_div, div_le_iff₀ hPipos]
    exact h1 x hx hxa
  -- (iv)
  set D := Real.sqrt (2 * M / 2) * Real.sqrt (‖W‖ / ‖1 + 2 * W‖) * Real.exp (-κ) with hD
  have hDpos : 0 < D := by positivity
  have hEd : ‖n54_a_Edec a M‖ = ‖n33_P x * n29_FI (π / 18) x (a / z9_b x)‖ := by
    rw [n54_a_Edec, n54_a_pre, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, n54_a_norm_e,
      norm_pow, n54_a_norm_z, norm_mul]
    simp only [one_mul, mul_one, one_pow]
    rfl
  have hDx : Real.sqrt (1 / (2 * x)) * Real.sqrt (‖W‖ / ‖1 + 2 * W‖) *
      Real.exp ((n51_V13 a (Complex.log W)).im / (2 * π * x)) = D := by
    rw [hD, hκ, n54_a_kap]
    congr 3
    · rw [hxdef]; field_simp
    · rw [hxdef]; field_simp
  have hdecb : |‖n54_a_Edec a M‖ / D - 1| ≤ C2 * x := by
    have := h2 x hx hxb
    rw [hDx, ← hEd] at this
    rw [div_sub_one hDpos.ne', abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
    exact this
  refine ⟨by rw [hCx]; exact hgrow, by rw [hCx]; exact hdecb, ?_⟩
  -- the final inequality
  have hsplit : n51_F a M / Pi - 1 =
      (n54_a_Egrow a M / Pi - 1) + n54_a_EJ a M / Pi + n54_a_Edec a M / Pi := by
    rw [hdec M hM1]; field_simp; ring
  have hTJ : 1 / (2 * Real.sqrt 2 * Real.sin (π * a)) / ‖Pi‖ =
      Real.exp (-κ) * Real.sqrt (‖1 + 2 * W‖ / ‖1 + W‖) /
        (2 * Real.sqrt (2 * M) * Real.sin (π * a)) := by
    rw [hPin, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div' _ hv.le,
      Real.sqrt_div' _ hu.le, Real.exp_neg]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hsM : 0 < Real.sqrt (2 * M) := Real.sqrt_pos.2 (by positivity)
    have hsu : 0 < Real.sqrt ‖1 + W‖ := Real.sqrt_pos.2 hu
    have hsv : 0 < Real.sqrt ‖1 + 2 * W‖ := Real.sqrt_pos.2 hv
    field_simp
  have hTd : D / ‖Pi‖ = ‖W‖ * Real.exp (-(2 * κ)) := by
    rw [hPin, hD]
    have hsM : 0 < Real.sqrt (2 * M / 2) := Real.sqrt_pos.2 (by positivity)
    have hr : Real.sqrt (‖W‖ / ‖1 + 2 * W‖) / Real.sqrt (‖1 + W‖ / ‖1 + 2 * W‖) = ‖W‖ := by
      have hq : ‖W‖ / ‖1 + 2 * W‖ = ‖W‖ ^ 2 * (‖1 + W‖ / ‖1 + 2 * W‖) := by
        rw [mul_div_assoc']; congr 1; linear_combination (-‖W‖) * hwu
      have hs0 : Real.sqrt (‖1 + W‖ / ‖1 + 2 * W‖) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      rw [hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw.le, mul_div_assoc, div_self hs0,
        mul_one]
    have he : Real.exp (-κ) / Real.exp κ = Real.exp (-(2 * κ)) := by
      rw [← Real.exp_sub]; ring_nf
    rw [show Real.sqrt (2 * M / 2) * Real.sqrt (‖W‖ / ‖1 + 2 * W‖) * Real.exp (-κ) /
        (Real.sqrt (2 * M / 2) * Real.sqrt (‖1 + W‖ / ‖1 + 2 * W‖) * Real.exp κ) =
        Real.sqrt (‖W‖ / ‖1 + 2 * W‖) / Real.sqrt (‖1 + W‖ / ‖1 + 2 * W‖) *
          (Real.exp (-κ) / Real.exp κ) by field_simp, hr, he]
  have hEJb : ‖n54_a_EJ a M / Pi‖ ≤ Real.exp (-κ) * Real.sqrt (‖1 + 2 * W‖ / ‖1 + W‖) /
      (2 * Real.sqrt (2 * M) * Real.sin (π * a)) := by
    rw [norm_div, ← hTJ]
    exact div_le_div_of_nonneg_right (hJ M hM1) hPipos.le
  have hEdb : ‖n54_a_Edec a M / Pi‖ ≤ ‖W‖ * Real.exp (-(2 * κ)) * (1 + C2 * x) := by
    rw [norm_div, ← hTd]
    have h3 : ‖n54_a_Edec a M‖ / D ≤ 1 + C2 * x := by
      have := (abs_le.1 hdecb).2; linarith
    calc ‖n54_a_Edec a M‖ / ‖Pi‖ = ‖n54_a_Edec a M‖ / D * (D / ‖Pi‖) := by
          field_simp
      _ ≤ (1 + C2 * x) * (D / ‖Pi‖) := by gcongr
      _ = D / ‖Pi‖ * (1 + C2 * x) := by ring
  rw [hsplit, hCx, hCx]
  calc ‖(n54_a_Egrow a M / Pi - 1) + n54_a_EJ a M / Pi + n54_a_Edec a M / Pi‖
      ≤ ‖n54_a_Egrow a M / Pi - 1‖ + ‖n54_a_EJ a M / Pi‖ + ‖n54_a_Edec a M / Pi‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ _ := by gcongr

end MockTheta.N54
