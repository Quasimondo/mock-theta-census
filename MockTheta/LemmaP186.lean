module

public import MockTheta.LemmaP185
public import MockTheta.LemmaP184
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# v189: Lemma P186, the circle away from `q = ±1`

`S(t, β) = Σ_{m≥1} e^{−mt/2}/(m|1 − e^{−2mt+imβ}|)` (Lemma P185 (a)), `N = ⌊t^{−1/2}⌋`, and
`|β/(2π) − h/k| ≤ 1/(kN)` with `h`, `k` coprime, `1 ≤ k ≤ N` (Dirichlet):
(a) `S ≤ π²/(12k²t) + Ct^{−1/2}log(1/t)` for `k ≥ 2`;
(b) `S ≤ π²/(6|2t − iβ₀|) + Ct^{−1/2}log(1/t)` for `k = 1`, `β₀ = β − 2πh`;
(c) `|𝒪(e^{−t+iθ})| ≤ 2t^{−1/2}exp(π²/(48t) + Ct^{−1/2}log(1/t))` for `λt ≤ |θ| ≤ π − λt`.
The constant is explicit, `C = 20`.

Each term is bounded by one of `1/(2m²t) + e^{−mt/2}/m` (from `|1 − Q^m| ≥ 1 − e^{−2mt}`), `k/m`
(from `|1 − re^{2iψ}|² = (1 − r)² + 4r·sin²ψ` and `|sin πx| ≥ 2‖x‖`) or, for `k = 1`,
`1/(m²|y|) + 10/m` (from `1/|1 − e^{−w}| ≤ 1/|w| + 10` on `Re w > 0`, `|Im w| ≤ π`, which
replaces the continuity argument of the addendum); the four model sums are `ζ(2)`, a tail of
`Σ1/m²`, a harmonic sum and `−log(1 − e^{−t/2})`. Part (c) from Lemmas P184 and P185 (a) and the
Gaussian integral.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.V189

/-! ### The factors `|1 − Q^m|` -/

/-- `|1 − re^{2iψ}|² = (1 − r)² + 4r·sin²ψ`. -/
lemma norm_one_sub_sq (r ψ : ℝ) :
    ‖1 - (r : ℂ) * cexp ((2 * ψ : ℝ) * I)‖ ^ 2 = (1 - r) ^ 2 + 4 * r * Real.sin ψ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have he : cexp ((2 * ψ : ℝ) * I) = (Real.cos (2 * ψ) : ℂ) + (Real.sin (2 * ψ) : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : (1 - (r : ℂ) * cexp ((2 * ψ : ℝ) * I)).re = 1 - r * Real.cos (2 * ψ) := by
    rw [he]; generalize Real.cos (2 * ψ) = c; generalize Real.sin (2 * ψ) = d; simp
  have him : (1 - (r : ℂ) * cexp ((2 * ψ : ℝ) * I)).im = -(r * Real.sin (2 * ψ)) := by
    rw [he]; generalize Real.cos (2 * ψ) = c; generalize Real.sin (2 * ψ) = d; simp
  rw [hre, him, Real.cos_two_mul, Real.sin_two_mul]
  have := Real.sin_sq_add_cos_sq ψ
  linear_combination (4 * r ^ 2 * Real.cos ψ ^ 2 - 4 * r) * this

lemma norm_one_sub_ge (r ψ : ℝ) (hr : 0 ≤ r) :
    2 * √r * |Real.sin ψ| ≤ ‖1 - (r : ℂ) * cexp ((2 * ψ : ℝ) * I)‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [norm_one_sub_sq, mul_pow, mul_pow, Real.sq_sqrt hr, sq_abs]
  nlinarith [sq_nonneg (1 - r)]

lemma norm_one_sub_ge' (r ψ : ℝ) (hr : 0 ≤ r) :
    |1 - r| ≤ ‖1 - (r : ℂ) * cexp ((2 * ψ : ℝ) * I)‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [norm_one_sub_sq, sq_abs]
  nlinarith [sq_nonneg (Real.sin ψ)]

lemma abs_sin_ge {y : ℝ} (hy : |y| ≤ π / 2) : 2 / π * |y| ≤ |Real.sin y| := by
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h] at hy ⊢
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos]))]
    exact Real.mul_le_sin h hy
  · rw [abs_of_neg h] at hy ⊢
    have h1 := Real.mul_le_sin (by linarith) hy
    rw [Real.sin_neg] at h1
    rw [abs_of_neg (by nlinarith [Real.pi_pos, div_pos two_pos Real.pi_pos])]
    linarith

/-- The terms of `S(t, β)`, from `m = 0` (that term is `0`). -/
def Tm (t β : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-((m : ℝ) * t / 2)) / ((m : ℝ) * ‖1 - cexp ((m : ℂ) * (-2 * t + β * I))‖)

lemma Tm_nonneg (t β : ℝ) (m : ℕ) : 0 ≤ Tm t β m := by unfold Tm; positivity

lemma Qm_eq (t β : ℝ) (m : ℕ) : cexp ((m : ℂ) * (-2 * t + β * I)) =
    (Real.exp (-2 * m * t) : ℂ) * cexp ((2 * (m * β / 2) : ℝ) * I) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

/-- `T_m ≤ 1/(2m²t) + e^{−mt/2}/m`. -/
lemma Tm_le_gen {t β : ℝ} (ht : 0 < t) {m : ℕ} (hm : 1 ≤ m) :
    Tm t β m ≤ 1 / (2 * (m : ℝ) ^ 2 * t) + Real.exp (-((m : ℝ) * t / 2)) / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set x := 2 * (m : ℝ) * t with hx
  have hx0 : 0 < x := by positivity
  set E := Real.exp (-((m : ℝ) * t / 2))
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith)
  set D := ‖1 - cexp ((m : ℂ) * (-2 * t + β * I))‖
  have hD : x / (1 + x) ≤ D := by
    have h1 := norm_one_sub_ge' (Real.exp (-2 * m * t)) (m * β / 2) (Real.exp_pos _).le
    rw [← Qm_eq] at h1
    refine le_trans ?_ (le_trans (le_abs_self _) h1)
    have h2 : Real.exp (-2 * m * t) ≤ 1 / (1 + x) := by
      rw [show -2 * (m : ℝ) * t = -x by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])
    have h3 : x / (1 + x) = 1 - 1 / (1 + x) := by field_simp; ring
    linarith
  have hD0 : 0 < x / (1 + x) := by positivity
  calc Tm t β m = E / (m * D) := rfl
    _ ≤ E / (m * (x / (1 + x))) :=
      div_le_div_of_nonneg_left hE0.le (by positivity) (mul_le_mul_of_nonneg_left hD hm0.le)
    _ = E / (m * x) + E / m := by field_simp
    _ ≤ 1 / (m * x) + E / m := by gcongr
    _ = _ := by rw [hx]; field_simp

lemma exp_neg_re_im (w : ℂ) : cexp (-w) =
    (Real.exp (-w.re) : ℂ) * cexp ((2 * (-w.im / 2) : ℝ) * I) := by
  conv_lhs => rw [← Complex.re_add_im w]
  rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

/-- `1/|1 − e^{−w}| ≤ 1/|w| + 10` for `Re w > 0`, `|Im w| ≤ π`. -/
lemma inv_norm_one_sub_exp_le {w : ℂ} (h0 : 0 < w.re) (hπ : |w.im| ≤ π) :
    1 / ‖1 - cexp (-w)‖ ≤ 1 / ‖w‖ + 10 := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h ↦ by simp [h] at h0
  by_cases hs : ‖w‖ ≤ 1 / 2
  · have h1 := Complex.norm_exp_sub_one_sub_id_le (x := -w) (by rw [norm_neg]; linarith)
    have h2 : ‖w‖ - ‖w‖ ^ 2 ≤ ‖1 - cexp (-w)‖ := by
      have he : 1 - cexp (-w) = w - (cexp (-w) - 1 - -w) := by ring
      rw [he]
      rw [norm_neg] at h1
      linarith [norm_sub_norm_le w (cexp (-w) - 1 - -w)]
    have hpos : 0 < ‖w‖ - ‖w‖ ^ 2 := by nlinarith
    refine (one_div_le_one_div_of_le hpos h2).trans ?_
    rw [div_le_iff₀ hpos]
    have : (1 / ‖w‖ + 10) * (‖w‖ - ‖w‖ ^ 2) = 1 + 9 * ‖w‖ - 10 * ‖w‖ ^ 2 := by
      field_simp; ring
    rw [this]; nlinarith
  · push Not at hs
    have key : 1 / 10 ≤ ‖1 - cexp (-w)‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [exp_neg_re_im, norm_one_sub_sq]
      set a := w.re
      set b := w.im
      have hr : 0 < Real.exp (-a) := Real.exp_pos _
      by_cases ha : 1 / 5 ≤ a
      · have h1 : Real.exp (-a) ≤ 5 / 6 := by
          have : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
          calc Real.exp (-a) ≤ Real.exp (-(1 / 5)) := Real.exp_le_exp.2 (by linarith)
            _ = 1 / Real.exp (1 / 5) := by rw [Real.exp_neg]; simp
            _ ≤ 5 / 6 := by rw [div_le_iff₀ (Real.exp_pos _)]; linarith
        nlinarith [sq_nonneg (Real.sin (-b / 2))]
      · push Not at ha
        have hr' : 4 / 5 ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
        have hn : ‖w‖ ^ 2 = a ^ 2 + b ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hb : 0.45 < |b| := by
          by_contra hc; push Not at hc
          have : b ^ 2 ≤ 0.2025 := by nlinarith [sq_abs b, abs_nonneg b]
          nlinarith
        have hsin : 0.14 ≤ |Real.sin (-b / 2)| := by
          have h1 := abs_sin_ge (y := -b / 2) (by
            rw [abs_div, abs_neg, abs_two]; linarith [Real.pi_pos])
          rw [abs_div, abs_neg, abs_two] at h1
          have h2 : 2 / π * (|b| / 2) = |b| / π := by field_simp
          rw [h2] at h1
          have h3 : 0.14 ≤ |b| / π := by
            rw [le_div_iff₀ Real.pi_pos]; nlinarith [Real.pi_lt_d4]
          linarith
        have : 0.0196 ≤ Real.sin (-b / 2) ^ 2 := by
          rw [← sq_abs]; nlinarith
        nlinarith [sq_nonneg (1 - Real.exp (-a))]
    calc 1 / ‖1 - cexp (-w)‖ ≤ 1 / (1 / 10) := one_div_le_one_div_of_le (by norm_num) key
      _ = 10 := by norm_num
      _ ≤ 1 / ‖w‖ + 10 := by linarith [one_div_pos.2 hw0]

/-- Case `k ≥ 2`, `k ∤ m`, `m ≤ N/2`: `T_m ≤ k/m`. -/
lemma Tm_le_a {t β : ℝ} (ht : 0 < t) {N : ℕ} (hN : 0 < N) {h k : ℤ} (hco : IsCoprime h k)
    (hk : 1 ≤ k) (hα : |β / (2 * π) - h / k| ≤ 1 / (k * N)) {m : ℕ} (hm : 1 ≤ m)
    (hmN : 2 * m ≤ N) (hmt : (m : ℝ) * t ≤ 1 / 4) (hdvd : ¬ k ∣ (m : ℤ)) :
    Tm t β m ≤ k / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set α := β / (2 * π)
  -- the distance of `mα` from the integers
  have hdist : ∀ j : ℤ, 1 / (2 * k) ≤ |m * α - j| := by
    intro j
    have hne : (m : ℤ) * h - j * k ≠ 0 := by
      intro he
      apply hdvd
      exact hco.symm.dvd_of_dvd_mul_right ⟨j, by linarith⟩
    have h1 : (1 : ℝ) ≤ |((m : ℤ) * h - j * k : ℤ)| := by
      exact_mod_cast Int.one_le_abs hne
    have h2 : |(m : ℝ) * h / k - j| = |((m : ℤ) * h - j * k : ℤ)| / k := by
      rw [eq_div_iff hk0.ne', ← abs_of_pos hk0, ← abs_mul, abs_of_pos hk0]
      push_cast; congr 1; field_simp
    have h3 : |(m : ℝ) * α - m * h / k| ≤ 1 / (2 * k) := by
      rw [show (m : ℝ) * α - m * h / k = m * (α - h / k) by ring, abs_mul, abs_of_pos hm0]
      have hmN' : (2 * m : ℝ) ≤ N := by exact_mod_cast hmN
      calc (m : ℝ) * |α - h / k| ≤ m * (1 / (k * N)) := mul_le_mul_of_nonneg_left hα hm0.le
        _ ≤ 1 / (2 * k) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h4 : 1 / k ≤ |(m : ℝ) * h / k - j| := by
      rw [h2]; exact div_le_div_of_nonneg_right h1 hk0.le
    have h5 := abs_sub_abs_le_abs_sub ((m : ℝ) * h / k - j) ((m : ℝ) * α - j)
    rw [show (m : ℝ) * h / k - j - (m * α - j) = -((m : ℝ) * α - m * h / k) by ring,
      abs_neg] at h5
    have : (1 : ℝ) / (2 * k) = 1 / k - 1 / (2 * k) := by field_simp; ring
    linarith
  -- the sine
  have hsin : 1 / k ≤ |Real.sin (m * β / 2)| := by
    set y := (m : ℝ) * α - round ((m : ℝ) * α)
    have hy1 : |y| ≤ 1 / 2 := abs_sub_round _
    have hy2 := hdist (round ((m : ℝ) * α))
    have he : (m : ℝ) * β / 2 = π * y + (round ((m : ℝ) * α) : ℤ) * π := by
      simp only [y, α]; field_simp; ring
    rw [he, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
    have h1 := abs_sin_ge (y := π * y) (by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
    rw [abs_mul, abs_of_pos Real.pi_pos] at h1
    have : 2 / π * (π * |y|) = 2 * |y| := by field_simp
    rw [this] at h1
    have : (1 : ℝ) / k = 2 * (1 / (2 * k)) := by field_simp
    linarith
  -- the factor
  have hD : 1 / k ≤ ‖1 - cexp ((m : ℂ) * (-2 * t + β * I))‖ := by
    rw [Qm_eq]
    refine le_trans ?_ (norm_one_sub_ge _ _ (Real.exp_pos _).le)
    have hsq : √(Real.exp (-2 * m * t)) = Real.exp (-(m * t)) := by
      rw [show Real.exp (-2 * m * t) = Real.exp (-(m * t)) * Real.exp (-(m * t)) by
        rw [← Real.exp_add]; ring_nf, Real.sqrt_mul_self (Real.exp_pos _).le]
    rw [hsq]
    have he : 3 / 4 ≤ Real.exp (-(m * t)) := by linarith [Real.add_one_le_exp (-(m * t))]
    have hs0 : 0 ≤ 1 / (k : ℝ) := by positivity
    nlinarith
  have hE1 : Real.exp (-((m : ℝ) * t / 2)) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith)
  calc Tm t β m = Real.exp (-((m : ℝ) * t / 2)) / (m * ‖1 - cexp ((m : ℂ) * (-2 * t + β * I))‖) :=
        rfl
    _ ≤ 1 / (m * (1 / k)) :=
      div_le_div₀ zero_le_one hE1 (by positivity) (mul_le_mul_of_nonneg_left hD hm0.le)
    _ = k / m := by field_simp

/-- Case `k = 1`, `m ≤ N/2`: `T_m ≤ 1/(m²|y|) + 10/m`, `y = 2t − iβ₀`, `β₀ = β − 2πh`. -/
lemma Tm_le_b {t β : ℝ} (ht : 0 < t) {N : ℕ} (hN : 0 < N) {h : ℤ}
    (hα : |β / (2 * π) - h| ≤ 1 / N) {m : ℕ} (hm : 1 ≤ m) (hmN : 2 * m ≤ N) :
    Tm t β m ≤ 1 / ((m : ℝ) ^ 2 * ‖(2 * t : ℂ) - ((β - 2 * π * h : ℝ) : ℂ) * I‖) + 10 / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set y : ℂ := (2 * t : ℂ) - ((β - 2 * π * h : ℝ) : ℂ) * I
  have hQ : cexp ((m : ℂ) * (-2 * t + β * I)) = cexp (-((m : ℂ) * y)) := by
    have : (m : ℂ) * (-2 * t + β * I) = -((m : ℂ) * y) + ((m * h : ℤ) : ℂ) * (2 * π * I) := by
      simp only [y]; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hre : ((m : ℂ) * y).re = 2 * m * t := by simp [y]; ring
  have him : ((m : ℂ) * y).im = -(m * (β - 2 * π * h)) := by simp [y]; ring
  have hb : |β - 2 * π * h| ≤ 2 * π / N := by
    have : β - 2 * π * h = 2 * π * (β / (2 * π) - h) := by field_simp
    rw [this, abs_mul, abs_of_pos (by positivity)]
    calc 2 * π * |β / (2 * π) - h| ≤ 2 * π * (1 / N) :=
          mul_le_mul_of_nonneg_left hα (by positivity)
      _ = 2 * π / N := by ring
  have hw := inv_norm_one_sub_exp_le (w := (m : ℂ) * y) (by rw [hre]; positivity) (by
    rw [him, abs_neg, abs_mul, abs_of_pos hm0]
    have hmN' : (2 * m : ℝ) ≤ N := by exact_mod_cast hmN
    calc (m : ℝ) * |β - 2 * π * h| ≤ m * (2 * π / N) := mul_le_mul_of_nonneg_left hb hm0.le
      _ ≤ π := by
        rw [mul_div_assoc', div_le_iff₀ hN0]; nlinarith [Real.pi_pos])
  rw [norm_mul, Complex.norm_natCast] at hw
  have hE1 : Real.exp (-((m : ℝ) * t / 2)) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith)
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 fun h0 ↦ by
    have := congrArg Complex.re h0; simp [y] at this; linarith
  calc Tm t β m = Real.exp (-((m : ℝ) * t / 2)) / (m * ‖1 - cexp ((m : ℂ) * (-2 * t + β * I))‖) :=
        rfl
    _ ≤ 1 / (m * ‖1 - cexp ((m : ℂ) * (-2 * t + β * I))‖) :=
      div_le_div_of_nonneg_right hE1 (by positivity)
    _ = 1 / m * (1 / ‖1 - cexp (-((m : ℂ) * y))‖) := by rw [hQ, one_div_mul_one_div]
    _ ≤ 1 / m * (1 / (m * ‖y‖) + 10) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by field_simp

/-! ### The sums -/

/-- `e^{−mt/2}/m`. -/
def expT (t : ℝ) (m : ℕ) : ℝ := Real.exp (-((m : ℝ) * t / 2)) / m

/-- `1/(2m²t)` for `m > M`. -/
def tailT (t : ℝ) (M m : ℕ) : ℝ := if M < m then 1 / (2 * (m : ℝ) ^ 2 * t) else 0

/-- `c/m` for `1 ≤ m ≤ M`. -/
def harmT (c : ℝ) (M m : ℕ) : ℝ := if m ∈ Finset.Icc 1 M then c / m else 0

lemma hasSum_expT {t : ℝ} (ht : 0 < t) :
    HasSum (expT t) (-Real.log (1 - Real.exp (-(t / 2)))) := by
  have hx : |Real.exp (-(t / 2))| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hx
  rw [← hasSum_nat_add_iff' (f := expT t) 1]
  simp only [Finset.range_one, Finset.sum_singleton, expT, Nat.cast_zero, div_zero, sub_zero]
  convert h using 2 with n
  rw [← Real.exp_nat_mul]; push_cast; ring_nf

lemma expT_sum_le {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) :
    -Real.log (1 - Real.exp (-(t / 2))) ≤ Real.log 4 + Real.log (1 / t) := by
  have h1 : t / 4 ≤ 1 - Real.exp (-(t / 2)) := by
    have h2 : Real.exp (-(t / 2)) ≤ 1 / (1 + t / 2) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (t / 2)])
    have h3 : t / 4 ≤ 1 - 1 / (1 + t / 2) := by
      rw [show 1 - 1 / (1 + t / 2) = (t / 2) / (1 + t / 2) by field_simp; ring,
        le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have h4 := Real.log_le_log (by positivity) h1
  have h5 : Real.log (t / 4) = -(Real.log 4 + Real.log (1 / t)) := by
    rw [Real.log_div ht.ne' (by norm_num), one_div, Real.log_inv]; ring
  linarith

lemma tailT_nonneg (t : ℝ) (ht : 0 < t) (M m : ℕ) : 0 ≤ tailT t M m := by
  unfold tailT; split_ifs <;> positivity

lemma tailT_sum {t : ℝ} (ht : 0 < t) (M : ℕ) :
    Summable (tailT t M) ∧ ∑' m, tailT t M m ≤ 1 / (t * (M + 1)) := by
  have hr : ∀ n, ∑ i ∈ Finset.range n, tailT t M i ≤ 1 / (t * (M + 1)) := by
    intro n
    have he : ∑ i ∈ Finset.range n, tailT t M i =
        1 / (2 * t) * ∑ i ∈ Finset.Ioo M n, ((i : ℝ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      simp only [tailT]
      rw [← Finset.sum_filter]
      have : (Finset.range n).filter (fun m ↦ M < m) = Finset.Ioo M n := by
        ext i; simp; omega
      rw [this]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp
    rw [he]
    calc 1 / (2 * t) * ∑ i ∈ Finset.Ioo M n, ((i : ℝ) ^ 2)⁻¹ ≤ 1 / (2 * t) * (2 / (M + 1)) :=
          mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le M n) (by positivity)
      _ = 1 / (t * (M + 1)) := by field_simp
  exact ⟨summable_of_sum_range_le (tailT_nonneg t ht M) hr,
    Real.tsum_le_of_sum_range_le (tailT_nonneg t ht M) hr⟩

lemma harmT_nonneg {c : ℝ} (hc : 0 ≤ c) (M m : ℕ) : 0 ≤ harmT c M m := by
  unfold harmT; split_ifs <;> positivity

lemma harmT_hasSum (c : ℝ) (M : ℕ) :
    HasSum (harmT c M) (c * ∑ i ∈ Finset.Icc 1 M, ((i : ℝ))⁻¹) := by
  have h : HasSum (harmT c M) (∑ b ∈ Finset.Icc 1 M, harmT c M b) :=
    hasSum_sum_of_ne_finset_zero (fun b hb ↦ by simp only [harmT]; simp [hb])
  convert h using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [harmT]; simp [hi, div_eq_mul_inv]

lemma harm_le (M : ℕ) : ∑ i ∈ Finset.Icc 1 M, ((i : ℝ))⁻¹ ≤ 1 + Real.log M := by
  have h := harmonic_le_one_add_log M
  rw [harmonic_eq_sum_Icc] at h
  have : ((∑ i ∈ Finset.Icc 1 M, ((i : ℚ))⁻¹ : ℚ) : ℝ) = ∑ i ∈ Finset.Icc 1 M, ((i : ℝ))⁻¹ := by
    push_cast; rfl
  rw [← this]; exact h

lemma Tm_zero (t β : ℝ) : Tm t β 0 = 0 := by simp [Tm]

lemma Smaj_eq (t β : ℝ) (hs : Summable (Tm t β)) : Smaj t β = ∑' m, Tm t β m := by
  rw [hs.tsum_eq_zero_add, Tm_zero, zero_add, Smaj]
  refine tsum_congr fun m ↦ ?_
  simp only [Tm]; push_cast; ring_nf

/-- From a bound for each term to a bound for `S(t, β)`. -/
lemma Smaj_le_of {t β : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) {A : ℕ → ℝ} {a c : ℝ} {M : ℕ}
    (hA : HasSum A a) (hA0 : ∀ m, 0 ≤ A m) (hc : 0 ≤ c)
    (hT : ∀ m, 1 ≤ m → Tm t β m ≤ A m + tailT t M m + harmT c M m + expT t m) :
    Smaj t β ≤ a + 1 / (t * (M + 1)) + c * (1 + Real.log M) +
      (Real.log 4 + Real.log (1 / t)) := by
  obtain ⟨hs2, ht2⟩ := tailT_sum ht M
  have h3 := harmT_hasSum c M
  have h4 := hasSum_expT ht
  set F := fun m ↦ A m + tailT t M m + harmT c M m + expT t m
  have hF : HasSum F (a + ∑' m, tailT t M m + c * ∑ i ∈ Finset.Icc 1 M, ((i : ℝ))⁻¹ +
      -Real.log (1 - Real.exp (-(t / 2)))) :=
    ((hA.add hs2.hasSum).add h3).add h4
  have hle : ∀ m, Tm t β m ≤ F m := by
    intro m
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      rw [Tm_zero]
      have : 0 ≤ expT t 0 := by simp [expT]
      exact add_nonneg (add_nonneg (add_nonneg (hA0 0) (tailT_nonneg t ht M 0))
        (harmT_nonneg hc M 0)) this
    · exact hT m h0
  have hs : Summable (Tm t β) :=
    Summable.of_nonneg_of_le (Tm_nonneg t β) hle hF.summable
  rw [Smaj_eq t β hs]
  refine (hs.tsum_le_tsum hle hF.summable).trans ?_
  rw [hF.tsum_eq]
  have := expT_sum_le ht ht4
  have := mul_le_mul_of_nonneg_left (harm_le M) hc
  linarith

/-! ### The constants -/

lemma two_le_s {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) : 2 ≤ (√t)⁻¹ := by
  have h1 : √t ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = √(1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt ht4
  have h0 : 0 < √t := Real.sqrt_pos.2 ht
  rw [le_inv_comm₀ (by norm_num) h0]; linarith

lemma t_mul_s {t : ℝ} (ht : 0 < t) : t * (√t)⁻¹ = √t := by
  have h0 : 0 < √t := Real.sqrt_pos.2 ht
  calc t * (√t)⁻¹ = (√t * √t) * (√t)⁻¹ := by rw [Real.mul_self_sqrt ht.le]
    _ = √t := by field_simp

lemma log_s {t : ℝ} (ht : 0 < t) : Real.log (√t)⁻¹ = Real.log (1 / t) / 2 := by
  rw [Real.log_inv, Real.log_sqrt ht.le, one_div, Real.log_inv]; ring

lemma log_inv_t_ge {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) : 1.38 ≤ Real.log (1 / t) := by
  have h4 : Real.log 4 ≤ Real.log (1 / t) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ ht]; linarith)
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_two_gt_d9]

lemma log_four_le : Real.log 4 ≤ 1.39 := by
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_two_lt_d9]

/-- The numbers `N = ⌊t^{−1/2}⌋` and `M = ⌊N/2⌋`. -/
lemma NM_facts {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) :
    2 ≤ ⌊(√t)⁻¹⌋₊ ∧ (⌊(√t)⁻¹⌋₊ : ℝ) ≤ (√t)⁻¹ ∧ 1 ≤ ⌊(√t)⁻¹⌋₊ / 2 ∧
      1 / (t * ((⌊(√t)⁻¹⌋₊ / 2 : ℕ) + 1)) ≤ 2 * (√t)⁻¹ ∧
      Real.log (⌊(√t)⁻¹⌋₊ / 2 : ℕ) ≤ Real.log (1 / t) / 2 := by
  have hs := two_le_s ht ht4
  set s := (√t)⁻¹
  set N := ⌊s⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hs)
  have hNs : (N : ℝ) ≤ s := Nat.floor_le (by linarith)
  have hNs' : s < N + 1 := Nat.lt_floor_add_one s
  have hM1 : 1 ≤ N / 2 := by omega
  have hMN : 2 * (N / 2) + 1 ≥ N := by omega
  have hMN' : (2 * ((N / 2 : ℕ) : ℝ) + 1) ≥ N := by exact_mod_cast hMN
  have hM0 : (1 : ℝ) ≤ (N / 2 : ℕ) := by exact_mod_cast hM1
  refine ⟨hN2, hNs, hM1, ?_, ?_⟩
  · have h1 : s / 2 < (N / 2 : ℕ) + 1 := by linarith
    have hts := t_mul_s ht
    have h0 : 0 < √t := Real.sqrt_pos.2 ht
    rw [div_le_iff₀ (by positivity)]
    have : t * s = √t := hts
    have hss : s * √t = 1 := by simp only [s]; field_simp
    nlinarith
  · rw [← log_s ht]
    exact Real.log_le_log (by linarith) (by
      have : ((N / 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N 2
      linarith)

/-! ### Parts (a) and (b) -/

/-- **Lemma P186 (a)** of v189.

[formalises: v189 Lemma P186 (a)]

Scope: `0 < t ≤ 1/4`, `N = ⌊t^{−1/2}⌋`, coprime integers `h`, `k` with `2 ≤ k ≤ N` and
`|β/(2π) − h/k| ≤ 1/(kN)`: `S(t, β) ≤ π²/(12k²t) + C·t^{−1/2}·log(1/t)` with `C = 20`
(`S = Smaj`, the majorant of Lemma P185 (a)). -/
theorem lemmaP186_a {t β : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) {h k : ℤ} (hco : IsCoprime h k)
    (hk : 2 ≤ k) (hkN : k ≤ ⌊(√t)⁻¹⌋₊) (hα : |β / (2 * π) - h / k| ≤ 1 / (k * ⌊(√t)⁻¹⌋₊)) :
    Smaj t β ≤ π ^ 2 / (12 * k ^ 2 * t) + 20 * (√t)⁻¹ * Real.log (1 / t) := by
  obtain ⟨kn, rfl⟩ : ∃ kn : ℕ, k = kn := ⟨k.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hkn : 2 ≤ kn := by exact_mod_cast hk
  have hs := two_le_s ht ht4
  obtain ⟨hN2, hNs, hM1, hM, hlogM⟩ := NM_facts ht ht4
  set s := (√t)⁻¹
  set N := ⌊s⌋₊
  set M := N / 2
  have hkN' : (kn : ℝ) ≤ N := by exact_mod_cast hkN
  have hkn0 : (0 : ℝ) < kn := by exact_mod_cast (by omega : 0 < kn)
  set A : ℕ → ℝ := fun m ↦ if kn ∣ m then 1 / (2 * (m : ℝ) ^ 2 * t) else 0
  have hA : HasSum A (π ^ 2 / (12 * (kn : ℝ) ^ 2 * t)) := by
    have hg : Function.Injective (fun j : ℕ ↦ kn * j) :=
      fun a b hab ↦ Nat.eq_of_mul_eq_mul_left (by omega) hab
    rw [← hg.hasSum_iff (fun x hx ↦ by
      simp only [A]
      split_ifs with hd
      · obtain ⟨j, rfl⟩ := hd; exact absurd ⟨j, rfl⟩ hx
      · rfl)]
    have h2 := hasSum_zeta_two.mul_left (1 / (2 * (kn : ℝ) ^ 2 * t))
    convert h2 using 1
    · funext j; simp only [A, Function.comp_apply, dvd_mul_right, ↓reduceIte]; push_cast; ring
    · field_simp; ring
  have hA0 : ∀ m, 0 ≤ A m := fun m ↦ by simp only [A]; split_ifs <;> positivity
  have hb := Smaj_le_of (β := β) ht ht4 (M := M) hA hA0 hkn0.le (fun m hm ↦ by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hgen := Tm_le_gen (β := β) ht hm
    have e1 := tailT_nonneg t ht M m
    have e2 := harmT_nonneg hkn0.le M m
    have e3 : 0 ≤ expT t m := by unfold expT; positivity
    by_cases hmM : M < m
    · have : tailT t M m = 1 / (2 * (m : ℝ) ^ 2 * t) := by simp [tailT, hmM]
      have := hA0 m
      simp only [expT] at e3 ⊢
      linarith
    · by_cases hd : kn ∣ m
      · have : A m = 1 / (2 * (m : ℝ) ^ 2 * t) := by simp [A, hd]
        simp only [expT] at e3 ⊢
        linarith
      · have hmN : 2 * m ≤ N := by omega
        have hmt : (m : ℝ) * t ≤ 1 / 4 := by
          have h1 : (2 * m : ℝ) ≤ N := by exact_mod_cast hmN
          have h2 := t_mul_s ht
          have h3 : √t ≤ 1 / 2 := by
            have := two_le_s ht ht4
            have h0 : 0 < √t := Real.sqrt_pos.2 ht
            rw [le_inv_comm₀ (by norm_num) h0] at this; linarith
          nlinarith
        have ha := Tm_le_a (β := β) ht (by omega : 0 < N) hco (by omega) hα hm hmN hmt
          (by exact_mod_cast hd)
        have : harmT kn M m = kn / m := by
          have hmem : m ∈ Finset.Icc 1 M := Finset.mem_Icc.2 ⟨hm, by omega⟩
          simp [harmT, hmem]
        push_cast at ha
        linarith [hA0 m])
  have hL := log_inv_t_ge ht ht4
  have h4 := log_four_le
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
  have hk1 : (kn : ℝ) * (1 + Real.log M) ≤ s * (1 + Real.log (1 / t) / 2) :=
    mul_le_mul (hkN'.trans hNs) (by linarith) (by positivity) (by linarith)
  push_cast
  have e1 : s ≤ s * Real.log (1 / t) := by nlinarith
  have e2 : Real.log (1 / t) ≤ s * Real.log (1 / t) / 2 := by nlinarith
  have e3 : 1.39 ≤ s * Real.log (1 / t) := by nlinarith
  nlinarith

/-- **Lemma P186 (b)** of v189.

[formalises: v189 Lemma P186 (b)]

Scope: `0 < t ≤ 1/4`, `N = ⌊t^{−1/2}⌋`, an integer `h` with `|β/(2π) − h| ≤ 1/N` (the case
`k = 1`), `β₀ = β − 2πh`: `S(t, β) ≤ π²/(6|2t − iβ₀|) + C·t^{−1/2}·log(1/t)` with `C = 20`. -/
theorem lemmaP186_b {t β : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) {h : ℤ}
    (hα : |β / (2 * π) - h| ≤ 1 / ⌊(√t)⁻¹⌋₊) :
    Smaj t β ≤ π ^ 2 / (6 * ‖(2 * t : ℂ) - ((β - 2 * π * h : ℝ) : ℂ) * I‖) +
      20 * (√t)⁻¹ * Real.log (1 / t) := by
  have hs := two_le_s ht ht4
  obtain ⟨hN2, hNs, hM1, hM, hlogM⟩ := NM_facts ht ht4
  set s := (√t)⁻¹
  set N := ⌊s⌋₊
  set M := N / 2
  set Y := ‖(2 * t : ℂ) - ((β - 2 * π * h : ℝ) : ℂ) * I‖
  have hY : 0 < Y := norm_pos_iff.2 fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  set A : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) ^ 2 * Y)
  have hA : HasSum A (π ^ 2 / (6 * Y)) := by
    have h2 := hasSum_zeta_two.mul_left (1 / Y)
    convert h2 using 1
    · funext j; simp only [A]; ring
    · field_simp
  have hA0 : ∀ m, 0 ≤ A m := fun m ↦ by simp only [A]; positivity
  have hb := Smaj_le_of (β := β) ht ht4 (M := M) (c := 10) hA hA0 (by norm_num) (fun m hm ↦ by
    have hgen := Tm_le_gen (β := β) ht hm
    have e1 := tailT_nonneg t ht M m
    have e2 := harmT_nonneg (c := 10) (by norm_num) M m
    have e3 : 0 ≤ expT t m := by unfold expT; positivity
    by_cases hmM : M < m
    · have : tailT t M m = 1 / (2 * (m : ℝ) ^ 2 * t) := by simp [tailT, hmM]
      have := hA0 m
      simp only [expT] at e3 ⊢
      linarith
    · have hmN : 2 * m ≤ N := by omega
      have hb := Tm_le_b (β := β) ht (by omega : 0 < N) hα hm hmN
      have : harmT 10 M m = 10 / m := by
        have hmem : m ∈ Finset.Icc 1 M := Finset.mem_Icc.2 ⟨hm, by omega⟩
        simp [harmT, hmem]
      have : A m = 1 / ((m : ℝ) ^ 2 * Y) := rfl
      linarith)
  have hL := log_inv_t_ge ht ht4
  have h4 := log_four_le
  have e1 : s ≤ s * Real.log (1 / t) := by nlinarith
  have e2 : Real.log (1 / t) ≤ s * Real.log (1 / t) / 2 := by nlinarith
  have e3 : 2.76 ≤ s * Real.log (1 / t) := by nlinarith
  nlinarith

/-! ### Part (c) -/

/-- `S(t, 2θ) ≤ π²/(48t) + 20t^{−1/2}log(1/t)` for `λt ≤ |θ| ≤ π − λt`, by Dirichlet's theorem. -/
lemma Smaj_arc {t θ : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (h1 : √15 * t ≤ |θ|)
    (h2 : |θ| ≤ π - √15 * t) :
    Smaj t (2 * θ) ≤ π ^ 2 / (48 * t) + 20 * (√t)⁻¹ * Real.log (1 / t) := by
  obtain ⟨hN2, -, -, -, -⟩ := NM_facts ht ht4
  set N := ⌊(√t)⁻¹⌋₊
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  obtain ⟨j, k, hk0, hkN, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (2 * θ / (2 * π)) hN0
  set g := GCDMonoid.gcd j k
  have hk0' : k ≠ 0 := by omega
  have hg0 : g ≠ 0 := gcd_ne_zero_of_right hk0'
  have hco : IsCoprime (j / g) (k / g) := isCoprime_div_gcd_div_gcd hk0'
  have hj : j / g * g = j := Int.ediv_mul_cancel (gcd_dvd_left j k)
  have hk : k / g * g = k := Int.ediv_mul_cancel (gcd_dvd_right j k)
  have hgpos : 0 < g := by
    have : 0 ≤ g := by simp only [g, ← Int.coe_gcd]; positivity
    omega
  have hk'pos : 0 < k / g := by
    by_contra hc; push Not at hc; nlinarith
  have hk'k : k / g ≤ k := by nlinarith
  set j' := j / g
  set k' := k / g
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hk'r : (0 : ℝ) < k' := by exact_mod_cast hk'pos
  have hk'kr : (k' : ℝ) ≤ k := by exact_mod_cast hk'k
  have hgr : (0 : ℝ) < g := by exact_mod_cast hgpos
  have hfrac : (j' : ℝ) / k' = j / k := by
    rw [← hj, ← hk]; push_cast; field_simp
  have hα : |2 * θ / (2 * π) - j' / k'| ≤ 1 / (k' * N) := by
    rw [hfrac]
    have : 2 * θ / (2 * π) - j / k = (k * (2 * θ / (2 * π)) - j) / k := by field_simp
    rw [this, abs_div, abs_of_pos hkr, div_le_iff₀ hkr]
    calc |(k : ℝ) * (2 * θ / (2 * π)) - j| ≤ 1 / (N + 1) := hjk
      _ ≤ 1 / (k' * N) * k := by
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  have hL := log_inv_t_ge ht ht4
  by_cases hk2 : 2 ≤ k'
  · have ha := lemmaP186_a ht ht4 hco hk2 (by
      have : (k : ℤ) ≤ N := hkN
      omega) hα
    have : π ^ 2 / (12 * (k' : ℝ) ^ 2 * t) ≤ π ^ 2 / (48 * t) := by
      have : (2 : ℝ) ≤ k' := by exact_mod_cast hk2
      have hk4 : (4 : ℝ) ≤ (k' : ℝ) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    linarith
  · have hk1 : k' = 1 := by omega
    rw [hk1] at hα
    push_cast at hα
    rw [div_one, one_mul] at hα
    have hb := lemmaP186_b ht ht4 hα
    set β₀ := 2 * θ - 2 * π * j'
    have hθj : √15 * t ≤ |θ - π * j'| := by
      rcases eq_or_ne j' 0 with h0 | h0
      · rw [h0]; simpa using h1
      · have hj1 : (1 : ℝ) ≤ |(j' : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        have := abs_sub_abs_le_abs_sub (π * j') θ
        rw [abs_sub_comm, abs_mul, abs_of_pos Real.pi_pos] at this
        nlinarith [Real.pi_pos]
    have hY : 8 * t ≤ ‖(2 * t : ℂ) - ((β₀ : ℝ) : ℂ) * I‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      have hb0 : 60 * t ^ 2 ≤ β₀ ^ 2 := by
        have : β₀ = 2 * (θ - π * j') := by simp only [β₀]; ring
        rw [this]
        have h15 : (√15) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
        have := mul_le_mul hθj hθj (by positivity) (abs_nonneg _)
        rw [← sq, ← sq, sq_abs, mul_pow, h15] at this
        nlinarith
      norm_num
      nlinarith
    have : π ^ 2 / (6 * ‖(2 * t : ℂ) - ((β₀ : ℝ) : ℂ) * I‖) ≤ π ^ 2 / (48 * t) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith

/-- **Lemma P186 (c)** of v189.

[formalises: v189 Lemma P186 (c)]

Scope: `q = e^{−t+iθ}`, that is `𝒪(q) = g₁(τ)` with `τ = t − iθ` (`gc 1`, Lemma P184), for
`0 < t ≤ 1/4` and `λt ≤ |θ| ≤ π − λt`, `λ = √15`:
`|𝒪(q)| ≤ 2t^{−1/2}·exp(π²/(48t) + C·t^{−1/2}·log(1/t))` with `C = 20`. -/
theorem lemmaP186_c {t θ : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (h1 : √15 * t ≤ |θ|)
    (h2 : |θ| ≤ π - √15 * t) :
    ‖gc 1 ((t : ℂ) - θ * I)‖ ≤
      2 * (√t)⁻¹ * Real.exp (π ^ 2 / (48 * t) + 20 * (√t)⁻¹ * Real.log (1 / t)) := by
  set τ : ℂ := (t : ℂ) - θ * I with hτdef
  have hre : τ.re = t := by simp [τ]
  have him : τ.im = -θ := by simp [τ]
  have hτ : 0 < τ.re := by rw [hre]; exact ht
  have hτ0 : τ ≠ 0 := fun h0 ↦ by rw [h0] at hτ; simp at hτ
  set S := Smaj t (2 * θ)
  set T := ‖τ‖
  have hT0 : 0 < T := norm_pos_iff.2 hτ0
  have hT2 : T ^ 2 = t ^ 2 + θ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  set b := t / (2 * T ^ 2)
  have hb : 0 < b := by positivity
  -- the integrand
  have hint : ∀ u : ℝ, ‖cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
      (∏' k : ℕ, (1 - 1 * cexp (-τ / 2 + I * u) * cexp (-2 * τ) ^ k))⁻¹‖ ≤
      Real.exp S * Real.exp (-b * u ^ 2) := by
    intro u
    set z := 1 * cexp (-τ / 2 + I * u)
    set Q := cexp (-2 * τ)
    have hzn : ‖z‖ = Real.exp (-(t / 2)) := by
      simp only [z, one_mul, Complex.norm_exp]; congr 1; simp [hre]; ring
    have hz : ‖z‖ < 1 := by
      rw [hzn, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    have hQe : Q = cexp (-2 * t + (2 * θ : ℝ) * I) := by
      simp only [Q, τ]; congr 1; push_cast; ring
    have hQ : ‖Q‖ < 1 := by
      rw [hQe, Complex.norm_exp, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by simp; linarith)
    obtain ⟨hP, hS⟩ := lemmaP185_a hz hQ
    have hS' := hS t (2 * θ) hzn hQe
    rw [norm_mul, hP.tprod_eq]
    have hpos : 0 < ‖(cexp (-∑' m, lqT z Q m))⁻¹‖ := by
      rw [norm_inv]; exact inv_pos.2 (norm_pos_iff.2 (Complex.exp_ne_zero _))
    have hE : ‖(cexp (-∑' m, lqT z Q m))⁻¹‖ ≤ Real.exp S := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.2 hS'
    have hG : ‖cexp (-(u : ℂ) ^ 2 / (2 * τ))‖ = Real.exp (-b * u ^ 2) := by
      rw [Complex.norm_exp]; congr 1
      have : -(u : ℂ) ^ 2 / (2 * τ) = ((-(u ^ 2) / 2 : ℝ) : ℂ) * τ⁻¹ := by
        push_cast; field_simp
      rw [this, Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_eq_norm_sq, hre]
      simp only [b, T]; field_simp
    rw [hG, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le
  have hI : ‖∫ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
      (∏' k : ℕ, (1 - 1 * cexp (-τ / 2 + I * u) * cexp (-2 * τ) ^ k))⁻¹‖ ≤
      Real.exp S * √(π / b) := by
    refine (norm_integral_le_of_norm_le ((integrable_exp_neg_mul_sq hb).const_mul _)
      (Eventually.of_forall hint)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_gaussian]
  -- the root
  have hroot : ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ * √(π / b) ≤ 2 * (√t)⁻¹ := by
    have h2πτ : (2 * π * τ : ℂ) ≠ 0 := by
      have : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
      exact mul_ne_zero this hτ0
    rw [Complex.norm_cpow_of_ne_zero h2πτ]
    simp only [neg_re, neg_im, div_re, div_im, one_re, one_im]
    have hn : ‖(2 * π * τ : ℂ)‖ = 2 * π * T := by
      rw [norm_mul, norm_mul]; simp [abs_of_pos Real.pi_pos]; rfl
    rw [hn]
    have hsq : (2 * π * T) ^ (-(1 / 2 : ℝ)) = (√(2 * π * T))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
    norm_num at hsq ⊢
    rw [hsq, ← div_eq_inv_mul, ← Real.sqrt_div' _ (by positivity)]
    have he : π / b / (2 * π * T) = T / t := by
      simp only [b]; field_simp
    rw [he, Real.sqrt_div' _ ht.le, div_eq_mul_inv]
    have hT4 : T ≤ 4 := by
      have hθ : |θ| ≤ π := by nlinarith [Real.sqrt_nonneg 15]
      have : θ ^ 2 ≤ π ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ]
      nlinarith [Real.pi_lt_d4, Real.pi_pos]
    have : √T ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hT4
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [(lemmaP184 (c := 1) (by simp) hτ).1, norm_mul]
  have hS := Smaj_arc ht ht4 h1 h2
  calc ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ * ‖∫ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - 1 * cexp (-τ / 2 + I * u) * cexp (-2 * τ) ^ k))⁻¹‖ ≤
        ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ * (Real.exp S * √(π / b)) :=
      mul_le_mul_of_nonneg_left hI (norm_nonneg _)
    _ = (‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ * √(π / b)) * Real.exp S := by ring
    _ ≤ 2 * (√t)⁻¹ * Real.exp S := mul_le_mul_of_nonneg_right hroot (Real.exp_pos _).le
    _ ≤ _ := by gcongr

/-- **Lemma P186** of v189, whole.

[formalises: v189 Lemma P186]

Scope: the conjunction of `lemmaP186_a`, `lemmaP186_b` and `lemmaP186_c`, for all `t`, `β`, `θ`
and Dirichlet data as there; see their scope lines. -/
theorem lemmaP186 :
    (∀ (t β : ℝ) (ht : 0 < t) (ht4 : t ≤ 1 / 4) (h k : ℤ) (hco : IsCoprime h k) (hk : 2 ≤ k)
      (hkN : k ≤ ⌊(√t)⁻¹⌋₊) (hα : |β / (2 * π) - h / k| ≤ 1 / (k * ⌊(√t)⁻¹⌋₊)),
      type_of% (lemmaP186_a ht ht4 hco hk hkN hα)) ∧
    (∀ (t β : ℝ) (ht : 0 < t) (ht4 : t ≤ 1 / 4) (h : ℤ)
      (hα : |β / (2 * π) - h| ≤ 1 / ⌊(√t)⁻¹⌋₊), type_of% (lemmaP186_b ht ht4 hα)) ∧
    (∀ (t θ : ℝ) (ht : 0 < t) (ht4 : t ≤ 1 / 4) (h1 : √15 * t ≤ |θ|)
      (h2 : |θ| ≤ π - √15 * t), type_of% (lemmaP186_c ht ht4 h1 h2)) :=
  ⟨fun _ _ ht ht4 _ _ hco hk hkN hα ↦ lemmaP186_a ht ht4 hco hk hkN hα,
    fun _ _ ht ht4 _ hα ↦ lemmaP186_b ht ht4 hα,
    fun _ _ ht ht4 h1 h2 ↦ lemmaP186_c ht ht4 h1 h2⟩

end MockTheta.V189
