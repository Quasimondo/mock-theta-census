module

public import QSeries.Indefinite.ShadowModes
import Mathlib.Tactic

/-!
# Modes of `Σ X(n)·H_{w₀}(τ/8)`-type series

* `H5Term_eighth_add`: the term `n` of `H_{w₀}(τ/8)` has period `40` in `τ`;
* **`H5_modes_eight`**: if `5 ∤ 2w₀`, `X : ℤ → ℂ` is bounded and
  `Σ_n X(n)·H_{w₀}^{(n)}(τ/8)` (the term `n` of `H_{w₀}(τ/8)` weighted by `X(n)`) is holomorphic
  on `ℍ`, then `X = 0`.

The term `n` of `H_{w₀}(τ/8)` is `(−1)^n s(v) e(−τt²/40)` with `s(v) = sgn t − E(t√(v/10))`,
`t = 5n + w₀`, `v = Im τ`. For `t₀ = 5n₀ + w₀`, `k(τ) = h(τ)·e(τt₀²/40)` is holomorphic with
period `40`, and its mean over a period is `40 X(n₀)(−1)^{n₀} s₀(v)` (the `t²` are distinct as
`t ≡ w₀ (mod 5)` and `5 ∤ 2w₀`). By `periodic_integral_eq` this does not depend on `v`, while
`s₀(1) ≠ s₀(2)` since `t₀ ≠ 0` and `E` is strictly increasing.
-/

@[expose] public section

noncomputable section

open Complex Real MeasureTheory

namespace QSeries.Indefinite

/-- The factor `s(v) = sgn t − E(t√(v/10))` of a term of `H_{w₀}(τ/8)`. -/
def sH8 (t : ℤ) (v : ℝ) : ℝ := Real.sign (t : ℝ) - erfE ((t : ℝ) * √(1 / 10 * v))

lemma H5Term_eighth (w0 : ℤ) (τ : ℂ) (n : ℤ) :
    H5Term w0 (τ / 8) n = (-1 : ℂ) ^ n * (sH8 (5 * n + w0) τ.im : ℂ) *
      cexp (-(2 * π * I * τ * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 40))) := by
  simp only [H5Term, sH8]
  have h1 : (4 : ℝ) / 5 * (τ / 8).im = 1 / 10 * τ.im := by simp; ring
  rw [h1]
  congr 2
  ring

/-- The term `n` of `H_{w₀}(τ/8)` has period `40`. -/
lemma H5Term_eighth_add (w0 : ℤ) (τ : ℂ) (n : ℤ) :
    H5Term w0 ((τ + 40) / 8) n = H5Term w0 (τ / 8) n := by
  rw [H5Term_eighth, H5Term_eighth]
  have him : (τ + 40).im = τ.im := by simp
  rw [him]
  have e : -(2 * π * I * (τ + 40) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 40)) =
      -(2 * π * I * τ * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 40)) +
        2 * π * I * ((-(5 * n + w0) ^ 2 : ℤ) : ℂ) := by
    push_cast; ring
  rw [e, cexp_add_int]

lemma abs_sH8_le (t : ℤ) {v : ℝ} (hv : 0 < v) :
    |sH8 t v| ≤ rexp (-π * ((t : ℝ) ^ 2 * (1 / 10 * v))) := by
  have h1 := abs_erfE_sub_sign_le ((t : ℝ) * √(1 / 10 * v))
  have hsg : Real.sign ((t : ℝ) * √(1 / 10 * v)) = Real.sign (t : ℝ) := by
    rw [mul_comm]; exact sign_pos_mul (Real.sqrt_pos.2 (by positivity)) _
  rw [hsg, abs_sub_comm, mul_pow, Real.sq_sqrt (by positivity)] at h1
  exact h1

/-- The norm of the `n`-th term of the mode series (independent of `u`). -/
lemma norm_mode_term8 (w0 t0 : ℤ) (n : ℤ) (u v : ℝ) (hv : 0 < v) (A : ℂ) :
    ‖A * ((-1 : ℂ) ^ n * (sH8 (5 * n + w0) v : ℂ) *
      cexp (-(2 * π * I * (u + v * I) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 40)))) *
        cexp (2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 40))‖ ≤
      ‖A‖ * rexp (-π * (1 / 20 * v) * ((5 * n + w0 : ℤ) : ℝ) ^ 2) *
        rexp (-(2 * π * v * (t0 : ℝ) ^ 2 / 40)) := by
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.norm_exp]
  set t : ℝ := ((5 * n + w0 : ℤ) : ℝ)
  have hre1 : (-(2 * π * I * (u + v * I) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 40))).re =
      2 * π * v * t ^ 2 / 40 := by
    simp only [t]; push_cast; simp [pow_two]; ring
  have hre2 : (2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 40)).re =
      -(2 * π * v * t0 ^ 2 / 40) := by
    simp [pow_two]; ring
  rw [hre1, hre2]
  have key : |sH8 (5 * n + w0) v| * rexp (2 * π * v * t ^ 2 / 40) ≤
      rexp (-π * (1 / 20 * v) * ((5 * n + w0 : ℤ) : ℝ) ^ 2) :=
    calc |sH8 (5 * n + w0) v| * rexp (2 * π * v * t ^ 2 / 40) ≤
        rexp (-π * (t ^ 2 * (1 / 10 * v))) * rexp (2 * π * v * t ^ 2 / 40) :=
          mul_le_mul_of_nonneg_right (abs_sH8_le _ hv) (exp_pos _).le
      _ = rexp (-π * (1 / 20 * v) * ((5 * n + w0 : ℤ) : ℝ) ^ 2) := by
          rw [← Real.exp_add]; congr 1; simp only [t]; ring
  calc _ = ‖A‖ * (|sH8 (5 * n + w0) v| * rexp (2 * π * v * t ^ 2 / 40)) *
        rexp (-(2 * π * v * (t0 : ℝ) ^ 2 / 40)) := by ring
    _ ≤ _ := by gcongr

/-- `∫₀^{40} e^{πiju/20} du = 0` for an integer `j ≠ 0`. -/
lemma integral_exp_pi_int40 {j : ℤ} (hj : j ≠ 0) :
    ∫ u in (0 : ℝ)..40, cexp (π * I * j / 20 * u) = 0 := by
  have hc : (π * I * j / 20 : ℂ) ≠ 0 := by
    have : (j : ℂ) ≠ 0 := by exact_mod_cast hj
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast pi_ne_zero) I_ne_zero) this)
      (by norm_num)
  rw [integral_exp_mul_complex hc]
  have : cexp (π * I * j / 20 * 40) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨j, by ring⟩
  simp [this]

/-- The mean of the mode `t₀ = 5m + w₀` of `Σ X(n)·H_{w₀}^{(n)}(τ/8)`. -/
lemma mode_integral8 {w0 m : ℤ} (hw : ¬ (5 : ℤ) ∣ 2 * w0) {X : ℤ → ℂ} {M : ℝ}
    (hX : ∀ n, ‖X n‖ ≤ M) {v : ℝ} (hv : 0 < v) :
    ∫ u in (0 : ℝ)..40, (∑' n : ℤ, X n * H5Term w0 ((u + v * I) / 8) n) *
        cexp (2 * π * I * (u + v * I) * (((5 * m + w0 : ℤ) : ℂ) ^ 2 / 40)) =
      40 * (-1 : ℂ) ^ m * X m * (sH8 (5 * m + w0) v : ℂ) := by
  set t0 : ℤ := 5 * m + w0
  set F : ℤ → ℝ → ℂ := fun n u ↦
    X n * ((-1 : ℂ) ^ n * (sH8 (5 * n + w0) v : ℂ) *
        cexp (-(2 * π * I * (u + v * I) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 40)))) *
      cexp (2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 40)) with hF
  have hsum : ∀ u : ℝ, (∑' n : ℤ, X n * H5Term w0 ((u + v * I) / 8) n) *
      cexp (2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 40)) = ∑' n, F n u := by
    intro u
    rw [← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    have hv' : ((u : ℂ) + v * I).im = v := by simp
    rw [H5Term_eighth, hv']
  have hc : ∀ n, Continuous (F n) := fun n ↦ by simp only [hF]; fun_prop
  set B : ℤ → ℝ := fun n ↦ M * rexp (-π * (1 / 20 * v) * ((5 * n + w0 : ℤ) : ℝ) ^ 2) *
    rexp (-(2 * π * v * (t0 : ℝ) ^ 2 / 40))
  have hb : ∀ n u, ‖F n u‖ ≤ B n := by
    intro n u
    refine (norm_mode_term8 w0 t0 n u v hv (X n)).trans ?_
    simp only [B]
    gcongr
    exact hX n
  have hB : Summable B := by
    refine (((summable_gauss1 (δ := 1 / 20 * v) (by positivity) (s := 5) (by norm_num)
      (w0 : ℝ)).mul_left M).mul_right
        (rexp (-(2 * π * v * (t0 : ℝ) ^ 2 / 40)))).congr fun n ↦ ?_
    simp only [B]; push_cast; ring_nf
  simp_rw [hsum]
  rw [integral_tsum_bound (by norm_num) hc hb hB]
  have hz : ∀ n, n ≠ m → ∫ u in (0 : ℝ)..40, F n u = 0 := by
    intro n hn
    set j : ℤ := (5 * n + w0) ^ 2 - t0 ^ 2
    have hj : j ≠ 0 := by
      intro h0
      have : (5 * n + w0 - t0) * (5 * n + w0 + t0) = 0 := by
        simp only [j] at h0; linear_combination h0
      rcases mul_eq_zero.1 this with h' | h'
      · exact hn (by simp only [t0] at h'; omega)
      · exact hw ⟨-(n + m), by simp only [t0] at h'; linarith⟩
    have hjd' : (((5 * n + w0 : ℤ) : ℂ)) ^ 2 = (t0 : ℂ) ^ 2 + j := by
      simp only [j]; push_cast; ring
    have e : ∀ u : ℝ, F n u = X n * ((-1 : ℂ) ^ n * (sH8 (5 * n + w0) v : ℂ)) *
        cexp (π * j * v / 20) * cexp (π * I * ((-j : ℤ) : ℂ) / 20 * u) := by
      intro u
      have hexp : cexp (-(2 * π * I * (u + v * I) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 40))) *
          cexp (2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 40)) =
          cexp (π * j * v / 20) * cexp (π * I * ((-j : ℤ) : ℂ) / 20 * u) := by
        rw [← Complex.exp_add, ← Complex.exp_add, hjd']
        congr 1
        push_cast
        ring_nf
        rw [I_sq]; ring
      calc F n u = X n * ((-1 : ℂ) ^ n * (sH8 (5 * n + w0) v : ℂ)) *
          (cexp (-(2 * π * I * (u + v * I) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 40))) *
            cexp (2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 40))) := by simp only [hF]; ring
        _ = _ := by rw [hexp]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, integral_exp_pi_int40 (by simpa using hj),
      mul_zero]
  rw [tsum_eq_single m hz]
  have em : ∀ u : ℝ, F m u = X m * ((-1 : ℂ) ^ m * (sH8 t0 v : ℂ)) := by
    intro u
    simp only [hF]
    rw [mul_assoc (X m), mul_assoc _ _ (cexp _), ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]
  simp_rw [em]
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, real_smul, ofReal_ofNat]
  ring

/-- `sgn t − E(t√(v/10))` takes different values at `v = 1` and `v = 2` for `t ≠ 0`. -/
lemma sH8_ne (t : ℤ) (ht : t ≠ 0) : sH8 t 1 ≠ sH8 t 2 := by
  intro h
  simp only [sH8] at h
  have h1 : erfE ((t : ℝ) * √(1 / 10 * 1)) = erfE ((t : ℝ) * √(1 / 10 * 2)) := by linarith
  have hs : √(1 / 10 * 1 : ℝ) < √(1 / 10 * 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rcases lt_or_gt_of_ne ht with ht | ht
  · have h2 : (t : ℝ) * √(1 / 10 * 2) < (t : ℝ) * √(1 / 10 * 1) :=
      mul_lt_mul_of_neg_left hs (by exact_mod_cast ht)
    exact absurd h1 (erfE_strictMono h2).ne'
  · have h2 : (t : ℝ) * √(1 / 10 * 1) < (t : ℝ) * √(1 / 10 * 2) :=
      mul_lt_mul_of_pos_left hs (by exact_mod_cast ht)
    exact absurd h1 (erfE_strictMono h2).ne

/-- **The modes of a holomorphic `Σ X(n)·H_{w₀}^{(n)}(τ/8)` vanish**: if `5 ∤ 2w₀`, `X` is
bounded and `τ ↦ Σ_n X(n)·H5Term w₀ (τ/8) n` is holomorphic on `ℍ`, then `X = 0`. -/
theorem H5_modes_eight {w0 : ℤ} (hw : ¬ (5 : ℤ) ∣ 2 * w0) {X : ℤ → ℂ} {M : ℝ}
    (hX : ∀ n, ‖X n‖ ≤ M)
    (h : DifferentiableOn ℂ (fun τ ↦ ∑' n : ℤ, X n * H5Term w0 (τ / 8) n) {τ : ℂ | 0 < τ.im}) :
    ∀ n, X n = 0 := by
  intro m
  set k : ℂ → ℂ := fun τ ↦ (∑' n : ℤ, X n * H5Term w0 (τ / 8) n) *
    cexp (2 * π * I * τ * (((5 * m + w0 : ℤ) : ℂ) ^ 2 / 40))
  have hk : DifferentiableOn ℂ k {τ : ℂ | 0 < τ.im} :=
    h.mul (fun τ _ ↦ by fun_prop)
  have hper : ∀ z : ℂ, 0 < z.im → k (z + (40 : ℝ)) = k z := by
    intro z _
    simp only [k]
    have e1 : (z + ((40 : ℝ) : ℂ)) = z + 40 := by push_cast; ring
    rw [e1]
    simp_rw [H5Term_eighth_add]
    have e3 : 2 * π * I * (z + 40) * (((5 * m + w0 : ℤ) : ℂ) ^ 2 / 40) =
        2 * π * I * z * (((5 * m + w0 : ℤ) : ℂ) ^ 2 / 40) +
          2 * π * I * (((5 * m + w0) ^ 2 : ℤ) : ℂ) := by
      push_cast; ring
    rw [e3, cexp_add_int]
  have hI := periodic_integral_eq hk hper (v₁ := 1) (v₂ := 2) one_pos two_pos
  simp only [k] at hI
  rw [mode_integral8 hw hX one_pos, mode_integral8 hw hX two_pos] at hI
  have ht : 5 * m + w0 ≠ 0 := fun h0 ↦ hw ⟨-2 * m, by linarith⟩
  have hs : (sH8 (5 * m + w0) 1 : ℂ) - sH8 (5 * m + w0) 2 ≠ 0 := by
    rw [← ofReal_sub, ofReal_ne_zero, sub_ne_zero]; exact sH8_ne _ ht
  have h2 : (40 * (-1 : ℂ) ^ m) ≠ 0 := mul_ne_zero (by norm_num) (zpow_ne_zero _ (by norm_num))
  have : 40 * (-1 : ℂ) ^ m * X m * ((sH8 (5 * m + w0) 1 : ℂ) - sH8 (5 * m + w0) 2) = 0 := by
    linear_combination hI
  rcases mul_eq_zero.1 this with h' | h'
  · exact (mul_eq_zero.1 h').resolve_left h2
  · exact absurd h' hs

end QSeries.Indefinite
