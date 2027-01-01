module

public import QSeries.Indefinite.ShadowCancel
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
# The non-holomorphic parts are not holomorphic

* `periodic_integral_eq`: for a holomorphic function `k` on `ℍ` with period `P`,
  `∫₀^P k(u + iv) du` does not depend on `v > 0` (Cauchy's theorem on the rectangle
  `[0, P] × [v₁, v₂]`; the vertical sides cancel by periodicity);
* `integral_tsum_bound`: termwise integration over `[0, P]` of a series of continuous functions
  with summable sup norms;
* **`H5_modes_holo`**: for `w₀ ∈ {1, 3}` and `X, Y ∈ ℂ`, if
  `X·H_{w₀}(τ/2) + Y·H_{w₀}((τ + 1)/2)` is holomorphic on `ℍ`, then `X = Y = 0`.

For the last point: the term `n` of `H_{w₀}(τ/2)` is `(−1)^n (sgn t − E(t√(2v/5))) e(−τt²/10)`,
`t = 5n + w₀`, and at `(τ + 1)/2` it acquires the factor `e(−t²/10)`. The `t²` are distinct, and
`t² ≡ w₀² (mod 5)`, so `k(τ) = h(τ) e(τt₀²/10)` has period `2`, and its mean over a period is
`2(−1)^m (X + Y e(−t₀²/10))(1 − E(t₀√(2v/5)))` for `t₀ = 5m + w₀`. By `periodic_integral_eq` this
does not depend on `v`, while `E` is strictly increasing; hence `X + Y e(−t₀²/10) = 0` for
`m = 0, 1`, and `e(−(w₀ + 5)²/10) = −e(−w₀²/10)`.

This is used to show that the completed sides of v247 Theorem 269 have the same multiplier on
`Γ(80)`: otherwise a nonzero combination of `H_{w₀}(τ/2)` and `H_{w₀}((τ + 1)/2)` would be
holomorphic.
-/

@[expose] public section

noncomputable section

open Complex Real MeasureTheory

namespace QSeries.Indefinite

/-! ### Means over a period of holomorphic periodic functions -/

/-- **The mean over a period of a holomorphic periodic function does not depend on the
height.** -/
theorem periodic_integral_eq {k : ℂ → ℂ} {P : ℝ}
    (hk : DifferentiableOn ℂ k {z : ℂ | 0 < z.im}) (hper : ∀ z : ℂ, 0 < z.im → k (z + P) = k z)
    {v₁ v₂ : ℝ} (h₁ : 0 < v₁) (h₂ : 0 < v₂) :
    ∫ u in (0 : ℝ)..P, k (u + v₁ * I) = ∫ u in (0 : ℝ)..P, k (u + v₂ * I) := by
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn k (v₁ * I) (P + v₂ * I)
    (hk.mono fun z hz ↦ by
      obtain ⟨-, hz2⟩ := hz
      simp only [Set.mem_preimage, mul_im, I_im, mul_one, I_re, mul_zero, ofReal_re, ofReal_im,
        add_zero, add_im, zero_add] at hz2
      simp only [Set.mem_ofPred_eq]
      rcases Set.mem_uIcc.1 hz2 with h | h <;> linarith [h.1])
  simp only [mul_re, I_re, mul_zero, ofReal_re, I_im, mul_one, ofReal_im, sub_zero,
    add_re, add_zero, mul_im, zero_add, add_im] at H
  have hv : ∫ y : ℝ in v₁..v₂, k (P + y * I) = ∫ y : ℝ in v₁..v₂, k (0 + y * I) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hy0 : 0 < y := by rcases Set.mem_uIcc.1 hy with h | h <;> linarith [h.1]
    have := hper (y * I) (by simpa using hy0)
    rw [zero_add, ← this, add_comm]
  rw [hv] at H
  simp only [ofReal_zero] at H
  linear_combination H

/-- Termwise integration over `[0, P]` of a series of continuous functions bounded by a
summable sequence. -/
theorem integral_tsum_bound {F : ℤ → ℝ → ℂ} {M : ℤ → ℝ} {P : ℝ} (hP : 0 ≤ P)
    (hc : ∀ n, Continuous (F n)) (hb : ∀ n u, ‖F n u‖ ≤ M n) (hM : Summable M) :
    ∫ u in (0 : ℝ)..P, ∑' n, F n u = ∑' n, ∫ u in (0 : ℝ)..P, F n u := by
  simp only [intervalIntegral.integral_of_le hP]
  have hint : ∀ n, Integrable (F n) (volume.restrict (Set.Ioc 0 P)) := fun n ↦
    (hc n).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine (integral_tsum_of_summable_integral_norm hint ?_).symm
  refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) (hM.mul_left P)
  calc ∫ a in Set.Ioc 0 P, ‖F n a‖ ≤ ∫ _a in Set.Ioc 0 P, M n :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun u ↦ hb n u)
    _ = P * M n := by simp [hP]

/-- `∫₀² e^{πiju} du = 0` for an integer `j ≠ 0`. -/
lemma integral_exp_pi_int {j : ℤ} (hj : j ≠ 0) :
    ∫ u in (0 : ℝ)..2, cexp (π * I * j * u) = 0 := by
  have hc : (π * I * j : ℂ) ≠ 0 := by
    have : (j : ℂ) ≠ 0 := by exact_mod_cast hj
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast pi_ne_zero) I_ne_zero) this
  rw [integral_exp_mul_complex hc]
  have : cexp (π * I * j * 2) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨j, by ring⟩
  simp [this]

/-! ### The modes of `H_{w₀}` -/

lemma cexp_add_int (x : ℂ) (k : ℤ) : cexp (x + 2 * π * I * k) = cexp x := by
  rw [Complex.exp_add, show 2 * π * I * (k : ℂ) = k * (2 * π * I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma H5Term_add_one (w0 : ℤ) (z : ℂ) (n : ℤ) :
    H5Term w0 (z + 1) n = cexp (-(2 * π * I * ((w0 : ℂ) ^ 2 / 5))) * H5Term w0 z n := by
  have him : (z + 1).im = z.im := by simp
  simp only [H5Term, him]
  have e : cexp (-(2 * π * I * (z + 1) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 5))) =
      cexp (-(2 * π * I * ((w0 : ℂ) ^ 2 / 5))) *
        cexp (-(2 * π * I * z * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 5))) := by
    rw [← Complex.exp_add, ← cexp_add_int _ (5 * n ^ 2 + 2 * n * w0)]
    congr 1; push_cast; ring
  rw [e]; ring

lemma H5_add_one (w0 : ℤ) (z : ℂ) :
    H5 w0 (z + 1) = cexp (-(2 * π * I * ((w0 : ℂ) ^ 2 / 5))) * H5 w0 z := by
  rw [H5, H5, ← tsum_mul_left]
  exact tsum_congr fun n ↦ H5Term_add_one w0 z n

/-- The factor `s(v) = sgn t − E(t√(2v/5))` of a term of `H_{w₀}(τ/2)`. -/
def sH (t : ℤ) (v : ℝ) : ℝ := Real.sign (t : ℝ) - erfE ((t : ℝ) * √(2 / 5 * v))

lemma H5Term_half (w0 : ℤ) (τ : ℂ) (n : ℤ) :
    H5Term w0 (τ / 2) n = (-1 : ℂ) ^ n * (sH (5 * n + w0) τ.im : ℂ) *
      cexp (-(2 * π * I * τ * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 10))) := by
  simp only [H5Term, sH]
  have h1 : (4 : ℝ) / 5 * (τ / 2).im = 2 / 5 * τ.im := by simp; ring
  rw [h1]
  congr 2
  ring

lemma H5Term_half1 (w0 : ℤ) (τ : ℂ) (n : ℤ) :
    H5Term w0 ((τ + 1) / 2) n = (-1 : ℂ) ^ n * (sH (5 * n + w0) τ.im : ℂ) *
      cexp (-(2 * π * I * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 10))) *
      cexp (-(2 * π * I * τ * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 10))) := by
  simp only [H5Term, sH]
  have h1 : (4 : ℝ) / 5 * ((τ + 1) / 2).im = 2 / 5 * τ.im := by simp; ring
  rw [h1, mul_assoc _ (cexp _) (cexp _), ← Complex.exp_add]
  congr 2
  ring

lemma abs_sH_le (t : ℤ) {v : ℝ} (hv : 0 < v) :
    |sH t v| ≤ rexp (-π * ((t : ℝ) ^ 2 * (2 / 5 * v))) := by
  have h1 := abs_erfE_sub_sign_le ((t : ℝ) * √(2 / 5 * v))
  have hsg : Real.sign ((t : ℝ) * √(2 / 5 * v)) = Real.sign (t : ℝ) := by
    rw [mul_comm]; exact sign_pos_mul (Real.sqrt_pos.2 (by positivity)) _
  rw [hsg, abs_sub_comm, mul_pow, Real.sq_sqrt (by positivity)] at h1
  exact h1

/-- The norm of the `n`-th term of the mode series (independent of `u`). -/
lemma norm_mode_term (w0 t0 : ℤ) (n : ℤ) (u v : ℝ) (hv : 0 < v) (A : ℂ) :
    ‖A * ((-1 : ℂ) ^ n * (sH (5 * n + w0) v : ℂ) *
      cexp (-(2 * π * I * (u + v * I) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 10)))) *
        cexp (2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 10))‖ ≤
      ‖A‖ * rexp (-π * (1 / 5 * v) * ((5 * n + w0 : ℤ) : ℝ) ^ 2) *
        rexp (-(2 * π * v * (t0 : ℝ) ^ 2 / 10)) := by
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.norm_exp]
  set t : ℝ := ((5 * n + w0 : ℤ) : ℝ)
  have hre1 : (-(2 * π * I * (u + v * I) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 10))).re =
      2 * π * v * t ^ 2 / 10 := by
    simp only [t]; push_cast; simp [pow_two]; ring
  have hre2 : (2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 10)).re =
      -(2 * π * v * t0 ^ 2 / 10) := by
    simp [pow_two]; ring
  rw [hre1, hre2]
  have key : |sH (5 * n + w0) v| * rexp (2 * π * v * t ^ 2 / 10) ≤
      rexp (-π * (1 / 5 * v) * ((5 * n + w0 : ℤ) : ℝ) ^ 2) :=
    calc |sH (5 * n + w0) v| * rexp (2 * π * v * t ^ 2 / 10) ≤
        rexp (-π * (t ^ 2 * (2 / 5 * v))) * rexp (2 * π * v * t ^ 2 / 10) :=
          mul_le_mul_of_nonneg_right (abs_sH_le _ hv) (exp_pos _).le
      _ = rexp (-π * (1 / 5 * v) * ((5 * n + w0 : ℤ) : ℝ) ^ 2) := by
          rw [← Real.exp_add]; congr 1; simp only [t]; ring
  calc _ = ‖A‖ * (|sH (5 * n + w0) v| * rexp (2 * π * v * t ^ 2 / 10)) *
        rexp (-(2 * π * v * (t0 : ℝ) ^ 2 / 10)) := by ring
    _ ≤ _ := by gcongr

/-- The mean of the mode `t₀ = 5m + w₀` of `X·H(τ/2) + Y·H((τ+1)/2)`. -/
lemma mode_integral {w0 m : ℤ} (hw : ¬ (5 : ℤ) ∣ 2 * w0) (X Y : ℂ) {v : ℝ} (hv : 0 < v) :
    ∫ u in (0 : ℝ)..2, (X * H5 w0 ((u + v * I) / 2) + Y * H5 w0 ((u + v * I + 1) / 2)) *
        cexp (2 * π * I * (u + v * I) * (((5 * m + w0 : ℤ) : ℂ) ^ 2 / 10)) =
      2 * (-1 : ℂ) ^ m * (X + Y * cexp (-(2 * π * I * (((5 * m + w0 : ℤ) : ℂ) ^ 2 / 10)))) *
        (sH (5 * m + w0) v : ℂ) := by
  set t0 : ℤ := 5 * m + w0
  -- the series of terms
  set F : ℤ → ℝ → ℂ := fun n u ↦
    (X * ((-1 : ℂ) ^ n * (sH (5 * n + w0) v : ℂ) *
        cexp (-(2 * π * I * (u + v * I) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 10)))) +
      Y * ((-1 : ℂ) ^ n * (sH (5 * n + w0) v : ℂ) *
        cexp (-(2 * π * I * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 10))) *
        cexp (-(2 * π * I * (u + v * I) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 10))))) *
      cexp (2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 10)) with hF
  have hτ : ∀ u : ℝ, 0 < ((u : ℂ) + v * I).im := fun u ↦ by simpa using hv
  have hsum : ∀ u : ℝ, (X * H5 w0 ((u + v * I) / 2) + Y * H5 w0 ((u + v * I + 1) / 2)) *
      cexp (2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 10)) = ∑' n, F n u := by
    intro u
    have h1 : 0 < (((u : ℂ) + v * I) / 2).im := by simp; linarith
    have h2 : 0 < (((u : ℂ) + v * I + 1) / 2).im := by simp; linarith
    have s1 := (summable_H5Term w0 _ h1).mul_left X
    have s2 := (summable_H5Term w0 _ h2).mul_left Y
    rw [H5, H5, ← tsum_mul_left, ← tsum_mul_left, ← s1.tsum_add s2, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    have hv' : ((u : ℂ) + v * I).im = v := by simp
    rw [H5Term_half, H5Term_half1, hv']
  have hc : ∀ n, Continuous (F n) := fun n ↦ by simp only [hF]; fun_prop
  set M : ℤ → ℝ := fun n ↦ (‖X‖ + ‖Y‖) * rexp (-π * (1 / 5 * v) * ((5 * n + w0 : ℤ) : ℝ) ^ 2) *
    rexp (-(2 * π * v * (t0 : ℝ) ^ 2 / 10))
  have hb : ∀ n u, ‖F n u‖ ≤ M n := by
    intro n u
    simp only [hF, M, add_mul]
    refine (norm_add_le _ _).trans ?_
    have e1 := norm_mode_term w0 t0 n u v hv X
    have e2 := norm_mode_term w0 t0 n u v hv Y
    have e3 : Y * ((-1 : ℂ) ^ n * (sH (5 * n + w0) v : ℂ) *
        cexp (-(2 * π * I * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 10))) *
        cexp (-(2 * π * I * (u + v * I) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 10)))) *
          cexp (2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 10)) =
        cexp (-(2 * π * I * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 10))) *
          (Y * ((-1 : ℂ) ^ n * (sH (5 * n + w0) v : ℂ) *
          cexp (-(2 * π * I * (u + v * I) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 10)))) *
            cexp (2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 10))) := by ring
    have e4 : ‖cexp (-(2 * π * I * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 10)))‖ = 1 := by
      rw [Complex.norm_exp]; simp [pow_two]
    rw [e3, norm_mul (cexp _) _, e4, one_mul]
    nlinarith [add_le_add e1 e2]
  have hM : Summable M := by
    refine (((summable_gauss1 (δ := 1 / 5 * v) (by positivity) (s := 5) (by norm_num)
      (w0 : ℝ)).mul_left ((‖X‖ + ‖Y‖))).mul_right
        (rexp (-(2 * π * v * (t0 : ℝ) ^ 2 / 10)))).congr fun n ↦ ?_
    simp only [M]; push_cast; ring_nf
  simp_rw [hsum]
  rw [integral_tsum_bound (by norm_num) hc hb hM]
  -- only `n = m` survives
  have hz : ∀ n, n ≠ m → ∫ u in (0 : ℝ)..2, F n u = 0 := by
    intro n hn
    have hj : ((5 * n + w0) ^ 2 - t0 ^ 2) / 5 ≠ 0 := by
      intro h
      have h5 : (5 : ℤ) ∣ (5 * n + w0) ^ 2 - t0 ^ 2 := ⟨(5 * n ^ 2 + 2 * n * w0) -
        (5 * m ^ 2 + 2 * m * w0), by simp only [t0]; ring⟩
      have h0 : (5 * n + w0) ^ 2 - t0 ^ 2 = 0 := by omega
      have : (5 * n + w0 - t0) * (5 * n + w0 + t0) = 0 := by linear_combination h0
      rcases mul_eq_zero.1 this with h' | h'
      · exact hn (by simp only [t0] at h'; omega)
      · exact hw ⟨-(n + m), by simp only [t0] at h'; linarith⟩
    set j : ℤ := ((5 * n + w0) ^ 2 - t0 ^ 2) / 5
    have hjd : (5 * n + w0) ^ 2 - t0 ^ 2 = 5 * j := by
      have h5 : (5 : ℤ) ∣ (5 * n + w0) ^ 2 - t0 ^ 2 := ⟨(5 * n ^ 2 + 2 * n * w0) -
        (5 * m ^ 2 + 2 * m * w0), by simp only [t0]; ring⟩
      exact (Int.mul_ediv_cancel' h5).symm
    have hjd' : (((5 * n + w0 : ℤ) : ℂ)) ^ 2 = (t0 : ℂ) ^ 2 + 5 * j := by
      have := congrArg (fun z : ℤ ↦ (z : ℂ)) hjd; push_cast at this ⊢; linear_combination this
    have e : ∀ u : ℝ, F n u = (X * ((-1 : ℂ) ^ n * (sH (5 * n + w0) v : ℂ)) +
        Y * ((-1 : ℂ) ^ n * (sH (5 * n + w0) v : ℂ) *
          cexp (-(2 * π * I * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 10))))) *
        cexp (π * j * v) * cexp (π * I * ((-j : ℤ) : ℂ) * u) := by
      intro u
      have hexp : cexp (-(2 * π * I * (u + v * I) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 10))) *
          cexp (2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 10)) =
          cexp (π * j * v) * cexp (π * I * ((-j : ℤ) : ℂ) * u) := by
        rw [← Complex.exp_add, ← Complex.exp_add, hjd']
        congr 1
        push_cast
        ring_nf
        rw [I_sq]; ring
      calc F n u = (X * ((-1 : ℂ) ^ n * (sH (5 * n + w0) v : ℂ)) +
          Y * ((-1 : ℂ) ^ n * (sH (5 * n + w0) v : ℂ) *
            cexp (-(2 * π * I * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 10))))) *
          (cexp (-(2 * π * I * (u + v * I) * (((5 * n + w0 : ℤ) : ℂ) ^ 2 / 10))) *
            cexp (2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 10))) := by simp only [hF]; ring
        _ = _ := by rw [hexp]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, integral_exp_pi_int (by simpa using hj), mul_zero]
  rw [tsum_eq_single m hz]
  have em : ∀ u : ℝ, F m u = (X * ((-1 : ℂ) ^ m * (sH t0 v : ℂ)) +
      Y * ((-1 : ℂ) ^ m * (sH t0 v : ℂ) * cexp (-(2 * π * I * ((t0 : ℂ) ^ 2 / 10))))) := by
    intro u
    simp only [hF]
    have : ∀ A B : ℂ, (X * (A * cexp (-(2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 10)))) +
        Y * (A * B * cexp (-(2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 10))))) *
        cexp (2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 10)) =
        (X * A + Y * (A * B)) * (cexp (-(2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 10))) *
          cexp (2 * π * I * (u + v * I) * ((t0 : ℂ) ^ 2 / 10))) := fun A B ↦ by ring
    rw [this, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  simp_rw [em]
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, real_smul, ofReal_ofNat]
  ring

/-- `1 − E(t√(2v/5))` takes different values at `v = 1` and `v = 2` for `t > 0`. -/
lemma sH_ne (t : ℤ) (ht : 0 < t) : sH t 1 ≠ sH t 2 := by
  intro h
  simp only [sH] at h
  have h1 : erfE ((t : ℝ) * √(2 / 5 * 1)) = erfE ((t : ℝ) * √(2 / 5 * 2)) := by linarith
  have h2 : (t : ℝ) * √(2 / 5 * 1) < (t : ℝ) * √(2 / 5 * 2) :=
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      (by exact_mod_cast ht)
  exact absurd h1 (erfE_strictMono h2).ne

/-- One mode: `X + Y e(−t₀²/10) = 0` for `t₀ = 5m + w₀ > 0`. -/
lemma mode_vanish {w0 m : ℤ} (hw : ¬ (5 : ℤ) ∣ 2 * w0) (ht : 0 < 5 * m + w0) {X Y : ℂ}
    (h : DifferentiableOn ℂ (fun τ ↦ X * H5 w0 (τ / 2) + Y * H5 w0 ((τ + 1) / 2))
      {τ : ℂ | 0 < τ.im}) :
    X + Y * cexp (-(2 * π * I * (((5 * m + w0 : ℤ) : ℂ) ^ 2 / 10))) = 0 := by
  set k : ℂ → ℂ := fun τ ↦ (X * H5 w0 (τ / 2) + Y * H5 w0 ((τ + 1) / 2)) *
    cexp (2 * π * I * τ * (((5 * m + w0 : ℤ) : ℂ) ^ 2 / 10))
  have hk : DifferentiableOn ℂ k {τ : ℂ | 0 < τ.im} :=
    h.mul (fun τ _ ↦ by fun_prop)
  have hper : ∀ z : ℂ, 0 < z.im → k (z + (2 : ℝ)) = k z := by
    intro z _
    simp only [k]
    have e1 : (z + ((2 : ℝ) : ℂ)) / 2 = z / 2 + 1 := by push_cast; ring
    have e2 : (z + ((2 : ℝ) : ℂ) + 1) / 2 = (z + 1) / 2 + 1 := by push_cast; ring
    rw [e1, e2, H5_add_one, H5_add_one]
    have e3 : cexp (2 * π * I * (z + ((2 : ℝ) : ℂ)) * (((5 * m + w0 : ℤ) : ℂ) ^ 2 / 10)) =
        cexp (2 * π * I * ((w0 : ℂ) ^ 2 / 5)) *
          cexp (2 * π * I * z * (((5 * m + w0 : ℤ) : ℂ) ^ 2 / 10)) := by
      rw [← Complex.exp_add]
      conv_lhs => rw [← cexp_add_int _ (-(5 * m ^ 2 + 2 * m * w0))]
      congr 1; push_cast; ring
    rw [e3]
    have e4 : cexp (-(2 * π * I * ((w0 : ℂ) ^ 2 / 5))) * cexp (2 * π * I * ((w0 : ℂ) ^ 2 / 5)) =
        1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    linear_combination (X * H5 w0 (z / 2) + Y * H5 w0 ((z + 1) / 2)) *
      cexp (2 * π * I * z * (((5 * m + w0 : ℤ) : ℂ) ^ 2 / 10)) * e4
  have hI := periodic_integral_eq hk hper (v₁ := 1) (v₂ := 2) one_pos two_pos
  simp only [k] at hI
  rw [mode_integral hw X Y one_pos, mode_integral hw X Y two_pos] at hI
  have hs : (sH (5 * m + w0) 1 : ℂ) - sH (5 * m + w0) 2 ≠ 0 := by
    rw [← ofReal_sub, ofReal_ne_zero, sub_ne_zero]; exact sH_ne _ ht
  have h2 : (2 * (-1 : ℂ) ^ m) ≠ 0 := mul_ne_zero two_ne_zero (zpow_ne_zero _ (by norm_num))
  have : 2 * (-1 : ℂ) ^ m * (X + Y * cexp (-(2 * π * I * (((5 * m + w0 : ℤ) : ℂ) ^ 2 / 10)))) *
      ((sH (5 * m + w0) 1 : ℂ) - sH (5 * m + w0) 2) = 0 := by linear_combination hI
  rcases mul_eq_zero.1 this with h' | h'
  · exact (mul_eq_zero.1 h').resolve_left h2
  · exact absurd h' hs

/-- **No combination of `H_{w₀}(τ/2)` and `H_{w₀}((τ + 1)/2)` is holomorphic** (`w₀ ∈ {1, 3}`):
if `X·H_{w₀}(τ/2) + Y·H_{w₀}((τ + 1)/2)` is holomorphic on `ℍ`, then `X = Y = 0`. -/
theorem H5_modes_holo {w0 : ℤ} (hw0 : w0 = 1 ∨ w0 = 3) {X Y : ℂ}
    (h : DifferentiableOn ℂ (fun τ ↦ X * H5 w0 (τ / 2) + Y * H5 w0 ((τ + 1) / 2))
      {τ : ℂ | 0 < τ.im}) : X = 0 ∧ Y = 0 := by
  have hw : ¬ (5 : ℤ) ∣ 2 * w0 := by rcases hw0 with rfl | rfl <;> decide
  have hpos : 0 < w0 := by rcases hw0 with rfl | rfl <;> norm_num
  have h0 := mode_vanish (m := 0) hw (by omega) h
  have h1 := mode_vanish (m := 1) hw (by omega) h
  set z : ℂ := cexp (-(2 * π * I * (((5 * 0 + w0 : ℤ) : ℂ) ^ 2 / 10)))
  have hz : cexp (-(2 * π * I * (((5 * 1 + w0 : ℤ) : ℂ) ^ 2 / 10))) = -z := by
    simp only [z]
    have e : -(2 * π * I * (((5 * 1 + w0 : ℤ) : ℂ) ^ 2 / 10)) =
        -(2 * π * I * (((5 * 0 + w0 : ℤ) : ℂ) ^ 2 / 10)) +
          ((-(2 * (2 + w0) + 1) : ℤ) : ℂ) * (π * I) := by
      push_cast; ring
    have ho : Odd (-(2 * (2 + w0) + 1)) := ⟨-(2 + w0) - 1, by ring⟩
    rw [e, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, ho.neg_one_zpow]
    ring
  rw [hz] at h1
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hY : Y = 0 := by
    have : 2 * (Y * z) = 0 := by linear_combination h0 - h1
    simpa [hz0] using this
  refine ⟨?_, hY⟩
  rw [hY, zero_mul, add_zero] at h0
  exact h0

end QSeries.Indefinite
