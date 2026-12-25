module

public import MockTheta.N74DG
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# v121 Theorem 124, Step 2: `|c_r| ≤ 2^{−r/2}` before the resonance

Notation of `MockTheta.N74DG`: `c_r = p^{r²+r}/(p³; p²)_r` (`n74_d_c`) at `p = −p₀`,
`p₀ = e^{πix}` (`n74_d_p x = −e^{πix}`), `|t| = 2π|x|`.

The bound of the note in v121 §1: `|1 + z|² = 1 + 2·Re z + |z|² ≥ 2|z|` when `Re z ≥ 0`; with
`z = p₀^{2j+3}`, whose argument `(2j + 3)·π·Re x` lies in `[0, π/2]` for `j < r ≤ 0.4/|t|`, this
gives `|(p³; p²)_r|² ≥ 2^r·|p₀|^{r²+2r}` and so `|c_r|² ≤ |p₀|^{r²}·2^{−r} ≤ 2^{−r}`
(`n74_m_c_le`).
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N74

/-- `|1 + z|² ≥ 2|z|` for `Re z ≥ 0`. -/
lemma n74_m_one_add_sq {z : ℂ} (hz : 0 ≤ z.re) : 2 * ‖z‖ ≤ ‖1 + z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h1 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [add_re, one_re, add_im, one_im, zero_add]
  nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]

/-- **Step 2 of Theorem 124**: for `Im x ≥ 0`, `Re x ≥ 0`, `|t| ≤ 1` and `r·|t| ≤ 0.4`,
`|c_r| ≤ 2^{−r/2}`. -/
theorem n74_m_c_le {x : ℂ} (him : 0 ≤ x.im) (hre : 0 ≤ x.re) (hT : 2 * π * ‖x‖ ≤ 1) {r : ℕ}
    (hr : (r : ℝ) * (2 * π * ‖x‖) ≤ 0.4) :
    ‖n74_d_c (n74_d_p x) r‖ ≤ (1 / √2) ^ r := by
  have hpi := Real.pi_pos
  set p₀ := cexp (π * I * x) with hp₀
  have hp : n74_d_p x = -p₀ := rfl
  have hp₀n : ‖p₀‖ ≤ 1 := by
    rw [hp₀, Complex.norm_exp]
    have : (π * I * x).re = -(π * x.im) := by simp
    rw [this, Real.exp_le_one_iff]
    nlinarith
  have hp₀0 : 0 < ‖p₀‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  -- the factors
  have hfac : ∀ j : ℕ, 1 - (-p₀) ^ 3 * ((-p₀) ^ 2) ^ j = 1 + p₀ ^ (2 * j + 3) := by
    intro j
    rw [← pow_mul, ← pow_add, show 3 + 2 * j = 2 * j + 3 by ring,
      Odd.neg_pow ⟨j + 1, by ring⟩]
    ring
  have hre_pos : ∀ j : ℕ, j < r → 0 ≤ (p₀ ^ (2 * j + 3)).re := by
    intro j hj
    rw [hp₀, ← Complex.exp_nat_mul, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · have : ((((2 * j + 3 : ℕ) : ℂ) * (π * I * x)).im) = (2 * j + 3) * π * x.re := by
        simp; ring
      rw [this]; have : (0 : ℝ) ≤ (2 * j + 3) * π * x.re := by positivity
      linarith
    · have : ((((2 * j + 3 : ℕ) : ℂ) * (π * I * x)).im) = (2 * j + 3) * π * x.re := by
        simp; ring
      rw [this]
      have hj' : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
      have hxr : x.re ≤ ‖x‖ := (le_abs_self _).trans (Complex.abs_re_le_norm x)
      have h1 : (2 * j + 3) * π * x.re ≤ (2 * r + 1) * π * ‖x‖ := by
        have : (2 * (j : ℝ) + 3) ≤ 2 * r + 1 := by linarith
        have h0 : 0 ≤ π * x.re := by positivity
        calc (2 * j + 3) * π * x.re = (2 * (j : ℝ) + 3) * (π * x.re) := by ring
          _ ≤ (2 * r + 1) * (π * x.re) := by gcongr
          _ ≤ (2 * r + 1) * (π * ‖x‖) := by gcongr
          _ = _ := by ring
      have h2 : (2 * r + 1) * π * ‖x‖ = (r : ℝ) * (2 * π * ‖x‖) + 2 * π * ‖x‖ / 2 := by ring
      have := Real.pi_gt_three
      linarith
  -- the product
  have hprod : ∀ k : ℕ, k ≤ r → 2 ^ k * ‖p₀‖ ^ (k ^ 2 + 2 * k) ≤
      ‖∏ j ∈ range k, (1 + p₀ ^ (2 * j + 3))‖ ^ 2 := by
    intro k
    induction k with
    | zero => intro; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := n74_m_one_add_sq (hre_pos k (by omega))
      rw [norm_pow] at h2
      rw [prod_range_succ, norm_mul, mul_pow]
      have e : 2 ^ (k + 1) * ‖p₀‖ ^ ((k + 1) ^ 2 + 2 * (k + 1)) =
          (2 ^ k * ‖p₀‖ ^ (k ^ 2 + 2 * k)) * (2 * ‖p₀‖ ^ (2 * k + 3)) := by
        rw [show (k + 1) ^ 2 + 2 * (k + 1) = (k ^ 2 + 2 * k) + (2 * k + 3) by ring, pow_add,
          pow_succ]; ring
      rw [e]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hP := hprod r le_rfl
  have hqp : qPochhammer ((-p₀) ^ 3) ((-p₀) ^ 2) r = ∏ j ∈ range r, (1 + p₀ ^ (2 * j + 3)) := by
    simp only [qPochhammer, hfac]
  have hPpos : 0 < ‖∏ j ∈ range r, (1 + p₀ ^ (2 * j + 3))‖ := by
    have : 0 < 2 ^ r * ‖p₀‖ ^ (r ^ 2 + 2 * r) := by positivity
    nlinarith [norm_nonneg (∏ j ∈ range r, (1 + p₀ ^ (2 * j + 3)))]
  have hc : ‖n74_d_c (n74_d_p x) r‖ = ‖p₀‖ ^ (r ^ 2 + r) /
      ‖∏ j ∈ range r, (1 + p₀ ^ (2 * j + 3))‖ := by
    rw [n74_d_c, hp, hqp, norm_div, norm_pow, norm_neg]
  -- `|c_r|² ≤ 2^{−r}`
  have hsq : ‖n74_d_c (n74_d_p x) r‖ ^ 2 ≤ ((1 / √2) ^ r) ^ 2 := by
    rw [hc, div_pow, ← pow_mul, div_le_iff₀ (by positivity)]
    have e1 : ((1 / √2) ^ r) ^ 2 = 1 / 2 ^ r := by
      have h2 : (1 / √2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      calc ((1 / √2) ^ r) ^ 2 = ((1 / √2) ^ 2) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = 1 / 2 ^ r := by rw [h2, one_div_pow]
    rw [e1]
    have e2 : ‖p₀‖ ^ ((r ^ 2 + r) * 2) = ‖p₀‖ ^ (r ^ 2) * ‖p₀‖ ^ (r ^ 2 + 2 * r) := by
      rw [← pow_add]; congr 1; ring
    rw [e2]
    have h3 : ‖p₀‖ ^ (r ^ 2) ≤ 1 := pow_le_one₀ hp₀0.le hp₀n
    have h4 : 0 < (2 : ℝ) ^ r := by positivity
    calc ‖p₀‖ ^ (r ^ 2) * ‖p₀‖ ^ (r ^ 2 + 2 * r) ≤ 1 * ‖p₀‖ ^ (r ^ 2 + 2 * r) := by gcongr
      _ = 1 / 2 ^ r * (2 ^ r * ‖p₀‖ ^ (r ^ 2 + 2 * r)) := by field_simp
      _ ≤ _ := by gcongr
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end MockTheta.N74
