module

public import MockTheta.N71FDefs
public import MockTheta.Theorem221
import Mathlib.Tactic

/-!
# The cut sum `Σ_{j<J} β_jτ^j` when `J|τ| ≤ eR` (v218, proof of Theorem 231)

From `|β_j| ≤ K·j!·R^{−j}` (Lemma P271 (a), `R = 0.385`) and Stirling's bound
`j! ≤ e√j(j/e)^j` (`V210.fact_stirling`): if `J|z| ≤ eR` then every term with `j < J` is at most
`K·e·√j ≤ K·e·J`, so `|Σ_{j<J} β_jz^j| ≤ K(J + eJ²)` (`n71_f_sum_le`). In Theorem 231
`J ≤ κ_J/t`, `κ_J = √V/8`, and `|τ| ≤ √65·t` on the segment `0 ≤ σ ≤ 8`:
`κ_J√65 = 1.0153 < eR = 1.0465` (`n71_f_kappa_r`).
-/

@[expose] public section

open Complex Real Set

noncomputable section

namespace MockTheta.N71

open MockTheta.V210

/-- `j!·y^j ≤ e√j` for `1 ≤ j`, `0 ≤ j·y ≤ e`. -/
lemma n71_f_fact_pow_le {j : ℕ} (hj : 1 ≤ j) {y : ℝ} (hy : 0 ≤ y) (hjy : j * y ≤ Real.exp 1) :
    (j.factorial : ℝ) * y ^ j ≤ Real.exp 1 * √j := by
  have hS := fact_stirling hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have he : Real.exp ((j : ℝ) * Real.log j - j) = ((j : ℝ) / Real.exp 1) ^ j := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hj0]
  rw [he] at hS
  have hq : ((j : ℝ) / Real.exp 1) ^ j * y ^ j ≤ 1 := by
    rw [← mul_pow]
    refine pow_le_one₀ (by positivity) ?_
    rw [div_mul_eq_mul_div, div_le_one (Real.exp_pos 1)]
    exact hjy
  calc (j.factorial : ℝ) * y ^ j ≤ Real.exp 1 * √j * ((j : ℝ) / Real.exp 1) ^ j * y ^ j := by
        gcongr
    _ = Real.exp 1 * √j * (((j : ℝ) / Real.exp 1) ^ j * y ^ j) := by ring
    _ ≤ Real.exp 1 * √j * 1 := by gcongr
    _ = Real.exp 1 * √j := mul_one _

/-- `|Σ_{j<J} β_jz^j| ≤ K(J + eJ²)` if `|β_j| ≤ K·j!·R^{−j}` and `J|z| ≤ eR`, `R = 0.385`. -/
lemma n71_f_sum_le {K : ℝ} (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * (1 / 0.385) ^ j)
    {J : ℕ} {z : ℂ} (hz : J * ‖z‖ ≤ Real.exp 1 * 0.385) :
    ‖∑ j ∈ Finset.range J, V190.bP j * z ^ j‖ ≤ K * (J + Real.exp 1 * J ^ 2) := by
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  have hterm : ∀ j ∈ Finset.range J, ‖V190.bP j * z ^ j‖ ≤
      if j = 0 then K else K * (Real.exp 1 * J) := by
    intro j hj
    have hjJ : (j : ℝ) + 1 ≤ J := by exact_mod_cast Finset.mem_range.1 hj
    rw [norm_mul, norm_pow]
    have h1 : ‖V190.bP j‖ * ‖z‖ ^ j ≤ K * ((j.factorial : ℝ) * (‖z‖ / 0.385) ^ j) := by
      calc ‖V190.bP j‖ * ‖z‖ ^ j ≤ K * j.factorial * (1 / 0.385) ^ j * ‖z‖ ^ j := by
            gcongr; exact hK j
        _ = K * ((j.factorial : ℝ) * (‖z‖ / 0.385) ^ j) := by rw [div_pow, div_pow, one_pow]; ring
    split_ifs with h0
    · subst h0; simpa using h1
    · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 h0
      have hjy : (j : ℝ) * (‖z‖ / 0.385) ≤ Real.exp 1 := by
        rw [← mul_div_assoc, div_le_iff₀ (by norm_num)]
        nlinarith [norm_nonneg z]
      have h2 := n71_f_fact_pow_le hj1 (by positivity) hjy
      have h3 : √(j : ℝ) ≤ J := by
        have : (j : ℝ) ≤ J := by linarith
        refine (Real.sqrt_le_sqrt this).trans ?_
        have hJ1 : (1 : ℝ) ≤ J := by
          have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
          linarith
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      calc ‖V190.bP j‖ * ‖z‖ ^ j ≤ K * ((j.factorial : ℝ) * (‖z‖ / 0.385) ^ j) := h1
        _ ≤ K * (Real.exp 1 * √j) := by gcongr
        _ ≤ K * (Real.exp 1 * J) := by gcongr
  have hterm2 : ∀ j ∈ Finset.range J, ‖V190.bP j * z ^ j‖ ≤ K * (1 + Real.exp 1 * J) := by
    intro j hj
    refine (hterm j hj).trans ?_
    have : 0 ≤ K * (Real.exp 1 * J) := by positivity
    split_ifs <;> nlinarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm2).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- `κ_J·√65 ≤ e·R`: `(√V/8)·√65 ≤ e·0.385`. -/
lemma n71_f_kappa_r : √Vcl / 8 * √65 ≤ Real.exp 1 * 0.385 := by
  have h1 := sqrtV_le'
  have h65 : √(65 : ℝ) ≤ 8.0623 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have he := Real.exp_one_gt_d9
  have h0 : 0 ≤ √Vcl := Real.sqrt_nonneg _
  have h0' : 0 ≤ √(65 : ℝ) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul h1 h65 h0' (by norm_num)]

/-- On `|z| ≤ √65·t`: `|Σ_{j<J(n)} β_jz^j| ≤ K(1 + e)t^{−2}` (`t = t_n ≤ 1`). -/
lemma n71_f_sum_le_t {K : ℝ} (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * (1 / 0.385) ^ j)
    {n : ℕ} (hn : 1 ≤ n) (ht1 : n71_f_t n ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ √65 * n71_f_t n) :
    ‖∑ j ∈ Finset.range (n71_f_J n), V190.bP j * z ^ j‖ ≤
      K * (1 + Real.exp 1) * (1 / n71_f_t n) ^ 2 := by
  have ht := n71_f_t_pos hn
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  have hJ := n71_f_J_le hn
  have hJz : (n71_f_J n : ℝ) * ‖z‖ ≤ Real.exp 1 * 0.385 := by
    calc (n71_f_J n : ℝ) * ‖z‖ ≤ √Vcl / 8 / n71_f_t n * (√65 * n71_f_t n) := by gcongr
      _ = √Vcl / 8 * √65 := by field_simp
      _ ≤ _ := n71_f_kappa_r
  refine (n71_f_sum_le hK hJz).trans ?_
  have hJt : (n71_f_J n : ℝ) ≤ 1 / n71_f_t n := by
    refine hJ.trans ?_
    gcongr
    linarith [sqrtV_le']
  have h1t : 1 ≤ 1 / n71_f_t n := by rw [le_div_iff₀ ht]; linarith
  have hJ2 : (n71_f_J n : ℝ) ^ 2 ≤ (1 / n71_f_t n) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hJt 2
  have h12 : 1 ≤ (1 / n71_f_t n) ^ 2 := one_le_pow₀ h1t
  have hJ1 : (n71_f_J n : ℝ) ≤ (1 / n71_f_t n) ^ 2 :=
    hJt.trans (by nlinarith)
  calc K * ((n71_f_J n : ℝ) + Real.exp 1 * (n71_f_J n : ℝ) ^ 2)
      ≤ K * ((1 / n71_f_t n) ^ 2 + Real.exp 1 * (1 / n71_f_t n) ^ 2) := by gcongr
    _ = K * (1 + Real.exp 1) * (1 / n71_f_t n) ^ 2 := by ring

end MockTheta.N71
