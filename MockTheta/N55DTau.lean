module

public import MockTheta.N55DP160
public import MockTheta.N55DP195
public import MockTheta.R166
import Mathlib.Tactic

/-!
# The remainder `τ^{(J)} = G − P^{(J)}`: v166 Lemma P160 (b) and v168 Lemma P162 (a, c)

`P^{(J)}(z) = −2Σ_{j=1}^{J} (−q)_{j−1} q^j z^{−j}` (`MockTheta.RK.rk_PJ`). By Lemma P159 (i)
(`rk_P159_i_P`, and `n55d_G_feq` for `G`), `τ(z) + (1 − z)τ(zq) = s(z) = 2(−q)_J z^{−J}`, so
`τ(z) = Σ_{l<K} (−1)^l (z; q)_l s(zq^l) + (−1)^K (z; q)_K τ(zq^K)`. Iterating `P` times with
`|(z_p; q)_K| ≤ θ < 1` gives `|τ(z)| ≤ C₁|(−q)_J| + θ^P·|τ(z_P)|`, and `θ^P ≤ θ^{-1}e^{−c/t}`.

* v166 Lemma P160 (b): `q = −e^{−t}`, real `z`, `K = 2`.
* v168 Lemma P162 (c): `q = ζe^{−t}`, `ζ` of even order `N`, `z ∈ 𝓡`, `K = N`; also the second
  claim of (a), `|G(z)| ≤ (1 + 2C₀)/t`.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N55

open MockTheta.RK

/-- `τ^{(J)}(z) = G(z) − P^{(J)}(z)`. -/
def n55d_tau (q : ℂ) (J : ℕ) (z : ℂ) : ℂ := n55d_G q z - rk_PJ q J z

/-- The right side `s(z) = 2(−q)_J z^{−J}` of the equation for `τ`. -/
def n55d_src (q : ℂ) (J : ℕ) (z : ℂ) : ℂ := 2 * qPochhammer (-q) q J * z⁻¹ ^ J

variable {q : ℂ}

lemma n55d_tau_feq (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (J : ℕ) {z : ℂ} (hz : z ≠ 0) :
    n55d_tau q J z = n55d_src q J z - (1 - z) * n55d_tau q J (z * q) := by
  have h1 := n55d_G_feq hq z
  have h2 := rk_P159_i_P hq0 J hz
  simp only [n55d_tau, n55d_src]
  linear_combination h1 - h2

/-- `τ(z) = Σ_{l<K} (−1)^l (z; q)_l s(zq^l) + (−1)^K (z; q)_K τ(zq^K)`. -/
lemma n55d_tau_unroll (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (J : ℕ) {z : ℂ} (hz : z ≠ 0) (K : ℕ) :
    n55d_tau q J z = ∑ l ∈ range K, (-1) ^ l * qPochhammer z q l * n55d_src q J (z * q ^ l) +
      (-1) ^ K * qPochhammer z q K * n55d_tau q J (z * q ^ K) := by
  induction K with
  | zero => simp [qPochhammer_zero]
  | succ K ih =>
    have hzK : z * q ^ K ≠ 0 := mul_ne_zero hz (pow_ne_zero _ hq0)
    rw [ih, n55d_tau_feq hq hq0 J hzK, sum_range_succ, qPochhammer_succ', pow_succ q K,
      ← mul_assoc z]
    ring

/-- The abstract iteration: `T_p = a_p + m_p T_{p+1}` with `|a_p| ≤ S`, `|m_p| ≤ θ`. -/
lemma n55d_iter_bound (T a m : ℕ → ℂ) {S θ : ℝ} (hθ0 : 0 ≤ θ)
    (hT : ∀ p, T p = a p + m p * T (p + 1)) (P : ℕ) (ha : ∀ p < P, ‖a p‖ ≤ S)
    (hm : ∀ p < P, ‖m p‖ ≤ θ) :
    ‖T 0‖ ≤ S * ∑ k ∈ range P, θ ^ k + θ ^ P * ‖T P‖ := by
  induction P with
  | zero => simp
  | succ P ih =>
    have ih := ih (fun p hp ↦ ha p (by omega)) (fun p hp ↦ hm p (by omega))
    have hstep : ‖T P‖ ≤ S + θ * ‖T (P + 1)‖ := by
      rw [hT P]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      exact add_le_add (ha P (by omega)) (mul_le_mul_of_nonneg_right (hm P (by omega))
        (norm_nonneg _))
    rw [sum_range_succ, pow_succ]
    have hθP : 0 ≤ θ ^ P := pow_nonneg hθ0 P
    nlinarith [mul_le_mul_of_nonneg_left hstep hθP]

lemma n55d_geom_sum_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (P : ℕ) :
    ∑ k ∈ range P, θ ^ k ≤ 1 / (1 - θ) := by
  rw [le_div_iff₀ (by linarith), mul_comm, mul_neg_geom_sum]
  linarith [pow_nonneg hθ0 P]

/-- `θ^P ≤ θ⁻¹ e^{−c/t}` when `θ ≤ e^{−a}` and `P + 1 ≥ b/t`, with `c = ab`. -/
lemma n55d_theta_pow_le {θ a b t : ℝ} (hθ0 : 0 < θ) (hθa : θ ≤ Real.exp (-a)) (ha : 0 ≤ a)
    {P : ℕ} (hP : b / t ≤ P + 1) :
    θ ^ P ≤ θ⁻¹ * Real.exp (-(a * b) / t) := by
  have h1 : θ ^ (P + 1) ≤ Real.exp (-(a * b) / t) := by
    calc θ ^ (P + 1) ≤ Real.exp (-a) ^ (P + 1) := pow_le_pow_left₀ hθ0.le hθa _
      _ = Real.exp (-(a * (P + 1 : ℕ))) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(a * b) / t) := by
          apply Real.exp_le_exp.2
          have : a * (b / t) ≤ a * (P + 1 : ℕ) := by
            push_cast; exact mul_le_mul_of_nonneg_left hP ha
          rw [neg_div, neg_le_neg_iff, mul_div_assoc]; exact this
  rw [pow_succ] at h1
  rw [le_inv_mul_iff₀ hθ0, mul_comm]; exact h1

/-- `|(−q; q)_j| ≤ 2^j` for `|q| ≤ 1`. -/
lemma n55d_negPoch_le_two_pow (hq : ‖q‖ ≤ 1) (j : ℕ) : ‖qPochhammer (-q) q j‖ ≤ 2 ^ j := by
  rw [n55d_negPoch_eq, norm_prod]
  calc ∏ i ∈ range j, ‖1 + q ^ (i + 1)‖ ≤ ∏ _i ∈ range j, (2 : ℝ) := by
        refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_pow]
        linarith [pow_le_one₀ (norm_nonneg q) hq (n := i + 1)]
    _ = 2 ^ j := by rw [prod_const, card_range]

/-- `|P^{(J)}(w)| ≤ 2J·2^J·δ^{−J}` for `|q| ≤ 1`, `δ ≤ |w|`, `0 < δ ≤ 1`. -/
lemma n55d_norm_PJ_le (hq : ‖q‖ ≤ 1) (J : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {w : ℂ}
    (hw : δ ≤ ‖w‖) : ‖rk_PJ q J w‖ ≤ 2 * J * 2 ^ J * (δ⁻¹) ^ J := by
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le hδ0 hw
  have hwi : ‖w⁻¹‖ ≤ δ⁻¹ := by rw [norm_inv]; exact inv_anti₀ hδ0 hw
  have hδi : 1 ≤ δ⁻¹ := one_le_inv_iff₀.2 ⟨hδ0, hδ1⟩
  rw [rk_PJ, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
  suffices h : ‖∑ j ∈ range J, qPochhammer (-q) q j * q ^ (j + 1) * w⁻¹ ^ (j + 1)‖ ≤
      J * 2 ^ J * (δ⁻¹) ^ J by linarith
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ range J, ‖qPochhammer (-q) q j * q ^ (j + 1) * w⁻¹ ^ (j + 1)‖
      ≤ ∑ _j ∈ range J, 2 ^ J * (δ⁻¹) ^ J := by
        refine sum_le_sum fun j hj ↦ ?_
        have hjJ := mem_range.1 hj
        rw [norm_mul, norm_mul, norm_pow, norm_pow]
        have h1 := n55d_negPoch_le_two_pow hq j
        have h2 : ‖q‖ ^ (j + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
        have h3 : ‖w⁻¹‖ ^ (j + 1) ≤ (δ⁻¹) ^ J :=
          (pow_le_pow_left₀ (norm_nonneg _) hwi _).trans (pow_le_pow_right₀ hδi (by omega))
        have h4 : (2 : ℝ) ^ j ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hjJ.le
        calc ‖qPochhammer (-q) q j‖ * ‖q‖ ^ (j + 1) * ‖w⁻¹‖ ^ (j + 1)
            ≤ 2 ^ J * 1 * (δ⁻¹) ^ J := by gcongr; exact h1.trans h4
          _ = _ := by ring
    _ = 2 * J * 2 ^ J * (δ⁻¹) ^ J / 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ J * 2 ^ J * (δ⁻¹) ^ J := by
        have : 0 ≤ (J : ℝ) * 2 ^ J * (δ⁻¹) ^ J := by positivity
        linarith

/-- `|(−q; q)_g| ≤ 2^g g! (1 − ρ)^{ν(g)}` at `q = ρζ`, `ζ` primitive of order `2M`. -/
lemma n55d_negPoch_le_fact {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (g : ℕ) :
    ‖qPochhammer (-((ρ : ℂ) * ζ)) ((ρ : ℂ) * ζ) g‖ ≤
      2 ^ g * g.factorial * (1 - ρ) ^ ((g + M) / (2 * M)) := by
  have hN0 : 0 < 2 * M := by omega
  have hζM := n55d_zeta_M hζ hM
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  rw [n55d_negPoch_eq]
  induction g with
  | zero => rw [Nat.div_eq_of_lt (by omega)]; simp
  | succ g ih =>
    rw [prod_range_succ, norm_mul, Nat.factorial_succ]
    push_cast
    by_cases hd : 2 * M ∣ g + 1 + M
    · have hν : (g + 1 + M) / (2 * M) = (g + M) / (2 * M) + 1 := by
        rw [show g + 1 + M = (g + M) + 1 by ring, Nat.succ_div_of_dvd (by
          rw [show g + M + 1 = g + 1 + M by ring]; exact hd)]
      rw [hν]
      have hz : ζ ^ (g + 1) = -1 := by
        have h2 : ζ ^ (g + 1 + M) = 1 := (hζ.pow_eq_one_iff_dvd _).2 hd
        rw [pow_add, hζM] at h2
        linear_combination -h2
      have hfac : ‖1 + ((ρ : ℂ) * ζ) ^ (g + 1)‖ ≤ ((g : ℝ) + 1) * (1 - ρ) := by
        rw [mul_pow, hz, show (1 : ℂ) + (ρ : ℂ) ^ (g + 1) * -1 = ((1 - ρ ^ (g + 1) : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by
            linarith [pow_le_one₀ h0 h1 (n := g + 1)])]
        have := one_sub_pow_le_mul h0 (g + 1); push_cast at this; exact this
      calc ‖∏ i ∈ range g, (1 + ((ρ : ℂ) * ζ) ^ (i + 1))‖ * ‖1 + ((ρ : ℂ) * ζ) ^ (g + 1)‖
          ≤ (2 ^ g * g.factorial * (1 - ρ) ^ ((g + M) / (2 * M))) * (((g : ℝ) + 1) * (1 - ρ)) :=
            mul_le_mul ih hfac (norm_nonneg _) (by positivity)
        _ ≤ _ := by
            rw [pow_succ 2 g, pow_succ (1 - ρ) ((g + M) / (2 * M))]
            have : 0 ≤ 2 ^ g * ((g : ℝ) + 1) * g.factorial * (1 - ρ) ^ ((g + M) / (2 * M)) *
              (1 - ρ) := by positivity
            nlinarith
    · have hν : (g + 1 + M) / (2 * M) = (g + M) / (2 * M) := by
        rw [show g + 1 + M = (g + M) + 1 by ring, Nat.succ_div_of_not_dvd (by
          rw [show g + M + 1 = g + 1 + M by ring]; exact hd)]
      rw [hν]
      have hfac : ‖1 + ((ρ : ℂ) * ζ) ^ (g + 1)‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, n55d_norm_rho_zeta_pow hζ hN0 h0]
        linarith [pow_le_one₀ h0 h1 (n := g + 1)]
      calc ‖∏ i ∈ range g, (1 + ((ρ : ℂ) * ζ) ^ (i + 1))‖ * ‖1 + ((ρ : ℂ) * ζ) ^ (g + 1)‖
          ≤ (2 ^ g * g.factorial * (1 - ρ) ^ ((g + M) / (2 * M))) * 2 :=
            mul_le_mul ih hfac (norm_nonneg _) (by positivity)
        _ ≤ _ := by
            rw [pow_succ 2 g]
            have : 0 ≤ 2 ^ g * (g.factorial : ℝ) * (1 - ρ) ^ ((g + M) / (2 * M)) := by positivity
            have hg : (0 : ℝ) ≤ g := g.cast_nonneg
            nlinarith

end MockTheta.N55
