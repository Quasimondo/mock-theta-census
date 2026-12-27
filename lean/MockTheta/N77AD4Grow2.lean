module

public import MockTheta.N77AD4Psi4
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# v288 Corollary 157 (3): the growth of `𝒞₁(e^{+t})` and `𝒞₁⁽²⁾(e^{+t})`

By Theorem 335 (2), `𝒞₁(e^{+t}) = 1/2 + (3/2)F(e^{−t}) + (1/2)P(3Ψ₄(e^{−t}) − 2)` with
`P = (−q; q)_∞²/(−q³; q³)_∞ = E(2t)²E(3t)/(E(t)²E(6t))`. Through
`QSeries.Modular.qPochhammerInf_exp_neg`, `P = 2^{−1/2}e^{5π²/(36t)}e^{−t/24}·W` with
`W = D(2t)²D(3t)/(D(t)²D(6t)) = 1 + O(t)`; with `Ψ₄(e^{−t}) = 1 + O(t)` (`n77_ad4_Psi4_rate`)
and `F(e^{−t}) = O(1)` this gives `𝒞₁(e^{+t}) = (2√2)^{−1}e^{5π²/(36t)}(1 + O(t))`, and
`𝒞₁⁽²⁾ = 𝒞₁ + P` triples the constant.
-/

@[expose] public section

open Finset Filter Topology Complex Real QSeries.Analytic QSeries.Modular
open scoped QTheory Nat

noncomputable section

namespace MockTheta.N77

/-- `f(t) = O(t)` on `0 < t ≤ 1/2`. -/
def n77_ad4_Lin (f : ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ‖f t‖ ≤ C * t

lemma n77_ad4_Lin_add {f g : ℝ → ℂ} (hf : n77_ad4_Lin f) (hg : n77_ad4_Lin g) :
    n77_ad4_Lin fun t ↦ f t + g t := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun t ht ht2 ↦ (norm_add_le _ _).trans (by linarith [hC t ht ht2, hD t ht ht2])⟩

lemma n77_ad4_Lin_smul {f : ℝ → ℂ} (hf : n77_ad4_Lin f) (a : ℂ) :
    n77_ad4_Lin fun t ↦ a * f t := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨‖a‖ * C, fun t ht ht2 ↦ ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC t ht ht2) (norm_nonneg _)

lemma n77_ad4_Lin_congr {f g : ℝ → ℂ} (hf : n77_ad4_Lin f)
    (h : ∀ t, 0 < t → t ≤ 1 / 2 → g t = f t) : n77_ad4_Lin g := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun t ht ht2 ↦ by rw [h t ht ht2]; exact hC t ht ht2⟩

/-- `x − 1, y − 1 = O(t)` give `xy − 1 = O(t)`. -/
lemma n77_ad4_Lin_mul {x y : ℝ → ℂ} (hx : n77_ad4_Lin fun t ↦ x t - 1)
    (hy : n77_ad4_Lin fun t ↦ y t - 1) : n77_ad4_Lin fun t ↦ x t * y t - 1 := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  have hD0 : 0 ≤ D := by
    have := (norm_nonneg _).trans (hD (1 / 2) (by norm_num) le_rfl); linarith
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC (1 / 2) (by norm_num) le_rfl); linarith
  refine ⟨C * (1 + D) + D, fun t ht ht2 ↦ ?_⟩
  beta_reduce at hC hD ⊢
  have e : x t * y t - 1 = (x t - 1) * y t + (y t - 1) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hy1 : ‖y t‖ ≤ 1 + D := by
    have h1 := norm_sub_norm_le (y t) 1
    rw [norm_one] at h1
    nlinarith [hD t ht ht2]
  have := mul_le_mul (hC t ht ht2) hy1 (norm_nonneg _) (by positivity)
  nlinarith [hD t ht ht2]

lemma n77_ad4_Lin_inv {x : ℝ → ℂ} (hx : n77_ad4_Lin fun t ↦ x t - 1)
    (hb : ∀ t, 0 < t → t ≤ 1 / 2 → 1 / 2 ≤ ‖x t‖) : n77_ad4_Lin fun t ↦ (x t)⁻¹ - 1 := by
  obtain ⟨C, hC⟩ := hx
  refine ⟨2 * C, fun t ht ht2 ↦ ?_⟩
  beta_reduce at hC ⊢
  have h0 : x t ≠ 0 := fun h ↦ by have := hb t ht ht2; rw [h, norm_zero] at this; norm_num at this
  rw [show (x t)⁻¹ - 1 = (1 - x t) / x t by field_simp, norm_div,
    div_le_iff₀ (by linarith [hb t ht ht2]), norm_sub_rev]
  have := hb t ht ht2
  have hC0 : 0 ≤ C * t := (norm_nonneg _).trans (hC t ht ht2)
  nlinarith [hC t ht ht2]

lemma n77_ad4_D_lin {k : ℝ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    n77_ad4_Lin fun t ↦ etaDual (k * t) - 1 := by
  refine ⟨2 * Real.exp 2, fun t ht ht2 ↦ ?_⟩
  beta_reduce
  have hπ := Real.pi_pos
  have hkt : 0 < k * t := mul_pos (by linarith) ht
  refine (norm_etaDual_sub_one_le hkt (by nlinarith)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 2 * Real.exp 2)
  have hx : 0 < 4 * π ^ 2 / (k * t) := div_pos (by positivity) hkt
  refine (n77_ad4_exp_le_inv hx).trans ?_
  rw [inv_div, div_le_iff₀ (by positivity)]
  have h3 := Real.pi_gt_three
  have h36 : 6 < 4 * π ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hk6 ht.le, mul_lt_mul_of_pos_left h36 ht]

lemma n77_ad4_D_lower {k : ℝ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) (t : ℝ) (ht : 0 < t)
    (ht2 : t ≤ 1 / 2) : 1 / 2 ≤ ‖etaDual (k * t)‖ :=
  (etaDual_bounds (mul_pos (by linarith) ht) (by nlinarith)).1

lemma n77_ad4_Dinv_lin {k : ℝ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    n77_ad4_Lin fun t ↦ (etaDual (k * t))⁻¹ - 1 :=
  n77_ad4_Lin_inv (n77_ad4_D_lin hk1 hk6) (n77_ad4_D_lower hk1 hk6)

/-- `W = D(2t)²D(3t)/(D(t)²D(6t))`. -/
def n77_ad4_W2 (t : ℝ) : ℂ :=
  etaDual (2 * t) ^ 2 * etaDual (3 * t) / (etaDual (1 * t) ^ 2 * etaDual (6 * t))

lemma n77_ad4_W2_lin : n77_ad4_Lin fun t ↦ n77_ad4_W2 t - 1 := by
  have h2 := n77_ad4_D_lin (k := 2) (by norm_num) (by norm_num)
  have h3 := n77_ad4_D_lin (k := 3) (by norm_num) (by norm_num)
  have i1 := n77_ad4_Dinv_lin (k := 1) le_rfl (by norm_num)
  have i6 := n77_ad4_Dinv_lin (k := 6) (by norm_num) le_rfl
  have hall := n77_ad4_Lin_mul (n77_ad4_Lin_mul (n77_ad4_Lin_mul (n77_ad4_Lin_mul
    (n77_ad4_Lin_mul h2 h2) h3) i1) i1) i6
  refine n77_ad4_Lin_congr hall fun t ht ht2 ↦ ?_
  rw [n77_ad4_W2]
  field_simp

lemma n77_ad4_expt_lin : n77_ad4_Lin fun t ↦ cexp (-((t / 24 : ℝ) : ℂ)) - 1 := by
  refine ⟨1 / 24, fun t ht ht2 ↦ ?_⟩
  beta_reduce
  rw [← ofReal_neg, ← ofReal_exp, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
    abs_sub_comm, abs_of_nonneg (by
      have := Real.exp_le_one_iff.2 (show -(t / 24) ≤ 0 by linarith); linarith)]
  have := Real.add_one_le_exp (-(t / 24))
  linarith

/-- The `A`-part of `P`: `A(2t)²A(3t) = 2^{−1/2}e^{5π²/(36t)}e^{−t/24}·A(t)²A(6t)`. -/
lemma n77_ad4_A_P {t : ℝ} (ht : 0 < t) :
    n77_ad4_A (2 * t) ^ 2 * n77_ad4_A (3 * t) = rexp (5 * π ^ 2 / (36 * t)) / √2 *
      rexp (-(t / 24)) * (n77_ad4_A (1 * t) ^ 2 * n77_ad4_A (6 * t)) := by
  have hπ := Real.pi_pos
  unfold n77_ad4_A
  have s2 : √(2 * π / (2 * t)) ^ 2 = π / t := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  have s1 : √(2 * π / (1 * t)) ^ 2 = 2 * π / t := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have s36 : √2 * √(2 * π / (3 * t)) = 2 * √(2 * π / (6 * t)) := by
    rw [← Real.sqrt_mul (by norm_num), show 2 * (2 * π / (3 * t)) = 2 ^ 2 * (2 * π / (6 * t)) by
      field_simp; ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hE : rexp (2 * t / 24 - π ^ 2 / (6 * (2 * t))) ^ 2 *
      rexp (3 * t / 24 - π ^ 2 / (6 * (3 * t))) = rexp (5 * π ^ 2 / (36 * t)) * rexp (-(t / 24)) *
        (rexp (1 * t / 24 - π ^ 2 / (6 * (1 * t))) ^ 2 * rexp (6 * t / 24 - π ^ 2 / (6 * (6 * t))))
      := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    congr 1; push_cast; field_simp; ring
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff h2.ne']
  calc (√(2 * π / (2 * t)) * rexp (2 * t / 24 - π ^ 2 / (6 * (2 * t)))) ^ 2 *
        (√(2 * π / (3 * t)) * rexp (3 * t / 24 - π ^ 2 / (6 * (3 * t)))) * √2
      = √(2 * π / (2 * t)) ^ 2 * (√2 * √(2 * π / (3 * t))) *
        (rexp (2 * t / 24 - π ^ 2 / (6 * (2 * t))) ^ 2 *
          rexp (3 * t / 24 - π ^ 2 / (6 * (3 * t)))) := by ring
    _ = π / t * (2 * √(2 * π / (6 * t))) * (rexp (5 * π ^ 2 / (36 * t)) * rexp (-(t / 24)) *
        (rexp (1 * t / 24 - π ^ 2 / (6 * (1 * t))) ^ 2 *
          rexp (6 * t / 24 - π ^ 2 / (6 * (6 * t))))) := by rw [s2, s36, hE]
    _ = _ := by rw [mul_pow, s1]; ring

/-- `P = 2^{−1/2}e^{5π²/(36t)}e^{−t/24}·W`. -/
lemma n77_ad4_P_eq {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    (-n77_ad4_b t; n77_ad4_b t)_∞ ^ 2 / (-n77_ad4_b t ^ 3; n77_ad4_b t ^ 3)_∞ =
      ((rexp (5 * π ^ 2 / (36 * t)) / √2 : ℝ) : ℂ) * cexp (-((t / 24 : ℝ) : ℂ)) *
        n77_ad4_W2 t := by
  have hπ := Real.pi_pos
  set b := n77_ad4_b t with hbdef
  have hb := n77_ad4_norm_b_lt ht
  have hb3 : ‖b ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hb (by norm_num)
  have n1 := qPochhammerInf_mul_neg_sq b hb
  have n3 := qPochhammerInf_mul_neg_sq (b ^ 3) hb3
  rw [← pow_mul] at n3
  have e1 := n77_ad4_pochE ht 1 one_pos
  have e2 := n77_ad4_pochE ht 2 two_pos
  have e3 := n77_ad4_pochE ht 3 (by norm_num)
  have e6 := n77_ad4_pochE ht 6 (by norm_num)
  rw [pow_one, ← hbdef] at e1
  rw [← hbdef] at e2 e3 e6
  push_cast at e1 e2 e3 e6
  norm_num at n3
  have hE1 : (b; b)_∞ ≠ 0 := qPochhammerInf_self_ne_zero hb
  have hE3 : (b ^ 3; b ^ 3)_∞ ≠ 0 := qPochhammerInf_self_ne_zero hb3
  have h1 : (-b; b)_∞ = (b ^ 2; b ^ 2)_∞ / (b; b)_∞ := by rw [eq_div_iff hE1, mul_comm, n1]
  have h3 : (-b ^ 3; b ^ 3)_∞ = (b ^ 6; b ^ 6)_∞ / (b ^ 3; b ^ 3)_∞ := by
    rw [eq_div_iff hE3, mul_comm, n3]
  have hA : ∀ s : ℝ, 0 < s → (n77_ad4_A s : ℂ) ≠ 0 := fun s hs ↦ by
    have : 0 < n77_ad4_A s := by unfold n77_ad4_A; positivity
    exact_mod_cast this.ne'
  have hD : ∀ c : ℝ, 1 ≤ c → c ≤ 6 → etaDual (c * t) ≠ 0 := fun c hc1 hc6 h ↦ by
    have := n77_ad4_D_lower hc1 hc6 t ht ht2
    rw [h, norm_zero] at this; norm_num at this
  have hreal := n77_ad4_A_P ht
  have hC : (n77_ad4_A (2 * t) : ℂ) ^ 2 * (n77_ad4_A (3 * t) : ℂ) =
      ((rexp (5 * π ^ 2 / (36 * t)) / √2 : ℝ) : ℂ) * cexp (-((t / 24 : ℝ) : ℂ)) *
        ((n77_ad4_A (1 * t) : ℂ) ^ 2 * (n77_ad4_A (6 * t) : ℂ)) := by
    rw [← ofReal_neg, ← ofReal_exp]; exact_mod_cast hreal
  have hD1 := hD 1 le_rfl (by norm_num)
  have hD2 := hD 2 (by norm_num) (by norm_num)
  have hD3 := hD 3 (by norm_num) (by norm_num)
  have hD6 := hD 6 (by norm_num) le_rfl
  have hA1 := hA (1 * t) (by positivity)
  have hA3 := hA (3 * t) (by positivity)
  have hA6 := hA (6 * t) (by positivity)
  rw [h1, h3, e1, e2, e3, e6, n77_ad4_W2]
  generalize (n77_ad4_A (1 * t) : ℂ) = a1 at hA1 hC ⊢
  generalize (n77_ad4_A (2 * t) : ℂ) = a2 at hC ⊢
  generalize (n77_ad4_A (3 * t) : ℂ) = a3 at hA3 hC ⊢
  generalize (n77_ad4_A (6 * t) : ℂ) = a6 at hA6 hC ⊢
  generalize etaDual (1 * t) = d1 at hD1 ⊢
  generalize etaDual (2 * t) = d2 at hD2 ⊢
  generalize etaDual (3 * t) = d3 at hD3 ⊢
  generalize etaDual (6 * t) = d6 at hD6 ⊢
  field_simp
  linear_combination hC

/-- `N(t) = e^{5π²/(36t)}/(2√2)`. -/
def n77_ad4_N (t : ℝ) : ℝ := rexp (5 * π ^ 2 / (36 * t)) / (2 * √2)

lemma n77_ad4_N_inv_le {t : ℝ} (ht : 0 < t) : (n77_ad4_N t)⁻¹ ≤ 4 * t := by
  have hπ := Real.pi_pos
  have hx : 0 < 5 * π ^ 2 / (36 * t) := by positivity
  have h1 := n77_ad4_exp_le_inv hx
  have hs : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [n77_ad4_N, inv_div, Real.exp_neg] at *
  rw [div_eq_mul_inv]
  have h3 := Real.pi_gt_three
  have hi : 36 * t / (5 * π ^ 2) ≤ t := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos ht (show 0 < 5 * π ^ 2 - 36 by nlinarith)]
  have := mul_le_mul hs (h1.trans hi) (by positivity) (by norm_num)
  nlinarith

/-- **v288 Corollary 157 (3)**, the outside growth: there is `C` with
`|𝒞₁(e^{+t})/N − 1| ≤ Ct` and `|𝒞₁⁽²⁾(e^{+t})/(3N) − 1| ≤ Ct` for `0 < t ≤ 1/2`, where
`N = e^{5π²/(36t)}/(2√2)`.

Scope: of (3), the two outside growth rates, with `O(t)` on the explicit range `0 < t ≤ 1/2`;
`ω` is any root of `ω² + ω + 1 = 0` (it enters only through `𝒞₁(q⁻¹) = H(−ω; q⁻¹)`). The inside
rate is `n77_ad4_cor157_grow_in`, the limit `𝒞₁⋆(e^{+t}) → −1` is `n77_ad2_cor157_limits`.
[formalises: v288 Corollary 157 (part 3, growth of C1 and C1two outside)] -/
theorem n77_ad4_cor157_grow_out : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
    ‖n77_ad1_C1 ((rexp (-t) : ℂ))⁻¹ / (n77_ad4_N t : ℂ) - 1‖ ≤ C * t ∧
    ‖n77_ad1_C1two ((rexp (-t) : ℂ))⁻¹ / (3 * (n77_ad4_N t : ℂ)) - 1‖ ≤ C * t := by
  obtain ⟨ω, hω⟩ := n77_ad4_omega0
  -- the pieces
  have hPsi : n77_ad4_Lin fun t ↦ (3 * n77_ad1_Psi4 (rexp (-t) : ℂ) - 2) - 1 := by
    obtain ⟨C, hC⟩ := n77_ad4_Psi4_rate
    refine n77_ad4_Lin_congr (n77_ad4_Lin_smul ⟨C, hC⟩ 3) fun t _ _ ↦ by ring
  have hx := n77_ad4_Lin_mul (n77_ad4_Lin_mul n77_ad4_expt_lin n77_ad4_W2_lin) hPsi
  have hew := n77_ad4_Lin_mul n77_ad4_expt_lin n77_ad4_W2_lin
  obtain ⟨C0, hC0⟩ := n77_ad4_F6_exp 1
  set B := 1 / 2 + 3 / 2 * (‖n77_ad4_c6 0‖ + |C0|) with hB
  have hr : n77_ad4_Lin fun t ↦ (1 / 2 + 3 / 2 * n77_ad1_F (rexp (-t) : ℂ)) /
      (n77_ad4_N t : ℂ) := by
    refine ⟨4 * B, fun t ht ht2 ↦ ?_⟩
    have hN : 0 < n77_ad4_N t := by unfold n77_ad4_N; positivity
    have hF : ‖n77_ad1_F (rexp (-t) : ℂ)‖ ≤ ‖n77_ad4_c6 0‖ + |C0| := by
      have h := hC0 t ht ht2
      simp only [Finset.sum_range_one, pow_zero, mul_one, one_mul, zero_add, pow_one] at h
      have := norm_sub_norm_le (n77_ad1_F (rexp (-t) : ℂ)) (n77_ad4_c6 0)
      nlinarith [le_abs_self C0, abs_nonneg C0]
    rw [norm_div, norm_real, Real.norm_of_nonneg hN.le, div_eq_mul_inv]
    have hn : ‖(1 / 2 : ℂ) + 3 / 2 * n77_ad1_F (rexp (-t) : ℂ)‖ ≤ B := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, show ‖(3 / 2 : ℂ)‖ = 3 / 2 by
        norm_num]
      rw [hB]; linarith
    have := mul_le_mul hn (n77_ad4_N_inv_le ht) (by positivity) ((norm_nonneg _).trans hn)
    linarith
  -- the identities
  have hfacts : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      n77_ad1_C1 ((rexp (-t) : ℂ))⁻¹ / (n77_ad4_N t : ℂ) - 1 =
        (cexp (-((t / 24 : ℝ) : ℂ)) * n77_ad4_W2 t * (3 * n77_ad1_Psi4 (rexp (-t) : ℂ) - 2) - 1) +
        (1 / 2 + 3 / 2 * n77_ad1_F (rexp (-t) : ℂ)) / (n77_ad4_N t : ℂ) ∧
      n77_ad1_C1two ((rexp (-t) : ℂ))⁻¹ / (3 * (n77_ad4_N t : ℂ)) - 1 =
        1 / 3 * ((n77_ad1_C1 ((rexp (-t) : ℂ))⁻¹ / (n77_ad4_N t : ℂ) - 1) +
          2 * (cexp (-((t / 24 : ℝ) : ℂ)) * n77_ad4_W2 t - 1)) := by
    intro t ht ht2
    have hq0 : (rexp (-t) : ℂ) ≠ 0 := n77_ad4_b_ne
    have hq := n77_ad4_norm_b_lt ht
    obtain ⟨⟨-, h1⟩, -, -, -, -, -, h3, -⟩ := n77_ad2_thm335_two hq0 hq hω
    obtain ⟨hc, -⟩ := n77_ad1_C_inv hq0 hq hω
    have hP := n77_ad4_P_eq ht ht2
    rw [n77_ad4_b] at hP
    have hN : (n77_ad4_N t : ℂ) ≠ 0 := by
      have : 0 < n77_ad4_N t := by unfold n77_ad4_N; positivity
      exact_mod_cast this.ne'
    have hNP : ((rexp (5 * π ^ 2 / (36 * t)) / √2 : ℝ) : ℂ) = 2 * (n77_ad4_N t : ℂ) := by
      rw [n77_ad4_N]; push_cast
      have : (√2 : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < √2 by positivity).ne'
      field_simp
    rw [hNP] at hP
    have hC1 : n77_ad1_C1 ((rexp (-t) : ℂ))⁻¹ = 1 / 2 + 3 / 2 * n77_ad1_F (rexp (-t) : ℂ) +
        (n77_ad4_N t : ℂ) * (cexp (-((t / 24 : ℝ) : ℂ)) * n77_ad4_W2 t) *
          (3 * n77_ad1_Psi4 (rexp (-t) : ℂ) - 2) := by
      rw [hc, h1, hP]; ring
    refine ⟨?_, ?_⟩
    · rw [hC1]; field_simp; ring
    · rw [h3, ← hc, hP, hC1]; field_simp; ring
  have hL1 := n77_ad4_Lin_congr (n77_ad4_Lin_add hx hr) fun t ht ht2 ↦ (hfacts t ht ht2).1
  have hL2 := n77_ad4_Lin_congr (n77_ad4_Lin_smul (n77_ad4_Lin_add hL1
    (n77_ad4_Lin_smul hew 2)) (1 / 3)) fun t ht ht2 ↦ (hfacts t ht ht2).2
  obtain ⟨C1, hC1⟩ := hL1
  obtain ⟨C2, hC2⟩ := hL2
  refine ⟨max C1 C2, fun t ht ht2 ↦ ⟨(hC1 t ht ht2).trans ?_, (hC2 t ht ht2).trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le

end MockTheta.N77
