module

public import MockTheta.N73BT53
public import MockTheta.N18T66
public import MockTheta.N18A
public import QSeries.Modular.RogersRamanujanWronskian
public import QSeries.Analytic.QPochhammerLower
public import QSeries.Analytic.QPochhammerParam
import Mathlib.Tactic

/-!
# `X = 𝔰 + (−q; q)∞·𝔐` is holomorphic at `q = 0` and vanishes there

`𝔰 = −Σ_k (−1)ᵏq^{−k(k+1)}τ_{2k}` (`n18_frs`) has negative powers of `q` in its terms; with
the powers collected, each term is `Σ_i q^{C(2k+2+i, 2) − k(k+1)}/(q; q)_{2k+1+i}`, and the
exponents are `≥ k + 1 + i`. So `𝔰` agrees on `0 < |q| < 1` with a function holomorphic in the
disc and `0` at `0` (`n73d_frsR`). `𝔐 = −2Λ/θ₄` (`n18_frM`) with `θ₄(q) = φ(−q) =
(q; q²)²∞(q²; q²)∞` likewise (`n73d_frMR`). Hence `X` (`n18_X`) extends to `n73d_XR`,
holomorphic in `|q| < 1` with `n73d_XR 0 = 0`.
-/

@[expose] public section

open Complex Finset Filter Topology Metric QSeries.Analytic QSeries.Modular
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N18

/-! ### Exponents -/

lemma n73d_choose_ge (k i : ℕ) : k * (k + 1) + (k + 1 + i) ≤ (2 * k + 1 + i + 1).choose 2 := by
  have h : (2 * k + 1 + i + 1).choose 2 * 2 = (2 * k + 1 + i + 1) * (2 * k + 1 + i) := by
    have hev : 2 ∣ (2 * k + 1 + i + 1) * (2 * k + 1 + i) := by
      have := (Nat.even_mul_pred_self (2 * k + 1 + i + 1)).two_dvd
      simpa using this
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.div_mul_cancel hev
  nlinarith

/-- The `(k, i)` term of `𝔰` with the powers collected. -/
def n73d_sterm (k i : ℕ) (q : ℂ) : ℂ :=
  q ^ ((2 * k + 1 + i + 1).choose 2 - k * (k + 1)) / qPochhammer q q (2 * k + 1 + i)

/-- `q^{−k(k+1)}τ_{2k}` with the powers collected. -/
def n73d_sk (k : ℕ) (q : ℂ) : ℂ := ∑' i : ℕ, n73d_sterm k i q

/-- `𝔰` as a function holomorphic in `|q| < 1`. -/
def n73d_frsR (q : ℂ) : ℂ := -∑' k : ℕ, (-1) ^ k * n73d_sk k q

/-- `Λ = Σ_n (−1)ⁿq^{(n+1)²}/(1 − q^{2n+1})`. -/
def n73d_lam (q : ℂ) : ℂ := ∑' n : ℕ, (-1) ^ n * q ^ ((n + 1) ^ 2) / (1 - q ^ (2 * n + 1))

/-- `𝔐 = −2Λ/((q; q²)²∞(q²; q²)∞)`, holomorphic in `|q| < 1`. -/
def n73d_frMR (q : ℂ) : ℂ :=
  -2 * n73d_lam q / (qPochhammerInf q (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2))

/-- `X = 𝔰 + (−q; q)∞·𝔐`, holomorphic in `|q| < 1`. -/
def n73d_XR (q : ℂ) : ℂ := n73d_frsR q + qPochhammerInf (-q) q * n73d_frMR q

/-! ### Agreement with the definitions for `q ≠ 0` -/

lemma n73d_sk_eq {q : ℂ} (hq0 : q ≠ 0) (k : ℕ) :
    n73d_sk k q = (q ^ (k * (k + 1)))⁻¹ * n18_tau q (2 * k) := by
  rw [n73d_sk, n18_tau, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  have hle : k * (k + 1) ≤ (2 * k + 1 + i + 1).choose 2 := by
    have := n73d_choose_ge k i; omega
  rw [n73d_sterm, pow_sub₀ _ hq0 hle]
  ring

lemma n73d_frsR_eq {q : ℂ} (hq0 : q ≠ 0) : n73d_frsR q = n18_frs q := by
  rw [n73d_frsR, n18_frs]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [n73d_sk_eq hq0]; ring

lemma n73d_frMR_eq {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : n73d_frMR q = n18_frM q := by
  rw [n73d_frMR, n18_frM, n18_phi_neg hq0 hq, n73d_lam]

lemma n73d_XR_eq {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : n73d_XR q = n18_X q := by
  rw [n73d_XR, n18_X, n73d_frsR_eq hq0, n73d_frMR_eq hq0 hq]

/-! ### Bounds -/

lemma n73d_qPoch_norm_ne {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) : qPochhammer q q m ≠ 0 := by
  intro h
  have h1 := norm_qPochhammer_ge_of_norm_le hq le_rfl m
  have h2 := n73b_qPoch_pos (norm_nonneg q) hq m
  rw [h, norm_zero] at h1
  linarith

lemma n73d_sterm_le {q : ℂ} {σ : ℝ} (hq : ‖q‖ ≤ σ) (hσ : σ < 1) (k i : ℕ) :
    ‖n73d_sterm k i q‖ ≤ σ ^ k * σ ^ i / qPochhammerInf σ σ := by
  have h0 := norm_nonneg q
  have hσ0 : 0 ≤ σ := h0.trans hq
  have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hq hσ
  have hc := qPochhammerInf_real_pos hσ0 hσ
  have hden : qPochhammerInf σ σ ≤ ‖qPochhammer q q (2 * k + 1 + i)‖ :=
    (qPochhammerInf_le_qPochhammer_real hσ0 hσ _).trans
      ((n73b_qPoch_anti h0 hq hσ _).trans (norm_qPochhammer_ge_of_norm_le hq1 le_rfl _))
  have hN : k + i ≤ (2 * k + 1 + i + 1).choose 2 - k * (k + 1) := by
    have := n73d_choose_ge k i; omega
  have hnum : ‖q ^ ((2 * k + 1 + i + 1).choose 2 - k * (k + 1))‖ ≤ σ ^ k * σ ^ i := by
    rw [norm_pow, ← pow_add]
    calc ‖q‖ ^ ((2 * k + 1 + i + 1).choose 2 - k * (k + 1)) ≤ ‖q‖ ^ (k + i) :=
          pow_le_pow_of_le_one h0 hq1.le hN
      _ ≤ σ ^ (k + i) := by gcongr
  rw [n73d_sterm, norm_div]
  exact div_le_div₀ (by positivity) hnum hc hden

lemma n73d_differentiableOn_sterm (k i : ℕ) : DifferentiableOn ℂ (n73d_sterm k i) (ball 0 1) := by
  intro q hq
  have hq1 : ‖q‖ < 1 := by simpa using hq
  have hd : DifferentiableAt ℂ (fun q : ℂ ↦ qPochhammer q q (2 * k + 1 + i)) q := by
    simp only [qPochhammer]; fun_prop
  exact ((differentiableAt_pow _).div hd (n73d_qPoch_norm_ne hq1 _)).differentiableWithinAt

/-- The radius and the comparison point used for the local bounds. -/
lemma n73d_local {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) :
    (1 + ‖x‖) / 2 < 1 ∧ 0 < (1 - ‖x‖) / 2 ∧ ∀ y ∈ ball x ((1 - ‖x‖) / 2), ‖y‖ ≤ (1 + ‖x‖) / 2 := by
  have hx1 : ‖x‖ < 1 := by simpa using hx
  refine ⟨by linarith, by linarith, fun y hy ↦ ?_⟩
  have := norm_le_norm_add_norm_sub' y x
  rw [mem_ball, dist_eq_norm] at hy; linarith

lemma n73d_sk_le {q : ℂ} {σ : ℝ} (hq : ‖q‖ ≤ σ) (hσ : σ < 1) (k : ℕ) :
    ‖n73d_sk k q‖ ≤ σ ^ k / ((1 - σ) * qPochhammerInf σ σ) := by
  have hσ0 : 0 ≤ σ := (norm_nonneg q).trans hq
  have hg : HasSum (fun i : ℕ ↦ σ ^ k * σ ^ i / qPochhammerInf σ σ)
      (σ ^ k / ((1 - σ) * qPochhammerInf σ σ)) := by
    have := ((hasSum_geometric_of_lt_one hσ0 hσ).mul_left (σ ^ k)).div_const (qPochhammerInf σ σ)
    convert this using 1
    field_simp
  exact tsum_of_norm_bounded hg fun i ↦ n73d_sterm_le hq hσ k i

lemma n73d_differentiableOn_sk (k : ℕ) : DifferentiableOn ℂ (n73d_sk k) (ball 0 1) := by
  refine differentiableOn_tsum_of_locally_bounded fun x hx ↦ ?_
  obtain ⟨hσ, hr, hy⟩ := n73d_local hx
  have hσ0 : 0 ≤ (1 + ‖x‖) / 2 := by positivity
  refine ⟨_, hr, fun i ↦ ((1 + ‖x‖) / 2) ^ k * ((1 + ‖x‖) / 2) ^ i /
    qPochhammerInf ((1 + ‖x‖) / 2) ((1 + ‖x‖) / 2),
    (((summable_geometric_of_lt_one hσ0 hσ).mul_left _).div_const _),
    fun i ↦ (n73d_differentiableOn_sterm k i).mono ?_,
    fun i y hy' ↦ n73d_sterm_le (hy y hy') hσ k i⟩
  intro y hy'
  have := hy y hy'
  rw [mem_ball_zero_iff]; linarith

lemma n73d_differentiableOn_frsR : DifferentiableOn ℂ n73d_frsR (ball 0 1) := by
  have h : DifferentiableOn ℂ (fun q ↦ ∑' k : ℕ, (-1) ^ k * n73d_sk k q) (ball 0 1) := by
    refine differentiableOn_tsum_of_locally_bounded fun x hx ↦ ?_
    obtain ⟨hσ, hr, hy⟩ := n73d_local hx
    have hσ0 : 0 ≤ (1 + ‖x‖) / 2 := by positivity
    refine ⟨_, hr, fun k ↦ ((1 + ‖x‖) / 2) ^ k /
      ((1 - (1 + ‖x‖) / 2) * qPochhammerInf ((1 + ‖x‖) / 2) ((1 + ‖x‖) / 2)),
      (summable_geometric_of_lt_one hσ0 hσ).div_const _, fun k ↦ ?_, fun k y hy' ↦ ?_⟩
    · refine ((differentiableOn_const _).mul (n73d_differentiableOn_sk k)).mono fun y hy' ↦ ?_
      have := hy y hy'
      rw [mem_ball_zero_iff]; linarith
    · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact n73d_sk_le (hy y hy') hσ k
  exact h.neg

lemma n73d_frsR_zero : n73d_frsR 0 = 0 := by
  have h : ∀ k i, n73d_sterm k i 0 = 0 := fun k i ↦ by
    have : (2 * k + 1 + i + 1).choose 2 - k * (k + 1) ≠ 0 := by
      have := n73d_choose_ge k i; omega
    rw [n73d_sterm, zero_pow this, zero_div]
  simp [n73d_frsR, n73d_sk, h]

lemma n73d_lam_term_le {q : ℂ} {σ : ℝ} (hq : ‖q‖ ≤ σ) (hσ : σ < 1) (n : ℕ) :
    ‖(-1) ^ n * q ^ ((n + 1) ^ 2) / (1 - q ^ (2 * n + 1))‖ ≤ σ ^ n / (1 - σ) := by
  have h0 := norm_nonneg q
  have hσ0 : 0 ≤ σ := h0.trans hq
  have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hq hσ
  have hden : 1 - σ ≤ ‖1 - q ^ (2 * n + 1)‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (q ^ (2 * n + 1))
    rw [norm_one, norm_pow] at h1
    have : ‖q‖ ^ (2 * n + 1) ≤ ‖q‖ := by
      calc ‖q‖ ^ (2 * n + 1) ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one h0 hq1.le (by omega)
        _ = ‖q‖ := pow_one _
    linarith
  have hnum : ‖(-1 : ℂ) ^ n * q ^ ((n + 1) ^ 2)‖ ≤ σ ^ n := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    calc ‖q‖ ^ ((n + 1) ^ 2) ≤ ‖q‖ ^ n := pow_le_pow_of_le_one h0 hq1.le (by nlinarith)
      _ ≤ σ ^ n := by gcongr
  rw [norm_div]
  exact div_le_div₀ (by positivity) hnum (by linarith) hden

lemma n73d_differentiableOn_lam : DifferentiableOn ℂ n73d_lam (ball 0 1) := by
  refine differentiableOn_tsum_of_locally_bounded fun x hx ↦ ?_
  obtain ⟨hσ, hr, hy⟩ := n73d_local hx
  have hσ0 : 0 ≤ (1 + ‖x‖) / 2 := by positivity
  refine ⟨_, hr, fun n ↦ ((1 + ‖x‖) / 2) ^ n / (1 - (1 + ‖x‖) / 2),
    (summable_geometric_of_lt_one hσ0 hσ).div_const _, fun n y hy' ↦ ?_,
    fun n y hy' ↦ n73d_lam_term_le (hy y hy') hσ n⟩
  have hy1 : ‖y‖ < 1 := lt_of_le_of_lt (hy y hy') hσ
  have hne : 1 - y ^ (2 * n + 1) ≠ 0 := by
    intro h
    have : ‖y ^ (2 * n + 1)‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_pow] at this
    have := pow_lt_one₀ (norm_nonneg y) hy1 (by omega : 2 * n + 1 ≠ 0)
    linarith
  exact (DifferentiableAt.div (c := fun y : ℂ ↦ (-1) ^ n * y ^ ((n + 1) ^ 2))
    (d := fun y : ℂ ↦ 1 - y ^ (2 * n + 1)) (by fun_prop) (by fun_prop) hne).differentiableWithinAt

lemma n73d_lam_zero : n73d_lam 0 = 0 := by simp [n73d_lam]

lemma n73d_poch_ne {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) : qPochhammerInf a q ≠ 0 := by
  refine qPochhammerInf_ne_zero a hq fun i h ↦ ?_
  have : ‖a * q ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖a‖ * ‖q‖ ^ i ≤ ‖a‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
      _ < 1 := by linarith
  rw [h, norm_one] at this
  exact lt_irrefl _ this

lemma n73d_differentiableOn_frMR : DifferentiableOn ℂ n73d_frMR (ball 0 1) := by
  have h2 : ∀ z ∈ ball (0 : ℂ) 1, ‖z ^ 2‖ < 1 := fun z hz ↦ by
    have : ‖z‖ < 1 := by simpa using hz
    rw [norm_pow]; nlinarith [norm_nonneg z]
  have hd1 := differentiableOn_qPochhammerInf_comp isOpen_ball differentiableOn_id
    (differentiableOn_pow 2) h2
  have hd2 := differentiableOn_qPochhammerInf_comp isOpen_ball (differentiableOn_pow 2)
    (differentiableOn_pow 2) h2
  refine ((differentiableOn_const _).mul n73d_differentiableOn_lam).div ((hd1.pow 2).mul hd2)
    fun z hz ↦ ?_
  have hz1 : ‖z‖ < 1 := by simpa using hz
  exact mul_ne_zero (pow_ne_zero _ (n73d_poch_ne hz1 (h2 z hz))) (n73d_poch_ne (h2 z hz) (h2 z hz))

lemma n73d_frMR_zero : n73d_frMR 0 = 0 := by simp [n73d_frMR, n73d_lam_zero]

/-- `X` extends holomorphically to `|q| < 1`, with value `0` at `q = 0`. -/
theorem n73d_X_holo :
    DifferentiableOn ℂ n73d_XR (ball 0 1) ∧ n73d_XR 0 = 0 ∧
      ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n73d_XR q = n18_X q := by
  refine ⟨?_, by simp [n73d_XR, n73d_frsR_zero, n73d_frMR_zero], fun q hq0 hq ↦ n73d_XR_eq hq0 hq⟩
  have hd := differentiableOn_qPochhammerInf_comp isOpen_ball differentiableOn_id.neg
    differentiableOn_id (show ∀ z ∈ ball (0 : ℂ) 1, ‖id z‖ < 1 from fun z hz ↦ by simpa using hz)
  exact n73d_differentiableOn_frsR.add (hd.mul n73d_differentiableOn_frMR)

end MockTheta.N73
