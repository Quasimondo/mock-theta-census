module

public import MockTheta.N77AC90
public import MockTheta.N75B1Circle
public import QSeries.Analytic.LaurentUnique
import Mathlib.Tactic

/-!
# v224 Corollary 90 without the hypothesis `V₄ = −p`

`v₄(q) = Σ_{n≥0}(−1)ⁿq^{2n²}/(−q; q²)_{2n}` (v224 §3, the series `v₄` of Kalita, Kundu, Storzer
and Wang) is `1 − P(q)` (`n77_ss_v4_eq`: the term `n = 0` is `1`, the others are the terms of
`−P`), so its coefficients are `V₄(0) = 1` and `V₄(n) = −p(n)` for `n ≥ 1`
(`n77_ss_coeffV4`). Corollary 90 then holds with `V₄` the coefficients of `v₄`
(`n77_ss_C90`); it supersedes `n77_a_C90`.
-/

@[expose] public section

open Complex Set Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.V189 MockTheta.N60 MockTheta.N65 MockTheta.N75 QSeries.Analytic

/-- `v₄(q) = Σ_{n≥0}(−1)ⁿq^{2n²}/(−q; q²)_{2n}`. -/
def n77_ss_v4 (q : ℂ) : ℂ :=
  ∑' n : ℕ, (-1) ^ n * q ^ (2 * n ^ 2) * (∏ k ∈ range (2 * n), (1 + q ^ (2 * k + 1)))⁻¹

/-- The terms of `v₄`. -/
def n77_ss_v4t (q : ℂ) (n : ℕ) : ℂ :=
  (-1) ^ n * q ^ (2 * n ^ 2) * (∏ k ∈ range (2 * n), (1 + q ^ (2 * k + 1)))⁻¹

/-- `1/|(−q; q²)_M| ≤ e^{2S(t, 2θ)}` for `q = e^{−t+iθ}`, uniformly in `M`. -/
lemma n77_ss_inv_prod_le {t θ : ℝ} (ht : 0 < t) (M : ℕ) :
    ‖(∏ k ∈ range M, (1 + cexp (-t + θ * I) ^ (2 * k + 1)))⁻¹‖ ≤
      Real.exp (2 * Smaj t (2 * θ)) := by
  set q := cexp (-t + θ * I) with hqdef
  have hqn : ‖q‖ < 1 := by
    rw [hqdef, Complex.norm_exp]; simp only [add_re, neg_re, ofReal_re, mul_re, I_re, I_im,
      ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hne : ∀ k ∈ range M, (1 : ℂ) + q ^ (2 * k + 1) ≠ 0 := by
    intro k _ h
    have h1 : q ^ (2 * k + 1) = -1 := by linear_combination h
    have : ‖q ^ (2 * k + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqn (by omega)
    rw [h1, norm_neg, norm_one] at this
    exact lt_irrefl _ this
  have hpos : ∀ k ∈ range M, 0 < ‖(1 : ℂ) + q ^ (2 * k + 1)‖ := fun k hk ↦
    norm_pos_iff.2 (hne k hk)
  rw [norm_inv, norm_prod]
  have e : ∏ k ∈ range M, ‖(1 : ℂ) + q ^ (2 * k + 1)‖ =
      Real.exp (∑ k ∈ range M, Real.log ‖(1 : ℂ) + q ^ (2 * k + 1)‖) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun k hk ↦ (Real.exp_log (hpos k hk)).symm
  rw [e, ← Real.exp_neg]
  exact Real.exp_le_exp.2 (n75_b1_crude ht M)

/-- The terms of `v₄` are summable for `|q| < 1`. -/
lemma n77_ss_v4t_summable {q : ℂ} (hq : ‖q‖ < 1) : Summable (n77_ss_v4t q) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · refine (hasSum_single 0 fun n hn ↦ ?_).summable
    simp [n77_ss_v4t, zero_pow (show 2 * n ^ 2 ≠ 0 by positivity)]
  · obtain ⟨t, θ, ht, hqe⟩ : ∃ t θ : ℝ, 0 < t ∧ q = cexp (-t + θ * I) := by
      refine ⟨-Real.log ‖q‖, q.arg, ?_, ?_⟩
      · have := Real.log_neg (norm_pos_iff.2 hq0) hq; linarith
      · conv_lhs => rw [← Complex.exp_log hq0]
        congr 1
        rw [Complex.log]; push_cast; ring
    set K := Real.exp (2 * Smaj t (2 * θ))
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left K)
      fun n ↦ ?_
    rw [n77_ss_v4t, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow]
    have h1 : ‖q‖ ^ (2 * n ^ 2) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg _) hq.le (by nlinarith)
    have h2 : ‖(∏ k ∈ range (2 * n), (1 + q ^ (2 * k + 1)))⁻¹‖ ≤ K := by
      rw [hqe]; exact n77_ss_inv_prod_le ht _
    calc ‖q‖ ^ (2 * n ^ 2) * ‖(∏ k ∈ range (2 * n), (1 + q ^ (2 * k + 1)))⁻¹‖
        ≤ ‖q‖ ^ n * K := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = K * ‖q‖ ^ n := mul_comm _ _

/-- **`v₄ = 1 − P`** on the unit disc. -/
theorem n77_ss_v4_eq {q : ℂ} (hq : ‖q‖ < 1) : n77_ss_v4 q = 1 - n75_b1_P q := by
  have hs := n77_ss_v4t_summable hq
  have h0 : n77_ss_v4t q 0 = 1 := by simp [n77_ss_v4t]
  have hshift : ∀ m : ℕ, n77_ss_v4t q (m + 1) = -((-1) ^ m * q ^ (2 * (m + 1) ^ 2) *
      (∏ k ∈ range (2 * (m + 1)), (1 + q ^ (2 * k + 1)))⁻¹) := by
    intro m; simp only [n77_ss_v4t, pow_succ]; ring
  have e : n77_ss_v4 q = ∑' n, n77_ss_v4t q n := rfl
  rw [e, hs.tsum_eq_zero_add, h0]
  simp_rw [hshift]
  rw [tsum_neg, n75_b1_P, sub_eq_add_neg]

/-- A power series that converges on the unit disc converges absolutely at `|z| = 1/4`. -/
lemma n77_ss_abs_summable {a : ℕ → ℝ} {f : ℂ → ℂ} (h : n75_b3_coeff a f) :
    Summable fun n ↦ ‖(a n : ℂ)‖ * (1 / 4 : ℝ) ^ n := by
  have h2 := h (1 / 2) (by norm_num)
  have ht := h2.summable.tendsto_atTop_zero
  obtain ⟨M, hM⟩ : ∃ M, ∀ n, ‖(a n : ℂ) * (1 / 2 : ℂ) ^ n‖ ≤ M := by
    obtain ⟨M, hM⟩ := ht.norm.bddAbove_range
    exact ⟨M, fun n ↦ hM ⟨n, rfl⟩⟩
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left M)
  have hn := hM n
  rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hn
  have e : (1 / 4 : ℝ) ^ n = (1 / 2) ^ n * (1 / 2) ^ n := by
    rw [← mul_pow]; norm_num
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

/-- **The coefficients of `v₄`**: `V₄(n) = −p(n)` for `n ≥ 1`. -/
theorem n77_ss_coeffV4 {p V4 : ℕ → ℝ} (hp : n75_b3_coeff p n75_b1_P)
    (hV4 : n75_b3_coeff V4 n77_ss_v4) {n : ℕ} (hn : 1 ≤ n) : V4 n = -p n := by
  set b : ℕ → ℝ := fun k ↦ (if k = 0 then 1 else 0) - p k
  have hb : n75_b3_coeff b n77_ss_v4 := by
    intro q hq
    rw [n77_ss_v4_eq hq]
    have h1 : HasSum (fun k ↦ ((if k = 0 then 1 else 0 : ℝ) : ℂ) * q ^ k) 1 := by
      convert hasSum_single (f := fun k : ℕ ↦ ((if k = 0 then 1 else 0 : ℝ) : ℂ) * q ^ k) 0
        (fun k hk ↦ by simp [hk]) using 1
      simp
    convert h1.sub (hp q hq) using 1
    funext k; simp only [b]; push_cast; ring
  have key := powerSeries_coeff_eq_of_punctured (a := fun k ↦ (V4 k : ℂ))
    (b := fun k ↦ (b k : ℂ)) (r := 1 / 4) (by norm_num) (n77_ss_abs_summable hV4)
    (n77_ss_abs_summable hb) (fun z _ hz ↦ by
      have hz1 : ‖z‖ < 1 := by linarith
      rw [(hV4 z hz1).tsum_eq, (hb z hz1).tsum_eq]) n
  have : V4 n = b n := by exact_mod_cast key
  rw [this]; simp only [b, show n ≠ 0 by omega, if_false]; ring

/-- `n75_b2_C90form` depends only on the values for large `n`. -/
lemma n77_ss_C90form_congr {d d' : ℕ → ℝ} (h : ∀ n, 1 ≤ n → d n = d' n)
    (hd : n75_b2_C90form d') : n75_b2_C90form d := by
  obtain ⟨C, N, hN⟩ := hd
  refine ⟨C, max N 1, fun n hn ↦ ?_⟩
  obtain ⟨ε, hε, he⟩ := hN n (le_of_max_le_left hn)
  exact ⟨ε, hε, by rw [h n (le_of_max_le_right hn)]; exact he⟩

/-- **Corollary 90** of v224: with `κ = 17√(3V)/432`,
`c(n) = (−1)ⁿ3^{−1/4}n^{−1/2}e^{√(Vn)}·[(1 + κ/√n)cos(√(Vn) + π/4) + (κ/√n)sin(√(Vn) + π/4) +
O(1/n)]`, and the same for `−2p(n) = 2V₄(n)` and for `−V₃(n)`; the bracket is
`(1 + κ/√n)cos(√(Vn) + π/4 − κ/√n) + O(1/n)`.

Scope: as `n77_a_C90`, with `V₄` the coefficients of `v₄ = Σ(−1)ⁿq^{2n²}/(−q; q²)_{2n}`
(`n77_ss_v4`), so `V₄ = −p` (for `n ≥ 1`) is proved (`n77_ss_coeffV4`); `V₃` enters through the
identity `V₃(n) = (−1)ⁿV₁(n) + 2p(n)` (`T = v₁(−q) + 2P`, identity (10) of KKSW), a hypothesis,
as is the bound `V₁(n) = O(e^{(√V/2)√n})` of Folsom, Males, Rolen and Storzer; this supersedes
`n77_a_C90`.
[formalises: v224 Corollary 90 (given the FMRS bound and the identity for V₃)] -/
theorem n77_ss_C90 (V1 p V3 V4 : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) (hV4 : n75_b3_coeff V4 n77_ss_v4)
    (hT : ∀ n, V3 n = (-1) ^ n * V1 n + 2 * p n)
    (hFMRS : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |V1 n| ≤ K * Real.exp (N44.n44_wn n)) :
    n75_b2_C90form N55.n55_c ∧ n75_b2_C90form (fun n ↦ -2 * p n) ∧
    n75_b2_C90form (fun n ↦ 2 * V4 n) ∧ n75_b2_C90form (fun n ↦ -V3 n) ∧
    ∀ n : ℕ, 1 ≤ n → |n75_b2_br n - (1 + n75_b2_kappa / √(n : ℝ)) *
      Real.cos (√(Vcl * n) + π / 4 - n75_b2_kappa / √(n : ℝ))| ≤ 3 * n75_b2_kappa ^ 2 / n := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    n77_a_C90 V1 p V3 (fun n ↦ -p n) hp hv hT (fun _ ↦ rfl) hFMRS
  refine ⟨h1, h2, n77_ss_C90form_congr (fun n hn ↦ ?_) h3, h4, h5⟩
  simp only [n77_ss_coeffV4 hp hV4 hn]

end MockTheta.N77
