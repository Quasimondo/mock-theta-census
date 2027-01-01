module

public import QSeries.Analytic.RogersFineZero
import Mathlib.Tactic

/-!
# The Rogers–Fine identity in the limit `α → ∞`, analytic, for all `‖Q‖ < 1`

For `‖Q‖ < 1`, any `c ∈ ℂ` and `β ∉ Q^{−ℕ}` (all `(β; Q)_n ≠ 0`):

  `Σ_n (−c)ⁿQ^{n(n−1)/2}/(β; Q)_n
      = Σ_n (−c)ⁿQ^{3n(n−1)/2}·∏_{k<n}(β − cQ^{k+1})·(1 − cQ^{2n})/(β; Q)_n`   (`hasSum_rfInf`).

With `∏_{k<n}(β − cQ^{k+1}) = βⁿ(cQ/β; Q)_n` this is the `α → ∞`, `ατ = c` limit of the
Rogers–Fine identity. Proof as in `QSeries.Analytic.RogersFineZero`: the one-step equation
`G(β, c) = 1 − c − c(β − cQ)/(1 − β)·G(βQ, cQ²)` (`one_step`, a telescoping sum), iterated `N`
times (`iterate`), with remainder `P_N G(βQ^N, cQ^{2N}) → 0` (`P_N` decays like `Q^{3N²/2}`).
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace QSeries.Analytic.RogersFineInf

open QSeries.Analytic.RogersFineZero

/-- `G(β, c) = Σ_n (−c)ⁿQ^{n(n−1)/2}/(β; Q)_n`. -/
def Gs (Q β c : ℂ) : ℂ := ∑' n : ℕ, (-c) ^ n * Q ^ n.choose 2 / (β; Q)_n

/-- `∏_{k<n}(β − cQ^{k+1})` `= βⁿ(cQ/β; Q)_n`. -/
def Bp (Q β c : ℂ) (n : ℕ) : ℂ := ∏ k ∈ range n, (β - c * Q ^ (k + 1))

/-- The terms `(−c)ⁿQ^{3n(n−1)/2}∏_{k<n}(β − cQ^{k+1})(1 − cQ^{2n})/(β; Q)_n`. -/
def R (Q β c : ℂ) (n : ℕ) : ℂ :=
  (-c) ^ n * Q ^ (3 * n.choose 2) * Bp Q β c n * (1 - c * Q ^ (2 * n)) / (β; Q)_n

/-- The remainder factor `P_N = (−c)^N Q^{3N(N−1)/2}∏_{k<N}(β − cQ^{k+1})/(β; Q)_N`. -/
def P (Q β c : ℂ) (N : ℕ) : ℂ := (-c) ^ N * Q ^ (3 * N.choose 2) * Bp Q β c N / (β; Q)_N

lemma choose_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  simp [Nat.choose_succ_succ', Nat.add_comm]

/-- `Σ xⁿ r^{n(n−1)/2}` converges for `0 ≤ r < 1` (ratio test). -/
lemma summable_pow_choose {x r : ℝ} (hx : 0 ≤ x) (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable fun n : ℕ ↦ x ^ n * r ^ n.choose 2 := by
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul x).eventually
    (gt_mem_nhds (show x * 0 < 1 / 2 by norm_num)) |>.exists_forall_of_atTop
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop K] with n hn
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), choose_succ,
    pow_succ, pow_add]
  have := hK n hn
  calc x ^ n * x * (r ^ n.choose 2 * r ^ n) = (x * r ^ n) * (x ^ n * r ^ n.choose 2) := by ring
    _ ≤ 1 / 2 * (x ^ n * r ^ n.choose 2) := by gcongr

lemma norm_Bp_le (Q β c : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) : ‖Bp Q β c n‖ ≤ (‖β‖ + ‖c‖) ^ n := by
  rw [Bp, norm_prod]
  calc ∏ k ∈ range n, ‖β - c * Q ^ (k + 1)‖ ≤ ∏ _k ∈ range n, (‖β‖ + ‖c‖) := by
        gcongr with k _
        refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)
    _ = _ := by rw [prod_const, card_range]

lemma summable_G_terms {Q β c : ℂ} (hQ : ‖Q‖ < 1) (hβ : ∀ n, (β; Q)_n ≠ 0) :
    Summable fun n ↦ (-c) ^ n * Q ^ n.choose 2 / (β; Q)_n := by
  obtain ⟨C, hC⟩ := inv_bdd hQ hβ
  refine Summable.of_norm_bounded
    ((summable_pow_choose (norm_nonneg c) (norm_nonneg Q) hQ).mul_left C) fun n ↦ ?_
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC n) (by positivity)

/-- The one-step equation `G(β, c) = 1 − c − c(β − cQ)/(1 − β)·G(βQ, cQ²)`. -/
lemma one_step {Q β c : ℂ} (hQ : ‖Q‖ < 1) (hβ : ∀ n, (β; Q)_n ≠ 0) :
    Gs Q β c = 1 - c + (-c) * (β - c * Q) / (1 - β) * Gs Q (β * Q) (c * Q ^ 2) := by
  have hβ1 : (1 : ℂ) - β ≠ 0 := by have := hβ 1; rwa [qPochhammer_one] at this
  have hβQ : ∀ n, (β * Q; Q)_n ≠ 0 := fun n ↦ by
    have := poch_shift_ne hβ 1 n; rwa [pow_one] at this
  have hs := summable_G_terms (c := c) hQ hβ
  have hs2 := summable_G_terms (c := c * Q ^ 2) hQ hβQ
  set u : ℕ → ℂ := fun n ↦ (-c) ^ (n + 1) * Q ^ (n + 1).choose 2 / (β; Q)_n with hu
  have hus : Summable u := by
    obtain ⟨C, hC⟩ := inv_bdd hQ hβ
    have h0 := (summable_pow_choose (norm_nonneg c) (norm_nonneg Q) hQ).mul_left C
    have h1 := (summable_nat_add_iff 1).mpr h0
    refine Summable.of_norm_bounded (h1.mul_left 1) fun n ↦ ?_
    rw [hu]
    simp only
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, one_mul]
    calc ‖c‖ ^ (n + 1) * ‖Q‖ ^ (n + 1).choose 2 * ‖((β; Q)_n)⁻¹‖
        ≤ ‖c‖ ^ (n + 1) * ‖Q‖ ^ (n + 1).choose 2 * C := by gcongr; exact hC n
      _ = _ := by ring
  -- telescoping: `Σ (u_n − u_{n+1}) = u_0`
  have htel : HasSum (fun n ↦ u n - u (n + 1)) (u 0) := by
    have ha := (hasSum_nat_add_iff' 1).mpr hus.hasSum
    simp only [sum_range_one] at ha
    have := hus.hasSum.sub ha
    simpa using this
  set K : ℂ := (-c) * (β - c * Q) / (1 - β) with hK
  have hterm : ∀ n, (-c) ^ (n + 1) * Q ^ (n + 1).choose 2 / (β; Q)_(n + 1) =
      (u n - u (n + 1)) + K * ((-(c * Q ^ 2)) ^ n * Q ^ n.choose 2 / (β * Q; Q)_n) := by
    intro n
    have e1 : (β; Q)_(n + 1) = (β; Q)_n * (1 - β * Q ^ n) := qPochhammer_succ'
    have e2 : (β; Q)_(n + 1) = (1 - β) * (β * Q; Q)_n := qPochhammer_succ
    have hn := hβ n
    have hn1 := hβ (n + 1)
    rw [e1] at hn1
    have hf : (1 : ℂ) - β * Q ^ n ≠ 0 := right_ne_zero_of_mul hn1
    have e3 : (β * Q; Q)_n = (β; Q)_n * (1 - β * Q ^ n) / (1 - β) := by
      rw [← e1, e2]; field_simp
    rw [hu, hK]
    simp only
    rw [e1, e3, show (n + 1 + 1).choose 2 = n.choose 2 + n + (n + 1) by
      rw [choose_succ, choose_succ], choose_succ]
    field_simp
    ring
  have h3 := htel.add (hs2.hasSum.mul_left K)
  rw [← funext hterm] at h3
  have h4 := (hasSum_nat_add_iff' 1).mpr hs.hasSum
  simp only [sum_range_one] at h4
  have h0 : (-c) ^ 0 * Q ^ (0 : ℕ).choose 2 / (β; Q)_0 = 1 := by simp
  rw [h0] at h4
  have := h4.unique h3
  have hu0 : u 0 = -c := by simp [hu]
  rw [hu0, hK] at this
  rw [Gs, Gs]
  linear_combination this

lemma iterate {Q β c : ℂ} (hQ : ‖Q‖ < 1) (hβ : ∀ n, (β; Q)_n ≠ 0) (N : ℕ) :
    Gs Q β c = ∑ n ∈ range N, R Q β c n + P Q β c N * Gs Q (β * Q ^ N) (c * Q ^ (2 * N)) := by
  induction N with
  | zero => simp [P, Bp]
  | succ N ih =>
    have hst := one_step (c := c * Q ^ (2 * N)) hQ (poch_shift_ne hβ N)
    rw [show β * Q ^ N * Q = β * Q ^ (N + 1) by ring,
      show c * Q ^ (2 * N) * Q ^ 2 = c * Q ^ (2 * (N + 1)) by ring] at hst
    have hβ1 : (1 : ℂ) - β * Q ^ N ≠ 0 := by
      have := hβ (N + 1); rw [qPochhammer_succ'] at this
      exact right_ne_zero_of_mul this
    have hβN := hβ N
    rw [ih, sum_range_succ, hst]
    generalize ∑ n ∈ range N, R Q β c n = S
    generalize Gs Q (β * Q ^ (N + 1)) (c * Q ^ (2 * (N + 1))) = G
    simp only [R, P, Bp, prod_range_succ, qPochhammer_succ', choose_succ]
    field_simp
    ring

/-- **The Rogers–Fine identity as `α → ∞`**: for `‖Q‖ < 1`, `β ∉ Q^{−ℕ}` and any `c`,
`Σ (−c)ⁿQ^{n(n−1)/2}/(β; Q)_n = Σ (−c)ⁿQ^{3n(n−1)/2}∏_{k<n}(β − cQ^{k+1})(1 − cQ^{2n})/(β; Q)_n`. -/
theorem hasSum_rfInf {Q β c : ℂ} (hQ : ‖Q‖ < 1) (hβ : ∀ n, (β; Q)_n ≠ 0) :
    HasSum (R Q β c) (Gs Q β c) := by
  obtain ⟨C, hC⟩ := inv_bdd hQ hβ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set x : ℝ := ‖c‖ * (‖β‖ + ‖c‖) with hx
  have hx0 : 0 ≤ x := by positivity
  have hQ3 : ‖Q‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg _) hQ (by norm_num)
  have hsx := summable_pow_choose hx0 (by positivity : (0 : ℝ) ≤ ‖Q‖ ^ 3) hQ3
  have hbd : ∀ n, ‖c‖ ^ n * ‖Q‖ ^ (3 * n.choose 2) * ‖Bp Q β c n‖ ≤
      x ^ n * (‖Q‖ ^ 3) ^ n.choose 2 := by
    intro n
    rw [hx, mul_pow, ← pow_mul]
    calc ‖c‖ ^ n * ‖Q‖ ^ (3 * n.choose 2) * ‖Bp Q β c n‖
        ≤ ‖c‖ ^ n * ‖Q‖ ^ (3 * n.choose 2) * (‖β‖ + ‖c‖) ^ n := by
          gcongr; exact norm_Bp_le Q β c hQ n
      _ = _ := by ring
  -- bound on `R`
  have hR : ∀ n, ‖R Q β c n‖ ≤ C * (1 + ‖c‖) * (x ^ n * (‖Q‖ ^ 3) ^ n.choose 2) := by
    intro n
    have h1 : ‖1 - c * Q ^ (2 * n)‖ ≤ 1 + ‖c‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_pow]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)
    rw [R, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg]
    calc ‖c‖ ^ n * ‖Q‖ ^ (3 * n.choose 2) * ‖Bp Q β c n‖ * ‖1 - c * Q ^ (2 * n)‖ *
          ‖((β; Q)_n)⁻¹‖ ≤ (x ^ n * (‖Q‖ ^ 3) ^ n.choose 2) * (1 + ‖c‖) * C :=
          mul_le_mul (mul_le_mul (hbd n) h1 (norm_nonneg _) (by positivity)) (hC n)
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hRs : Summable (R Q β c) := Summable.of_norm_bounded (hsx.mul_left _) hR
  -- the remainder tends to `0`
  set E := Real.exp (‖β‖ / (1 - ‖Q‖)) with hE
  set S0 := ∑' n : ℕ, ‖c‖ ^ n * ‖Q‖ ^ n.choose 2 with hS0
  have hs0 := summable_pow_choose (norm_nonneg c) (norm_nonneg Q) hQ
  have hG : ∀ N, ‖Gs Q (β * Q ^ N) (c * Q ^ (2 * N))‖ ≤ C * E * S0 := by
    intro N
    have hb : ∀ n, ‖((β * Q ^ N; Q)_n)⁻¹‖ ≤ C * E := by
      intro n
      have hsplit : (β; Q)_(N + n) = (β; Q)_N * (β * Q ^ N; Q)_n := qPochhammer_add' _ _
      have hX : (β * Q ^ N; Q)_n = (β; Q)_(N + n) / (β; Q)_N := by
        rw [hsplit]; field_simp [hβ N]
      rw [hX, inv_div, norm_div, div_eq_inv_mul, ← norm_inv]
      exact mul_le_mul (hC _) (QSeries.Analytic.BaileyAvg.norm_poch_le hQ N) (norm_nonneg _) hC0
    have hcN : ‖c * Q ^ (2 * N)‖ ≤ ‖c‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)
    calc ‖Gs Q (β * Q ^ N) (c * Q ^ (2 * N))‖
        ≤ ∑' n, C * E * (‖c‖ ^ n * ‖Q‖ ^ n.choose 2) := by
          refine tsum_of_norm_bounded (hs0.mul_left _).hasSum fun n ↦ ?_
          rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg]
          calc ‖c * Q ^ (2 * N)‖ ^ n * ‖Q‖ ^ n.choose 2 * ‖((β * Q ^ N; Q)_n)⁻¹‖
              ≤ ‖c‖ ^ n * ‖Q‖ ^ n.choose 2 * (C * E) := by
                gcongr
                exact hb n
            _ = _ := by ring
      _ = C * E * S0 := by rw [tsum_mul_left]
  have hP : ∀ N, ‖P Q β c N * Gs Q (β * Q ^ N) (c * Q ^ (2 * N))‖ ≤
      C * (C * E * S0) * (x ^ N * (‖Q‖ ^ 3) ^ N.choose 2) := by
    intro N
    rw [norm_mul]
    have hPN : ‖P Q β c N‖ ≤ C * (x ^ N * (‖Q‖ ^ 3) ^ N.choose 2) := by
      rw [P, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg]
      calc ‖c‖ ^ N * ‖Q‖ ^ (3 * N.choose 2) * ‖Bp Q β c N‖ * ‖((β; Q)_N)⁻¹‖
          ≤ (x ^ N * (‖Q‖ ^ 3) ^ N.choose 2) * C :=
            mul_le_mul (hbd N) (hC N) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    calc ‖P Q β c N‖ * ‖Gs Q (β * Q ^ N) (c * Q ^ (2 * N))‖
        ≤ (C * (x ^ N * (‖Q‖ ^ 3) ^ N.choose 2)) * (C * E * S0) :=
          mul_le_mul hPN (hG N) (norm_nonneg _) ((norm_nonneg _).trans hPN)
      _ = _ := by ring
  have hlim : Tendsto (fun N ↦ P Q β c N * Gs Q (β * Q ^ N) (c * Q ^ (2 * N))) atTop (𝓝 0) := by
    refine squeeze_zero_norm hP ?_
    simpa using hsx.tendsto_atTop_zero.const_mul (C * (C * E * S0))
  have hpart : Tendsto (fun N ↦ ∑ n ∈ range N, R Q β c n) atTop (𝓝 (Gs Q β c)) := by
    have : (fun N ↦ ∑ n ∈ range N, R Q β c n) =
        fun N ↦ Gs Q β c - P Q β c N * Gs Q (β * Q ^ N) (c * Q ^ (2 * N)) := by
      funext N; rw [iterate hQ hβ N]; ring
    rw [this]
    simpa using (tendsto_const_nhds (x := Gs Q β c)).sub hlim
  have h := hRs.hasSum
  rwa [tendsto_nhds_unique h.tendsto_sum_nat hpart] at h

end QSeries.Analytic.RogersFineInf
