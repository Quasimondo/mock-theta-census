module

public import MockTheta.N62SDefs
public import QSeries.Analytic.GevreyTail
public import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic

/-!
# v17 Theorem 4, items (I)–(III): the factorial bound from the residue sums

Notation of `docs/addendum-v17.md` §3–§4: `c = 0.3`, `λ = n43_lam`, `c₁ = 1/25`,
`ν = ln 2 − L·c₁`, `N = ⌊c₁/|t|⌋`, `τ_{n,k} = [tᵏ]τₙ`, `ãₖ = Σ_{n≥0} (−1)ⁿ·τ_{n,k}`.

* `n62_s_lam_le`: `λ ≤ 6/7` (numerically `λ = 0.7904`); `n62_s_nu_ge`, `n62_s_nu_le`:
  `1/5 ≤ ν ≤ 1` (numerically `ν = 0.5444`);
* the abstract core, for any family `τₙ` with coefficients `cf n k` such that `τₙ(t) = Σₖ cf n k·tᵏ`
  for `n|t| < c` and `|cf n k| ≤ M·λⁿ·(n/c)ᵏ` (`0 ≤ λ ≤ 6/7`): `n62_s_core_summable`,
  `n62_s_core_bound` (`|Σₙ(−1)ⁿ cf n k| ≤ (M/(1 − λ))·k!·(1/(c(1 − λ)))ᵏ`) and `n62_s_core_fact`
  (items (I), (II), (III) of the proof of Theorem 4);
* `n62_s_tau_hasSum`, `n62_s_tau0_hasSum`, `n62_s_tk_le`, `n62_s_tk0_le`: the hypotheses of the
  core for `τₙ` and `τ⁰ₙ` (from Lemma T, `N43.n43_lemmaT`; `n = 0` separately, `τ₀ = τ⁰₀ = ½`);
* `n62_s_summable`, `n62_s_summable0`: `Σₙ (−1)ⁿ·τ_{n,k}` converges absolutely (both versions);
* `n62_s_a_bound`, `n62_s_a0_bound`: `|ãₖ| ≤ A₀·k!·B₀ᵏ`, `A₀ = e^{c}/(2(1 − λ))`,
  `B₀ = 1/(c(1 − λ))`;
* `n62_s_fact`, `n62_s_fact0`: if `|F − Σ_{n<N}(−1)ⁿτₙ(t)| ≤ C₂·e^{−νN}` then
  `|F − Σ_{k<K} ãₖtᵏ| ≤ A·K!·(240·|t|)ᴷ` for all `K`, `0 < |t| ≤ 0.01`, with `A` depending
  only on `C₂` (`A = e·C₂ + 16·e^{c}/2`).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real Nat

noncomputable section

namespace MockTheta.N62

open MockTheta.N43 QSeries.Analytic

/-! ### Numerical constants -/

/-- `λ = e^{0.3}/(1 + e^{−0.3}·cos 0.3) ≤ 6/7`. -/
theorem n62_s_lam_le : n43_lam ≤ 6 / 7 := by
  have h1 : (7 / 10 : ℝ) ≤ Real.exp (-(3 / 10)) := by
    have := Real.add_one_le_exp (-(3 / 10)); linarith
  have h2 : (1 : ℝ) - (3 / 10) ^ 2 / 2 ≤ Real.cos (3 / 10) := Real.one_sub_sq_div_two_le_cos
  have h3 : Real.exp (3 / 10) * Real.exp (-(3 / 10)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have h4 := Real.exp_pos (3 / 10)
  have h5 : Real.exp (3 / 10) ≤ 10 / 7 := by nlinarith
  have hmc := n43_mc_pos
  unfold n43_lam
  rw [div_le_iff₀ (by linarith)]
  unfold n43_mc
  nlinarith

theorem n62_s_lam_nonneg : 0 ≤ n43_lam := by
  unfold n43_lam; have := n43_mc_pos; positivity

/-- `ν ≥ 1/5`. -/
theorem n62_s_nu_ge : 1 / 5 ≤ n62_s_nu := by
  have hs : (15 / 32 : ℝ) ≤ Real.sin (1 / 2) := by
    have := Real.sin_gt_sub_cube (x := 1 / 2) (by norm_num); linarith
  have he : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    have := Real.add_one_le_exp (-(1 / 2)); linarith
  have hc : (1 / 10 : ℝ) ≤ n43_c3 := by
    unfold n43_c3; nlinarith
  have hL : n43_L ≤ 12 := by
    unfold n43_L
    have : 1 / n43_c3 ≤ 10 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have := Real.log_two_gt_d9
  unfold n62_s_nu
  linarith

/-- `ν ≤ 1`. -/
theorem n62_s_nu_le : n62_s_nu ≤ 1 := by
  have hL : 0 ≤ n43_L := by unfold n43_L; have := n43_c3_pos; positivity
  have := Real.log_two_lt_d9
  unfold n62_s_nu
  linarith

/-! ### The abstract core -/

section core

variable {τ : ℕ → ℂ → ℂ} {cf : ℕ → ℕ → ℂ} {M lam : ℝ}

lemma n62_s_core_term (hcf : ∀ n k, ‖cf n k‖ ≤ M * lam ^ n * (n / (3 / 10)) ^ k) (n k : ℕ) :
    ‖(-1) ^ n * cf n k‖ ≤ M * (10 / 3) ^ k * ((n : ℝ) ^ k * lam ^ n) := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine (hcf n k).trans (le_of_eq ?_)
  ring

/-- `Σₙ (−1)ⁿ·cf n k` converges absolutely. -/
theorem n62_s_core_summable (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hcf : ∀ n k, ‖cf n k‖ ≤ M * lam ^ n * (n / (3 / 10)) ^ k) (k : ℕ) :
    Summable fun n ↦ ‖(-1) ^ n * cf n k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (n62_s_core_term hcf · k)
    ((summable_natCast_pow_mul_geometric k hl0 hl1).mul_left _)

/-- `|Σₙ (−1)ⁿ·cf n k| ≤ (M/(1 − λ))·k!·(1/(c(1 − λ)))ᵏ`. -/
theorem n62_s_core_bound (hM : 0 ≤ M) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hcf : ∀ n k, ‖cf n k‖ ≤ M * lam ^ n * (n / (3 / 10)) ^ k) (k : ℕ) :
    ‖∑' n, (-1) ^ n * cf n k‖ ≤ M / (1 - lam) * k ! * (1 / (3 / 10 * (1 - lam))) ^ k := by
  have hS := summable_natCast_pow_mul_geometric k hl0 hl1
  have h1l : 0 < 1 - lam := by linarith
  calc ‖∑' n, (-1) ^ n * cf n k‖ ≤ ∑' n : ℕ, M * (10 / 3) ^ k * ((n : ℝ) ^ k * lam ^ n) :=
        tsum_of_norm_bounded (hS.mul_left _).hasSum (n62_s_core_term hcf · k)
    _ = M * (10 / 3) ^ k * ∑' n : ℕ, (n : ℝ) ^ k * lam ^ n := tsum_mul_left
    _ ≤ M * (10 / 3) ^ k * (k ! / (1 - lam) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left (tsum_natCast_pow_mul_geometric_le k hl0 hl1) (by positivity)
    _ = _ := by
        rw [one_div, mul_inv, show ((3 : ℝ) / 10)⁻¹ = 10 / 3 by norm_num, mul_pow, inv_pow,
          pow_succ]
        field_simp

/-- **Items (I)–(III) of the proof of v17 Theorem 4**, for an abstract family. -/
theorem n62_s_core_fact (hM : 0 ≤ M) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 6 / 7)
    (hsum : ∀ (n : ℕ) (t : ℂ), (n : ℝ) * ‖t‖ < 3 / 10 → HasSum (fun k ↦ cf n k * t ^ k) (τ n t))
    (hcf : ∀ n k, ‖cf n k‖ ≤ M * lam ^ n * (n / (3 / 10)) ^ k)
    (C₂ : ℝ) (hC₂ : 0 ≤ C₂) (t F : ℂ) (ht0 : t ≠ 0) (ht1 : ‖t‖ ≤ 1 / 100)
    (hF : ‖F - ∑ n ∈ Finset.range ⌊1 / 25 / ‖t‖⌋₊, (-1) ^ n * τ n t‖ ≤
      C₂ * Real.exp (-(n62_s_nu * ⌊1 / 25 / ‖t‖⌋₊))) (K : ℕ) :
    ‖F - ∑ k ∈ Finset.range K, (∑' n, (-1) ^ n * cf n k) * t ^ k‖ ≤
      (C₂ * Real.exp 1 + 16 * M) * K ! * (240 * ‖t‖) ^ K := by
  set x := ‖t‖ with hx
  have hx0 : 0 < x := norm_pos_iff.2 ht0
  set N := ⌊1 / 25 / x⌋₊ with hNdef
  have hN1 : (N : ℝ) * x ≤ 1 / 25 := by
    have := Nat.floor_le (a := 1 / 25 / x) (by positivity)
    rw [← hNdef, le_div_iff₀ hx0] at this; exact this
  have hN2 : 3 / 100 ≤ (N : ℝ) * x := by
    have := Nat.lt_floor_add_one (1 / 25 / x)
    rw [← hNdef, div_lt_iff₀ hx0] at this; nlinarith
  have hl1' : lam < 1 := by linarith
  have h1l : 1 / 7 ≤ 1 - lam := by linarith
  have h1l0 : 0 < 1 - lam := by linarith
  have hS := summable_natCast_pow_mul_geometric K hl0 hl1'
  have hSum := tsum_natCast_pow_mul_geometric_le K hl0 hl1'
  have hK : (0 : ℝ) < K ! := by exact_mod_cast K.factorial_pos
  -- the common factor `K!/(1 − λ)^{K+1}` against `K!(240x)^K`
  have hcomm : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 240 * (1 - lam) →
      (ρ * x) ^ K * (K ! / (1 - lam) ^ (K + 1)) ≤ 7 * (K ! * (240 * x) ^ K) := by
    intro ρ hρ0 hρ
    have e : (ρ * x) ^ K * (K ! / (1 - lam) ^ (K + 1)) =
        1 / (1 - lam) * (K ! * (ρ / (1 - lam) * x) ^ K) := by
      rw [show ρ / (1 - lam) * x = ρ * x * (1 - lam)⁻¹ by ring, mul_pow (ρ * x), inv_pow,
        pow_succ]
      field_simp
    rw [e]
    have h7 : 1 / (1 - lam) ≤ 7 := by rw [div_le_iff₀ h1l0]; linarith
    have hp : (ρ / (1 - lam) * x) ^ K ≤ (240 * x) ^ K := by
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hx0.le) K
      rw [div_le_iff₀ h1l0]; exact hρ
    exact mul_le_mul h7 (mul_le_mul_of_nonneg_left hp hK.le) (by positivity) (by norm_num)
  -- the decomposition
  set P : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.range K, cf n k * t ^ k with hP
  set g : ℕ → ℂ := fun n ↦ (-1) ^ n * P n with hg
  have hsk : ∀ k, Summable fun n ↦ (-1) ^ n * cf n k * t ^ k := fun k ↦
    ((n62_s_core_summable hl0 hl1' hcf k).of_norm).mul_right _
  have hgs : Summable g := by
    have : g = fun n ↦ ∑ k ∈ Finset.range K, (-1) ^ n * cf n k * t ^ k := by
      funext n; simp only [hg, hP, Finset.mul_sum, mul_assoc]
    rw [this]; exact summable_sum fun k _ ↦ hsk k
  have hA : ∑ k ∈ Finset.range K, (∑' n, (-1) ^ n * cf n k) * t ^ k = ∑' n, g n := by
    simp_rw [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun k _ ↦ hsk k]
    refine tsum_congr fun n ↦ ?_
    simp only [hg, hP, Finset.mul_sum, mul_assoc]
  rw [hA, ← hgs.sum_add_tsum_nat_add N]
  have hdec : F - (∑ n ∈ Finset.range N, g n + ∑' n, g (n + N)) =
      (F - ∑ n ∈ Finset.range N, (-1) ^ n * τ n t) +
        ∑ n ∈ Finset.range N, (-1) ^ n * (τ n t - P n) - ∑' n, g (n + N) := by
    simp only [hg, mul_sub, Finset.sum_sub_distrib]; ring
  rw [hdec]
  -- (I)
  have hI : ‖F - ∑ n ∈ Finset.range N, (-1) ^ n * τ n t‖ ≤
      C₂ * Real.exp 1 * (K ! * (240 * x) ^ K) := by
    refine hF.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₂
    have hν0 := n62_s_nu_ge
    have hν1 := n62_s_nu_le
    have hN3 : 1 / 25 / x - 1 ≤ N := by
      have := Nat.lt_floor_add_one (1 / 25 / x); rw [← hNdef] at this; linarith
    have e1 : Real.exp (-(n62_s_nu * N)) ≤
        Real.exp n62_s_nu * Real.exp (-(n62_s_nu / 25 / x)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : n62_s_nu * (1 / 25 / x - 1) ≤ n62_s_nu * N :=
        mul_le_mul_of_nonneg_left hN3 (by linarith)
      have e : n62_s_nu / 25 / x = n62_s_nu * (1 / 25 / x) := by ring
      rw [e]; linarith
    have e2 := exp_neg_div_le_factorial_mul_pow (a := n62_s_nu / 25) (by linarith) hx0 K
    have e3 : (x / (n62_s_nu / 25)) ^ K ≤ (240 * x) ^ K := by
      refine pow_le_pow_left₀ (by positivity) ?_ K
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc Real.exp (-(n62_s_nu * N)) ≤ Real.exp n62_s_nu * Real.exp (-(n62_s_nu / 25 / x)) := e1
      _ ≤ Real.exp 1 * (K ! * (240 * x) ^ K) := by
        refine mul_le_mul (Real.exp_le_exp.2 hν1) (e2.trans ?_) (Real.exp_pos _).le
          (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left e3 hK.le
  -- (II)
  have hII : ‖∑ n ∈ Finset.range N, (-1) ^ n * (τ n t - P n)‖ ≤
      15 / 13 * M * 7 * (K ! * (240 * x) ^ K) := by
    have hn : ∀ n ∈ Finset.range N, ‖(-1) ^ n * (τ n t - P n)‖ ≤
        15 / 13 * M * ((10 / 3 * x) ^ K * ((n : ℝ) ^ K * lam ^ n)) := by
      intro n hn
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hn).le
      have hnx : (n : ℝ) * x ≤ 1 / 25 := (mul_le_mul_of_nonneg_right hnN hx0.le).trans hN1
      set r := (n : ℝ) * x / (3 / 10) with hr
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r ≤ 2 / 15 := by rw [hr, div_le_iff₀ (by norm_num)]; linarith
      have h := norm_sub_sum_range_le_of_geom (hsum n t (by linarith)) hr0 (by linarith)
        (C := M * lam ^ n) (fun k ↦ by
          rw [norm_mul, norm_pow, ← hx, hr,
            show (n : ℝ) * x / (3 / 10) = n / (3 / 10) * x by ring, mul_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hcf n k) (by positivity)) K
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine h.trans ?_
      have hML : 0 ≤ M * lam ^ n * r ^ K := by positivity
      have e : M * lam ^ n * r ^ K / (1 - r) ≤ 15 / 13 * (M * lam ^ n * r ^ K) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      refine e.trans (le_of_eq ?_)
      rw [hr]
      ring
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hn).trans ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hfin : ∑ n ∈ Finset.range N, (n : ℝ) ^ K * lam ^ n ≤ K ! / (1 - lam) ^ (K + 1) :=
      (hS.sum_le_tsum _ fun n _ ↦ by positivity).trans hSum
    have := hcomm (10 / 3) (by norm_num) (by linarith)
    calc 15 / 13 * M * ((10 / 3 * x) ^ K * ∑ n ∈ Finset.range N, (n : ℝ) ^ K * lam ^ n)
        ≤ 15 / 13 * M * ((10 / 3 * x) ^ K * (K ! / (1 - lam) ^ (K + 1))) := by
          gcongr
      _ ≤ 15 / 13 * M * (7 * (K ! * (240 * x) ^ K)) := by gcongr
      _ = _ := by ring
  -- (III)
  have hIII : ‖∑' n, g (n + N)‖ ≤ 10 / 9 * M * 7 * (K ! * (240 * x) ^ K) := by
    set h : ℕ → ℝ := fun n ↦ 10 / 9 * M * ((100 / 3 * x) ^ K * ((n : ℝ) ^ K * lam ^ n)) with hh
    have hhs : Summable h := (hS.mul_left _).mul_left _
    have hh0 : ∀ n, 0 ≤ h n := fun n ↦ by positivity
    have hgn : ∀ n, ‖g (n + N)‖ ≤ h (n + N) := by
      intro n
      set m := n + N
      have hmN : (N : ℝ) ≤ m := by simp [m]
      have hu : 1 / 10 ≤ (m : ℝ) * x / (3 / 10) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      have hb : ‖P m‖ ≤ M * lam ^ m * ∑ k ∈ Finset.range K, ((m : ℝ) * x / (3 / 10)) ^ k := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, norm_pow, ← hx]
        refine (mul_le_mul_of_nonneg_right (hcf m k) (by positivity)).trans (le_of_eq ?_)
        ring
      have hs := sum_range_pow_le_of_le (by norm_num) (by norm_num) hu K
      rw [hg]
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine hb.trans ?_
      have hML : 0 ≤ M * lam ^ m := by positivity
      refine (mul_le_mul_of_nonneg_left hs hML).trans (le_of_eq ?_)
      simp only [hh]
      ring
    have hhN : Summable fun n ↦ h (n + N) := (summable_nat_add_iff N).2 hhs
    refine (tsum_of_norm_bounded hhN.hasSum hgn).trans ?_
    have hle : ∑' n, h (n + N) ≤ ∑' n, h n := by
      rw [← hhs.sum_add_tsum_nat_add N]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ ↦ hh0 n)
    refine hle.trans ?_
    simp only [hh]
    rw [tsum_mul_left, tsum_mul_left]
    have := hcomm (100 / 3) (by norm_num) (by linarith)
    calc 10 / 9 * M * ((100 / 3 * x) ^ K * ∑' n : ℕ, (n : ℝ) ^ K * lam ^ n)
        ≤ 10 / 9 * M * ((100 / 3 * x) ^ K * (K ! / (1 - lam) ^ (K + 1))) := by
          gcongr
      _ ≤ 10 / 9 * M * (7 * (K ! * (240 * x) ^ K)) := by gcongr
      _ = _ := by ring
  have hfin : C₂ * Real.exp 1 * (K ! * (240 * x) ^ K) + 15 / 13 * M * 7 * (K ! * (240 * x) ^ K)
      + 10 / 9 * M * 7 * (K ! * (240 * x) ^ K) ≤
      (C₂ * Real.exp 1 + 16 * M) * K ! * (240 * x) ^ K := by
    have : 0 ≤ M * (K ! * (240 * x) ^ K) := by positivity
    nlinarith
  refine le_trans ?_ hfin
  refine (norm_sub_le _ _).trans ?_
  gcongr
  exact (norm_add_le _ _).trans (add_le_add hI hII)

end core

/-! ### The hypotheses for `τₙ` and `τ⁰ₙ` -/

lemma n62_s_hasSum_of_diff {f : ℂ → ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f (ball 0 R)) {t : ℂ}
    (ht : ‖t‖ < R) : HasSum (fun k ↦ iteratedDeriv k f 0 / k ! * t ^ k) (f t) := by
  have h := Complex.hasSum_taylorSeries_on_ball hf (by rwa [mem_ball_zero_iff])
  simp only [sub_zero, smul_eq_mul] at h
  convert h using 2 with k
  ring

lemma n62_s_tau_zero : n43_tau 0 = fun _ ↦ 1 / 2 := by
  funext t; simp [n43_tau, n43_poch]

lemma n62_s_tau0_zero : n43_tau0 0 = fun _ ↦ 1 / 2 := by
  funext t; simp [n43_tau0, n43_poch]

lemma n62_s_ball_of_lt {n : ℕ} (hn : 1 ≤ n) {t : ℂ} (ht : n * ‖t‖ < 3 / 10) : ‖t‖ < π / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn0]; linarith [Real.pi_gt_three]

/-- `τₙ(t) = Σₖ τ_{n,k}·tᵏ` for `n|t| < c`. -/
theorem n62_s_tau_hasSum (n : ℕ) (t : ℂ) (ht : n * ‖t‖ < 3 / 10) :
    HasSum (fun k ↦ n62_s_tk n k * t ^ k) (n43_tau n t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold n62_s_tk; rw [n62_s_tau_zero]
    exact n62_s_hasSum_of_diff (R := ‖t‖ + 1) (differentiableOn_const _) (by linarith)
  · exact n62_s_hasSum_of_diff (n43_lemmaT hn).1.1 (n62_s_ball_of_lt hn ht)

/-- `τ⁰ₙ(t) = Σₖ [tᵏ]τ⁰ₙ·tᵏ` for `n|t| < c`. -/
theorem n62_s_tau0_hasSum (n : ℕ) (t : ℂ) (ht : n * ‖t‖ < 3 / 10) :
    HasSum (fun k ↦ n62_s_tk0 n k * t ^ k) (n43_tau0 n t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold n62_s_tk0; rw [n62_s_tau0_zero]
    exact n62_s_hasSum_of_diff (R := ‖t‖ + 1) (differentiableOn_const _) (by linarith)
  · exact n62_s_hasSum_of_diff (n43_lemmaT hn).2.1 (n62_s_ball_of_lt hn ht)

lemma n62_s_const_coeff (k : ℕ) :
    ‖iteratedDeriv k (fun _ : ℂ ↦ (1 / 2 : ℂ)) 0 / k.factorial‖ ≤
      Real.exp (3 / 10) / 2 * n43_lam ^ 0 * ((0 : ℕ) / (3 / 10) : ℝ) ^ k := by
  rw [iteratedDeriv_const]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := Real.add_one_le_exp (3 / 10)
    norm_num; linarith
  · simp [hk.ne']

/-- Lemma T's coefficient bound, including `n = 0`. -/
theorem n62_s_tk_le (n k : ℕ) :
    ‖n62_s_tk n k‖ ≤ Real.exp (3 / 10) / 2 * n43_lam ^ n * (n / (3 / 10)) ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold n62_s_tk; rw [n62_s_tau_zero]; exact n62_s_const_coeff k
  · exact (n43_lemmaT hn).1.2.2 k

/-- Lemma T's coefficient bound for `τ⁰ₙ`, including `n = 0`. -/
theorem n62_s_tk0_le (n k : ℕ) :
    ‖n62_s_tk0 n k‖ ≤ Real.exp (3 / 10) / 2 * n43_lam ^ n * (n / (3 / 10)) ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold n62_s_tk0; rw [n62_s_tau0_zero]; exact n62_s_const_coeff k
  · exact (n43_lemmaT hn).2.2.2 k

/-! ### The results -/

lemma n62_s_lam_lt : n43_lam < 1 := by linarith [n62_s_lam_le]

lemma n62_s_M_nonneg : 0 ≤ Real.exp (3 / 10) / 2 := by positivity

/-- `Σₙ (−1)ⁿ·τ_{n,k}` converges absolutely. -/
theorem n62_s_summable (k : ℕ) : Summable fun n ↦ ‖(-1) ^ n * n62_s_tk n k‖ :=
  n62_s_core_summable n62_s_lam_nonneg n62_s_lam_lt n62_s_tk_le k

/-- `Σₙ (−1)ⁿ·[tᵏ]τ⁰ₙ` converges absolutely. -/
theorem n62_s_summable0 (k : ℕ) : Summable fun n ↦ ‖(-1) ^ n * n62_s_tk0 n k‖ :=
  n62_s_core_summable n62_s_lam_nonneg n62_s_lam_lt n62_s_tk0_le k

/-- `|ãₖ| ≤ A₀·k!·B₀ᵏ` with `A₀ = e^{c}/(2(1 − λ))`, `B₀ = 1/(c(1 − λ))`, `c = 0.3`. -/
theorem n62_s_a_bound (k : ℕ) :
    ‖n62_s_a k‖ ≤ Real.exp (3 / 10) / (2 * (1 - n43_lam)) * k ! *
      (1 / (3 / 10 * (1 - n43_lam))) ^ k := by
  rw [← div_div]
  exact n62_s_core_bound n62_s_M_nonneg n62_s_lam_nonneg n62_s_lam_lt n62_s_tk_le k

/-- `|ã⁰ₖ| ≤ A₀·k!·B₀ᵏ` with `A₀ = e^{c}/(2(1 − λ))`, `B₀ = 1/(c(1 − λ))`, `c = 0.3`. -/
theorem n62_s_a0_bound (k : ℕ) :
    ‖n62_s_a0 k‖ ≤ Real.exp (3 / 10) / (2 * (1 - n43_lam)) * k ! *
      (1 / (3 / 10 * (1 - n43_lam))) ^ k := by
  rw [← div_div]
  exact n62_s_core_bound n62_s_M_nonneg n62_s_lam_nonneg n62_s_lam_lt n62_s_tk0_le k

/-- **v17 Theorem 4, items (I)–(III)** (the `ψ₁*` version): if
`|F − Σ_{n<N}(−1)ⁿτₙ(t)| ≤ C₂·e^{−νN}` with `N = ⌊c₁/|t|⌋`, `c₁ = 1/25`, `0 < |t| ≤ 0.01`, then
`|F − Σ_{k<K} ãₖtᵏ| ≤ A·K!·(240·|t|)ᴷ` for every `K`; `A = e·C₂ + 8e^{0.3}` depends only on
`C₂`. -/
theorem n62_s_fact (C₂ : ℝ) (hC₂ : 0 ≤ C₂) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t F : ℂ, t ≠ 0 →
    ‖t‖ ≤ 1 / 100 →
    ‖F - ∑ n ∈ Finset.range ⌊1 / 25 / ‖t‖⌋₊, (-1) ^ n * n43_tau n t‖ ≤
      C₂ * Real.exp (-(n62_s_nu * ⌊1 / 25 / ‖t‖⌋₊)) →
    ∀ K : ℕ, ‖F - ∑ k ∈ Finset.range K, n62_s_a k * t ^ k‖ ≤ A * K ! * (240 * ‖t‖) ^ K :=
  ⟨C₂ * Real.exp 1 + 16 * (Real.exp (3 / 10) / 2), by positivity, fun t F ht0 ht1 hF K ↦
    n62_s_core_fact n62_s_M_nonneg n62_s_lam_nonneg n62_s_lam_le n62_s_tau_hasSum n62_s_tk_le
      C₂ hC₂ t F ht0 ht1 hF K⟩

/-- **v17 Theorem 4, items (I)–(III)** (the `ψ₀*` version), with `τ⁰ₙ` and `ã⁰ₖ`. -/
theorem n62_s_fact0 (C₂ : ℝ) (hC₂ : 0 ≤ C₂) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t F : ℂ, t ≠ 0 →
    ‖t‖ ≤ 1 / 100 →
    ‖F - ∑ n ∈ Finset.range ⌊1 / 25 / ‖t‖⌋₊, (-1) ^ n * n43_tau0 n t‖ ≤
      C₂ * Real.exp (-(n62_s_nu * ⌊1 / 25 / ‖t‖⌋₊)) →
    ∀ K : ℕ, ‖F - ∑ k ∈ Finset.range K, n62_s_a0 k * t ^ k‖ ≤ A * K ! * (240 * ‖t‖) ^ K :=
  ⟨C₂ * Real.exp 1 + 16 * (Real.exp (3 / 10) / 2), by positivity, fun t F ht0 ht1 hF K ↦
    n62_s_core_fact n62_s_M_nonneg n62_s_lam_nonneg n62_s_lam_le n62_s_tau0_hasSum n62_s_tk0_le
      C₂ hC₂ t F ht0 ht1 hF K⟩

end MockTheta.N62
