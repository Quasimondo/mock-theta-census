module

public import MockTheta.N62SFact
public import MockTheta.N77M9P376
import Mathlib.Tactic

/-!
# v276 Theorem 307, items (I)–(III): the factorial bound for a general `c₁`

`N62.n62_s_core_fact` (v17 Theorem 4, items (I)–(III)) with `c₁ = 1/25` replaced by any
`0 < c₁ ≤ 1/25` and `ν` by any `1/5 ≤ ν ≤ 1`, as in v276 §4 (`c₁` depends on the decay rate
`κ`): if `|F − Σ_{n<N}(−1)ⁿτₙ(t)| ≤ C₂e^{−νN}` with `N = ⌊c₁/|t|⌋`, `0 < |t| ≤ c₁/4`, then
`|F − Σ_{k<K} ãₖtᵏ| ≤ (C₂e + 16M)·K!·(10|t|/c₁)ᴷ`. The weights `(−1)ⁿ` can be replaced by any
weights of modulus `1` by absorbing them into `τₙ` (`n77_m9_fact_w`).
-/

@[expose] public section

open Complex Set Filter Topology Metric QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.N43 MockTheta.N62

section core

variable {τ : ℕ → ℂ → ℂ} {cf : ℕ → ℕ → ℂ} {M lam : ℝ}

/-- **Items (I)–(III) of the proof of v276 Theorem 307** for an abstract family and general
`c₁`. -/
theorem n77_m9_core_fact (hM : 0 ≤ M) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 6 / 7)
    (hsum : ∀ (n : ℕ) (t : ℂ), (n : ℝ) * ‖t‖ < 3 / 10 → HasSum (fun k ↦ cf n k * t ^ k) (τ n t))
    (hcf : ∀ n k, ‖cf n k‖ ≤ M * lam ^ n * (n / (3 / 10)) ^ k)
    {c₁ ν : ℝ} (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 25) (hν0 : 1 / 5 ≤ ν) (hν1 : ν ≤ 1)
    (C₂ : ℝ) (hC₂ : 0 ≤ C₂) (t F : ℂ) (ht0 : t ≠ 0) (ht1 : ‖t‖ ≤ c₁ / 4)
    (hF : ‖F - ∑ n ∈ Finset.range ⌊c₁ / ‖t‖⌋₊, (-1) ^ n * τ n t‖ ≤
      C₂ * Real.exp (-(ν * ⌊c₁ / ‖t‖⌋₊))) (K : ℕ) :
    ‖F - ∑ k ∈ Finset.range K, (∑' n, (-1) ^ n * cf n k) * t ^ k‖ ≤
      (C₂ * Real.exp 1 + 16 * M) * K ! * (10 / c₁ * ‖t‖) ^ K := by
  set x := ‖t‖ with hx
  have hx0 : 0 < x := norm_pos_iff.2 ht0
  set N := ⌊c₁ / x⌋₊ with hNdef
  have hN1 : (N : ℝ) * x ≤ c₁ := by
    have := Nat.floor_le (a := c₁ / x) (by positivity)
    rw [← hNdef, le_div_iff₀ hx0] at this; exact this
  have hN2 : 3 / 4 * c₁ ≤ (N : ℝ) * x := by
    have := Nat.lt_floor_add_one (c₁ / x)
    rw [← hNdef, div_lt_iff₀ hx0] at this; nlinarith
  have hl1' : lam < 1 := by linarith
  have h1l : 1 / 7 ≤ 1 - lam := by linarith
  have h1l0 : 0 < 1 - lam := by linarith
  have hS := summable_natCast_pow_mul_geometric K hl0 hl1'
  have hSum := tsum_natCast_pow_mul_geometric_le K hl0 hl1'
  have hK : (0 : ℝ) < K ! := by exact_mod_cast K.factorial_pos
  -- the common factor `K!/(1 − λ)^{K+1}` against `K!(10x/c₁)^K`
  have hcomm : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 10 / c₁ * (1 - lam) →
      (ρ * x) ^ K * (K ! / (1 - lam) ^ (K + 1)) ≤ 7 * (K ! * (10 / c₁ * x) ^ K) := by
    intro ρ hρ0 hρ
    have e : (ρ * x) ^ K * (K ! / (1 - lam) ^ (K + 1)) =
        1 / (1 - lam) * (K ! * (ρ / (1 - lam) * x) ^ K) := by
      rw [show ρ / (1 - lam) * x = ρ * x * (1 - lam)⁻¹ by ring, mul_pow (ρ * x), inv_pow,
        pow_succ]
      field_simp
    rw [e]
    have h7 : 1 / (1 - lam) ≤ 7 := by rw [div_le_iff₀ h1l0]; linarith
    have hp : (ρ / (1 - lam) * x) ^ K ≤ (10 / c₁ * x) ^ K := by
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
      C₂ * Real.exp 1 * (K ! * (10 / c₁ * x) ^ K) := by
    refine hF.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₂
    have hN3 : c₁ / x - 1 ≤ N := by
      have := Nat.lt_floor_add_one (c₁ / x); rw [← hNdef] at this; linarith
    have e1 : Real.exp (-(ν * N)) ≤ Real.exp ν * Real.exp (-(ν * c₁ / x)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : ν * (c₁ / x - 1) ≤ ν * N := mul_le_mul_of_nonneg_left hN3 (by linarith)
      have e : ν * c₁ / x = ν * (c₁ / x) := by ring
      rw [e]; linarith
    have e2 := exp_neg_div_le_factorial_mul_pow (a := ν * c₁) (by positivity) hx0 K
    have e3 : (x / (ν * c₁)) ^ K ≤ (10 / c₁ * x) ^ K := by
      refine pow_le_pow_left₀ (by positivity) ?_ K
      rw [div_le_iff₀ (by positivity), show 10 / c₁ * x * (ν * c₁) = 10 * ν * x by
        field_simp]
      nlinarith
    calc Real.exp (-(ν * N)) ≤ Real.exp ν * Real.exp (-(ν * c₁ / x)) := e1
      _ ≤ Real.exp 1 * (K ! * (10 / c₁ * x) ^ K) := by
        refine mul_le_mul (Real.exp_le_exp.2 hν1) (e2.trans ?_) (Real.exp_pos _).le
          (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left e3 hK.le
  -- (II)
  have hII : ‖∑ n ∈ Finset.range N, (-1) ^ n * (τ n t - P n)‖ ≤
      15 / 13 * M * 7 * (K ! * (10 / c₁ * x) ^ K) := by
    have hn : ∀ n ∈ Finset.range N, ‖(-1) ^ n * (τ n t - P n)‖ ≤
        15 / 13 * M * ((10 / 3 * x) ^ K * ((n : ℝ) ^ K * lam ^ n)) := by
      intro n hn
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hn).le
      have hnx : (n : ℝ) * x ≤ 1 / 25 :=
        ((mul_le_mul_of_nonneg_right hnN hx0.le).trans hN1).trans hc₁'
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
    have := hcomm (10 / 3) (by norm_num) (by
      have : 250 ≤ 10 / c₁ := by rw [le_div_iff₀ hc₁]; linarith
      nlinarith)
    calc 15 / 13 * M * ((10 / 3 * x) ^ K * ∑ n ∈ Finset.range N, (n : ℝ) ^ K * lam ^ n)
        ≤ 15 / 13 * M * ((10 / 3 * x) ^ K * (K ! / (1 - lam) ^ (K + 1))) := by
          gcongr
      _ ≤ 15 / 13 * M * (7 * (K ! * (10 / c₁ * x) ^ K)) := by gcongr
      _ = _ := by ring
  -- (III)
  have hIII : ‖∑' n, g (n + N)‖ ≤ 10 / 9 * M * 7 * (K ! * (10 / c₁ * x) ^ K) := by
    set h : ℕ → ℝ := fun n ↦ 10 / 9 * M * ((4 / (3 * c₁) * x) ^ K * ((n : ℝ) ^ K * lam ^ n))
      with hh
    have hhs : Summable h := (hS.mul_left _).mul_left _
    have hh0 : ∀ n, 0 ≤ h n := fun n ↦ by positivity
    have hgn : ∀ n, ‖g (n + N)‖ ≤ h (n + N) := by
      intro n
      set m := n + N
      have hmN : (N : ℝ) ≤ m := by simp [m]
      have hu : 5 / 2 * c₁ ≤ (m : ℝ) * x / (3 / 10) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      have hb : ‖P m‖ ≤ M * lam ^ m * ∑ k ∈ Finset.range K, ((m : ℝ) * x / (3 / 10)) ^ k := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, norm_pow, ← hx]
        refine (mul_le_mul_of_nonneg_right (hcf m k) (by positivity)).trans (le_of_eq ?_)
        ring
      have hs := sum_range_pow_le_of_le (by positivity) (by linarith) hu K
      rw [hg]
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine hb.trans ?_
      have hML : 0 ≤ M * lam ^ m := by positivity
      refine (mul_le_mul_of_nonneg_left hs hML).trans ?_
      simp only [hh]
      have hq : (m : ℝ) * x / (3 / 10) / (5 / 2 * c₁) = 4 / (3 * c₁) * x * m := by
        field_simp; ring
      rw [hq, mul_pow]
      have h19 : 1 / (1 - 5 / 2 * c₁) ≤ 10 / 9 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hpos : 0 ≤ M * lam ^ m * ((4 / (3 * c₁) * x) ^ K * (m : ℝ) ^ K) := by positivity
      calc M * lam ^ m * ((4 / (3 * c₁) * x) ^ K * (m : ℝ) ^ K / (1 - 5 / 2 * c₁))
          = M * lam ^ m * ((4 / (3 * c₁) * x) ^ K * (m : ℝ) ^ K) * (1 / (1 - 5 / 2 * c₁)) := by
            ring
        _ ≤ M * lam ^ m * ((4 / (3 * c₁) * x) ^ K * (m : ℝ) ^ K) * (10 / 9) :=
            mul_le_mul_of_nonneg_left h19 hpos
        _ = _ := by ring
    have hhN : Summable fun n ↦ h (n + N) := (summable_nat_add_iff N).2 hhs
    refine (tsum_of_norm_bounded hhN.hasSum hgn).trans ?_
    have hle : ∑' n, h (n + N) ≤ ∑' n, h n := by
      rw [← hhs.sum_add_tsum_nat_add N]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ ↦ hh0 n)
    refine hle.trans ?_
    simp only [hh]
    rw [tsum_mul_left, tsum_mul_left]
    have := hcomm (4 / (3 * c₁)) (by positivity) (by
      rw [show 4 / (3 * c₁) = 4 / 3 * (1 / c₁) by field_simp,
        show 10 / c₁ * (1 - lam) = 10 * (1 - lam) * (1 / c₁) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc 10 / 9 * M * ((4 / (3 * c₁) * x) ^ K * ∑' n : ℕ, (n : ℝ) ^ K * lam ^ n)
        ≤ 10 / 9 * M * ((4 / (3 * c₁) * x) ^ K * (K ! / (1 - lam) ^ (K + 1))) := by
          gcongr
      _ ≤ 10 / 9 * M * (7 * (K ! * (10 / c₁ * x) ^ K)) := by gcongr
      _ = _ := by ring
  have hfin : C₂ * Real.exp 1 * (K ! * (10 / c₁ * x) ^ K) +
      15 / 13 * M * 7 * (K ! * (10 / c₁ * x) ^ K) + 10 / 9 * M * 7 * (K ! * (10 / c₁ * x) ^ K) ≤
      (C₂ * Real.exp 1 + 16 * M) * K ! * (10 / c₁ * x) ^ K := by
    have : 0 ≤ M * (K ! * (10 / c₁ * x) ^ K) := by positivity
    nlinarith
  refine le_trans ?_ hfin
  refine (norm_sub_le _ _).trans ?_
  gcongr
  exact (norm_add_le _ _).trans (add_le_add hI hII)

end core

/-- **Items (I)–(III) with the weights `−z^{−n−1}`, `|z| = 1`**: if
`|F − Σ_{n<N}(−z^{−n−1})τₙ(t)| ≤ C₂e^{−νN}` with `N = ⌊c₁/|t|⌋`, `0 < |t| ≤ c₁/4`, then
`|F − Σ_{k<K} c_k(z)tᵏ| ≤ A·K!·(10|t|/c₁)ᴷ`, `A = C₂e + 8e^{0.3}`, with the coefficients `c_k(z)` of
the trivial series (Lemma P376). -/
theorem n77_m9_fact_w {z : ℂ} (hz : ‖z‖ = 1) {c₁ ν : ℝ} (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 25)
    (hν0 : 1 / 5 ≤ ν) (hν1 : ν ≤ 1) {C₂ : ℝ} (hC₂ : 0 ≤ C₂) {t F : ℂ} (ht0 : t ≠ 0)
    (ht1 : ‖t‖ ≤ c₁ / 4)
    (hF : ‖F - ∑ n ∈ Finset.range ⌊c₁ / ‖t‖⌋₊, -(z⁻¹) ^ (n + 1) * n43_tau n t‖ ≤
      C₂ * Real.exp (-(ν * ⌊c₁ / ‖t‖⌋₊))) (K : ℕ) :
    ‖F - ∑ k ∈ Finset.range K, n77_m9_c k z * t ^ k‖ ≤
      (C₂ * Real.exp 1 + 16 * (Real.exp (3 / 10) / 2)) * K ! * (10 / c₁ * ‖t‖) ^ K := by
  set wt : ℕ → ℂ := fun n ↦ (-1) ^ n * -(z⁻¹) ^ (n + 1) with hwt
  have hw1 : ∀ n, ‖wt n‖ ≤ 1 := fun n ↦ by
    simp only [hwt, norm_mul, norm_neg, norm_pow, norm_one, one_pow, one_mul, norm_inv, hz,
      inv_one, le_refl]
  have hww : ∀ n, (-1 : ℂ) ^ n * wt n = -(z⁻¹) ^ (n + 1) := fun n ↦ by
    simp only [hwt, ← mul_assoc, ← mul_pow, show (-1 : ℂ) * -1 = 1 by norm_num, one_pow, one_mul]
  have hsum : ∀ (n : ℕ) (t : ℂ), (n : ℝ) * ‖t‖ < 3 / 10 →
      HasSum (fun k ↦ (wt n * n62_s_tk n k) * t ^ k) (wt n * n43_tau n t) := fun n t ht ↦ by
    simpa [mul_assoc] using (n62_s_tau_hasSum n t ht).mul_left (wt n)
  have hcf : ∀ n k, ‖wt n * n62_s_tk n k‖ ≤
      Real.exp (3 / 10) / 2 * n43_lam ^ n * (n / (3 / 10)) ^ k := fun n k ↦ by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw1 n)).trans (n62_s_tk_le n k)
  have hF' : ‖F - ∑ n ∈ Finset.range ⌊c₁ / ‖t‖⌋₊, (-1) ^ n * (wt n * n43_tau n t)‖ ≤
      C₂ * Real.exp (-(ν * ⌊c₁ / ‖t‖⌋₊)) := by
    simp_rw [← mul_assoc, hww]; exact hF
  have h := n77_m9_core_fact (τ := fun n t ↦ wt n * n43_tau n t) n62_s_M_nonneg
    n62_s_lam_nonneg n62_s_lam_le hsum hcf hc₁ hc₁' hν0 hν1 C₂ hC₂ t F ht0 ht1 hF' K
  have hc : ∀ k, (∑' n, (-1) ^ n * (wt n * n62_s_tk n k)) = n77_m9_c k z := fun k ↦ by
    rw [← n77_m9_ct_eq k (by rw [hz]; norm_num), n77_m9_ct]
    exact tsum_congr fun n ↦ by rw [← mul_assoc, hww]
  simp_rw [hc] at h
  exact h

end MockTheta.N77
