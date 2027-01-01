module

public import QSeries.Analytic.QPochhammerInf
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# `(xq; q)_∞/(q; q)_∞` for `x = e^{−v}` near `1`

For `‖q‖ ≤ e^{−σ}` (`σ > 0`) and `x = e^{−v}` with `Re v ≥ 0`:

  `(xq; q)_∞ = (q; q)_∞·e^E`,   `|E| ≤ 6|v|^{1/2}/σ`   (`qPochhammerInf_ratio_near`).

Proof: `log(1 − xy) − log(1 − y) = −Σ_n (xⁿ − 1)yⁿ/n` for `y = q^{m+1}`, summed over `m` and
swapped: `E = −Σ_n (xⁿ − 1)/n·qⁿ/(1 − qⁿ)`, with `|xⁿ − 1| ≤ 2(n|v|)^{1/2}`,
`|q|ⁿ/(1 − |q|ⁿ) ≤ 1/(nσ)` and `Σ n^{−3/2} ≤ 3`. The point is the power `1/2` of `|v|` without a
factor `log(1/σ)`, which the factorwise bound `|1 − xy| ≤ |1 − y| + |1 − x||y|` would give.
-/

@[expose] public section

open Complex Filter Topology Finset

noncomputable section

namespace QSeries.Analytic

/-- `Σ_{n<N} (n + 1)^{−3/2} ≤ 3 − 2/√N`. -/
lemma qrn_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ range N, 1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) ≤ 3 - 2 / Real.sqrt N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [sum_range_succ]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    set a := Real.sqrt N
    set b := Real.sqrt ((N : ℝ) + 1)
    have ha : 0 < a := Real.sqrt_pos.2 hN0
    have hb : 0 < b := Real.sqrt_pos.2 (by linarith)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    have ha2 : a ^ 2 = N := Real.sq_sqrt hN0.le
    have hb2 : b ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by linarith)
    push_cast
    rw [show ((N : ℝ) + 1) = b ^ 2 by rw [hb2]]
    rw [show Real.sqrt (b ^ 2) = b from Real.sqrt_sq hb.le]
    have key : 1 / (b ^ 2 * b) ≤ 2 / a - 2 / b := by
      rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : b - a = 1 / (b + a) := by
        field_simp; nlinarith
      have : 1 * (a * b) ≤ (2 * b - a * 2) * (b ^ 2 * b) := by
        rw [show 2 * b - a * 2 = 2 * (b - a) by ring, h1]
        rw [show 2 * (1 / (b + a)) * (b ^ 2 * b) = 2 * b ^ 3 / (b + a) by ring]
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_pos ha hb, sq_nonneg (b - a)]
      linarith
    linarith

lemma qrn_tsum_le : ∑' n : ℕ, 1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) ≤ 3 := by
  refine Real.tsum_le_of_sum_range_le (fun n ↦ by positivity) fun N ↦ ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have := qrn_sum_le N hN
    have : 0 ≤ 2 / Real.sqrt N := by positivity
    linarith

lemma qrn_summable : Summable fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) :=
  summable_of_sum_range_le (c := 3) (fun n ↦ by positivity) fun N ↦ by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have := qrn_sum_le N hN
      have : 0 ≤ 2 / Real.sqrt N := by positivity
      linarith

/-- `|e^{−nv} − 1| ≤ 2(n|v|)^{1/2}` for `Re v ≥ 0`. -/
lemma qrn_exp_sub_one_le {v : ℂ} (hv : 0 ≤ v.re) (n : ℕ) :
    ‖cexp (-v) ^ n - 1‖ ≤ 2 * Real.sqrt (n * ‖v‖) := by
  rw [← Complex.exp_nat_mul]
  set w : ℂ := n * -v
  have hw : ‖w‖ = n * ‖v‖ := by simp [w, norm_neg]
  have h1 : ‖cexp w‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have e : w.re = -((n : ℝ) * v.re) := by simp [w]
    rw [e]; have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hv; linarith
  rcases le_or_gt (n * ‖v‖) 1 with h | h
  · have h2 := Complex.norm_exp_sub_one_le (x := w) (by rw [hw]; exact h)
    rw [hw] at h2
    refine h2.trans ?_
    have h3 : n * ‖v‖ ≤ Real.sqrt (n * ‖v‖) := by
      have h0 : 0 ≤ (n : ℝ) * ‖v‖ := by positivity
      rw [show (n : ℝ) * ‖v‖ = Real.sqrt (n * ‖v‖) ^ 2 by rw [Real.sq_sqrt h0]] at h ⊢
      have := Real.sqrt_nonneg ((n : ℝ) * ‖v‖)
      rw [Real.sqrt_sq this]
      nlinarith
    linarith
  · calc ‖cexp w - 1‖ ≤ ‖cexp w‖ + 1 := by simpa using norm_sub_le (cexp w) 1
      _ ≤ 2 := by linarith
      _ ≤ 2 * Real.sqrt (n * ‖v‖) := by
          have : 1 ≤ Real.sqrt (n * ‖v‖) := by rw [Real.one_le_sqrt]; exact h.le
          linarith

/-- `|q|ⁿ/(1 − |q|ⁿ) ≤ 1/(nσ)` for `|q| ≤ e^{−σ}`, `n ≥ 1`. -/
lemma qrn_geom_le {σ r : ℝ} (hσ : 0 < σ) (hr0 : 0 ≤ r) (hr : r ≤ Real.exp (-σ)) {n : ℕ}
    (hn : 1 ≤ n) : r ^ n / (1 - r ^ n) ≤ 1 / (n * σ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have he : r ^ n ≤ Real.exp (-(n * σ)) := by
    calc r ^ n ≤ Real.exp (-σ) ^ n := pow_le_pow_left₀ hr0 hr n
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have he1 : Real.exp (-(n * σ)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hpos : 0 < 1 - r ^ n := by linarith
  rw [div_le_div_iff₀ hpos (by positivity)]
  -- `r^n·nσ ≤ 1 − r^n` from `1 + nσ ≤ e^{nσ}`
  have h1 : 1 + n * σ ≤ Real.exp (n * σ) := by linarith [Real.add_one_le_exp (n * σ)]
  have h2 : r ^ n * Real.exp (n * σ) ≤ 1 := by
    calc r ^ n * Real.exp (n * σ) ≤ Real.exp (-(n * σ)) * Real.exp (n * σ) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 ≤ r ^ n := by positivity
  nlinarith

/-- **`(xq; q)_∞ = (q; q)_∞e^E` with `|E| ≤ 6|v|^{1/2}/σ`** for `x = e^{−v}`, `Re v ≥ 0`,
`‖q‖ ≤ e^{−σ}`, `σ > 0`. -/
theorem qPochhammerInf_ratio_near {q v : ℂ} {σ : ℝ} (hσ : 0 < σ) (hq : ‖q‖ ≤ Real.exp (-σ))
    (hv : 0 ≤ v.re) :
    ∃ E : ℂ, ‖E‖ ≤ 6 * Real.sqrt ‖v‖ / σ ∧
      qPochhammerInf (cexp (-v) * q) q = qPochhammerInf q q * cexp E := by
  set x := cexp (-v)
  have hx : ‖x‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]; simpa using hv
  have hq1 : ‖q‖ < 1 := hq.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
  set r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg _
  -- the double series
  set T : ℕ × ℕ → ℂ := fun p ↦ (x ^ (p.2 + 1) - 1) * q ^ ((p.1 + 1) * (p.2 + 1)) / (p.2 + 1)
  have hTb : ∀ p : ℕ × ℕ, ‖T p‖ ≤ 2 * r ^ ((p.1 + 1) * (p.2 + 1)) := by
    intro p
    have h1 : ‖x ^ (p.2 + 1) - 1‖ ≤ 2 := by
      calc _ ≤ ‖x ^ (p.2 + 1)‖ + 1 := by simpa using norm_sub_le (x ^ (p.2 + 1)) 1
        _ ≤ 1 + 1 := by gcongr; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
        _ = 2 := by norm_num
    have h2 : 1 ≤ ‖((p.2 : ℂ) + 1)‖ := by
      rw [show (p.2 : ℂ) + 1 = ((p.2 + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos _
    simp only [T, norm_div, norm_mul, norm_pow]
    rw [div_le_iff₀ (by linarith)]
    calc ‖x ^ (p.2 + 1) - 1‖ * r ^ ((p.1 + 1) * (p.2 + 1)) ≤
        2 * r ^ ((p.1 + 1) * (p.2 + 1)) * 1 := by
          rw [mul_one]; gcongr
      _ ≤ _ := by gcongr
  have hS2 : Summable fun p : ℕ × ℕ ↦ r ^ ((p.1 + 1) * (p.2 + 1)) := by
    have : ∀ p : ℕ × ℕ, r ^ ((p.1 + 1) * (p.2 + 1)) ≤ r ^ (p.1 + 1) * r ^ p.2 := by
      intro p
      rw [← pow_add]
      exact pow_le_pow_of_le_one hr0 hq1.le (by nlinarith)
    refine Summable.of_nonneg_of_le (fun p ↦ by positivity) this ?_
    have hg : Summable fun n : ℕ ↦ r ^ (n + 1) :=
      (summable_geometric_of_lt_one hr0 hq1).comp_injective (add_left_injective 1)
    exact hg.mul_of_nonneg (summable_geometric_of_lt_one hr0 hq1) (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)
  have hT : Summable fun p ↦ ‖T p‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hTb (hS2.mul_left 2)
  have hTs : Summable T := hT.of_norm
  -- rows: `−Σ_n T(m, n) = log(1 − xq^{m+1}) − log(1 − q^{m+1})`
  have hrow : ∀ m : ℕ, HasSum (fun n ↦ T (m, n))
      (Complex.log (1 - q ^ (m + 1)) - Complex.log (1 - x * q ^ (m + 1))) := by
    intro m
    have hy : ‖q ^ (m + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hr0 hq1 (by omega)
    have hxy : ‖x * q ^ (m + 1)‖ < 1 := by
      rw [norm_mul]; calc _ ≤ 1 * ‖q ^ (m + 1)‖ := by gcongr
        _ < 1 := by rw [one_mul]; exact hy
    have h1 := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_neg_log hy)
    have h2 := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_neg_log hxy)
    simp only [range_one, sum_singleton, pow_zero, Nat.cast_zero, div_zero, sub_zero] at h1 h2
    convert h2.sub h1 using 1
    · funext n; simp only [T]; push_cast; rw [mul_pow, ← pow_mul]; ring_nf
    · ring
  -- columns: `Σ_m T(m, n) = (x^{n+1} − 1)/(n + 1)·q^{n+1}/(1 − q^{n+1})`
  set c : ℕ → ℂ := fun n ↦ (x ^ (n + 1) - 1) / (n + 1) * (q ^ (n + 1) / (1 - q ^ (n + 1)))
  have hcol : ∀ n : ℕ, HasSum (fun m ↦ T (m, n)) (c n) := by
    intro n
    have hy : ‖q ^ (n + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hr0 hq1 (by omega)
    have hg := (hasSum_geometric_of_norm_lt_one hy).mul_left (q ^ (n + 1))
    have := hg.mul_left ((x ^ (n + 1) - 1) / (n + 1))
    convert this using 1
    · funext m; simp only [T]
      rw [← pow_mul, ← pow_add, show n + 1 + (n + 1) * m = (m + 1) * (n + 1) by ring]; ring
    · simp only [c, div_eq_mul_inv]
  set E : ℂ := ∑' m : ℕ, (Complex.log (1 - x * q ^ (m + 1)) - Complex.log (1 - q ^ (m + 1)))
  have hE : E = -∑' n, c n := by
    have e1 : ∑' p, T p = ∑' m, (Complex.log (1 - q ^ (m + 1)) -
        Complex.log (1 - x * q ^ (m + 1))) := by
      rw [hTs.tsum_prod' (fun m ↦ (hrow m).summable)]
      exact tsum_congr fun m ↦ (hrow m).tsum_eq
    have e2 : ∑' p, T p = ∑' n, c n := by
      rw [← (Equiv.prodComm ℕ ℕ).tsum_eq T]
      have h := (hTs.prod_symm).tsum_prod' (fun n ↦ (hcol n).summable)
      simp only [Equiv.prodComm_apply, Prod.swap_prod_mk] at h ⊢
      rw [h]
      exact tsum_congr fun n ↦ (hcol n).tsum_eq
    simp only [E]
    rw [← e2, e1, ← tsum_neg]
    exact tsum_congr fun m ↦ by ring
  have hlsum : Summable fun m : ℕ ↦
      (Complex.log (1 - x * q ^ (m + 1)) - Complex.log (1 - q ^ (m + 1))) := by
    have := (hTs.prod).neg
    refine this.congr fun m ↦ ?_
    rw [(hrow m).tsum_eq]; ring
  refine ⟨E, ?_, ?_⟩
  · -- the bound
    have hcb : ∀ n : ℕ, ‖c n‖ ≤ 2 * Real.sqrt ‖v‖ / σ *
        (1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))) := by
      intro n
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      have hy : ‖q ^ (n + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hr0 hq1 (by omega)
      have h1 := qrn_exp_sub_one_le hv (n + 1)
      have h2 : ‖q ^ (n + 1) / (1 - q ^ (n + 1))‖ ≤ 1 / (((n : ℝ) + 1) * σ) := by
        rw [norm_div]
        have h3 : 1 - ‖q ^ (n + 1)‖ ≤ ‖1 - q ^ (n + 1)‖ := by
          simpa using norm_sub_norm_le (1 : ℂ) (q ^ (n + 1))
        have h4 := qrn_geom_le hσ hr0 hq (n := n + 1) (by omega)
        rw [norm_pow]
        push_cast at h4
        calc r ^ (n + 1) / ‖1 - q ^ (n + 1)‖ ≤ r ^ (n + 1) / (1 - r ^ (n + 1)) := by
              rw [norm_pow] at h3 hy
              gcongr
          _ ≤ _ := h4
      have hn2 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
        rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
        push_cast; ring
      have hc : ‖c n‖ = ‖x ^ (n + 1) - 1‖ / ((n : ℝ) + 1) *
          ‖q ^ (n + 1) / (1 - q ^ (n + 1))‖ := by
        simp only [c]; rw [norm_mul, norm_div, hn2]
      rw [hc]
      have hs : Real.sqrt (((n + 1 : ℕ) : ℝ) * ‖v‖) = Real.sqrt ((n : ℝ) + 1) * Real.sqrt ‖v‖ := by
        push_cast; rw [Real.sqrt_mul (by positivity)]
      rw [hs] at h1
      set a := Real.sqrt ((n : ℝ) + 1)
      have hsq : 0 < a := Real.sqrt_pos.2 (by linarith)
      have hsq2 : a ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by linarith)
      calc ‖x ^ (n + 1) - 1‖ / ((n : ℝ) + 1) * ‖q ^ (n + 1) / (1 - q ^ (n + 1))‖ ≤
          2 * (a * Real.sqrt ‖v‖) / ((n : ℝ) + 1) * (1 / (((n : ℝ) + 1) * σ)) := by gcongr
        _ = _ := by
          rw [← hsq2]
          field_simp
    calc ‖E‖ = ‖∑' n, c n‖ := by rw [hE, norm_neg]
      _ ≤ ∑' n : ℕ, 2 * Real.sqrt ‖v‖ / σ * (1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))) :=
          tsum_of_norm_bounded ((qrn_summable.mul_left _).hasSum) hcb
      _ = 2 * Real.sqrt ‖v‖ / σ * ∑' n : ℕ, 1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) :=
          tsum_mul_left (f := fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)))
      _ ≤ 2 * Real.sqrt ‖v‖ / σ * 3 := by gcongr; exact qrn_tsum_le
      _ = _ := by ring
  · -- the product
    have hfac : ∀ m : ℕ, 1 - x * q * q ^ m = (1 - q * q ^ m) *
        cexp (Complex.log (1 - x * q ^ (m + 1)) - Complex.log (1 - q ^ (m + 1))) := by
      intro m
      have hy : ‖q ^ (m + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ hr0 hq1 (by omega)
      have hxy : ‖x * q ^ (m + 1)‖ < 1 := by
        rw [norm_mul]; calc _ ≤ 1 * ‖q ^ (m + 1)‖ := by gcongr
          _ < 1 := by rw [one_mul]; exact hy
      have n1 : 1 - q ^ (m + 1) ≠ 0 := fun h ↦ by
        rw [sub_eq_zero] at h; rw [← h, norm_one] at hy; exact lt_irrefl _ hy
      have n2 : 1 - x * q ^ (m + 1) ≠ 0 := fun h ↦ by
        rw [sub_eq_zero] at h; rw [← h, norm_one] at hxy; exact lt_irrefl _ hxy
      rw [Complex.exp_sub, Complex.exp_log n1, Complex.exp_log n2, pow_succ']
      rw [pow_succ', ← mul_assoc] at n2
      rw [pow_succ'] at n1
      field_simp
    have hN : ∀ N : ℕ, qPochhammer (x * q) q N = qPochhammer q q N *
        cexp (∑ m ∈ range N, (Complex.log (1 - x * q ^ (m + 1)) -
          Complex.log (1 - q ^ (m + 1)))) := by
      intro N
      rw [qPochhammer, qPochhammer, Complex.exp_sum, ← prod_mul_distrib]
      exact prod_congr rfl fun m _ ↦ hfac m
    have h1 := tendsto_qPochhammer_qPochhammerInf (x * q) hq1
    have h2 := (tendsto_qPochhammer_qPochhammerInf q hq1).mul
      ((Complex.continuous_exp.tendsto _).comp hlsum.hasSum.tendsto_sum_nat)
    exact tendsto_nhds_unique h1 (h2.congr fun N ↦ (hN N).symm)

end QSeries.Analytic
