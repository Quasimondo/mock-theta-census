module

public import MockTheta.IrrV243Pade
public import MockTheta.IrrV243Series
public import MockTheta.IrrReal
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# v243 Lemma P328 (b1): the analytic side for `F_c(z; Q)`

Over `𝕜 = ℝ` or `ℂ` (`RCLike`), with `‖Q‖, ‖c‖ ≤ 1/2` and `c = aQ`:

* `(1 − z) F_c(z) = (1 − a) + a F_c(Qz)` (`fr243_Fs_func`); iterating along `z_i = Qⁱ z₀` gives
  `W_k F_c(Q^k z₀) = U_k + V_k F_c(z₀)`, hence `B_{M,k} F_c(z₀) − A_{M,k} = W_k R_M(Q^k z₀)`
  (`BF_Fs_sub_AF`), where `R_M(w) = Σ_{m ≥ 2M+1} r_m w^m` (`RF`), `r_m = rF/(c; Q)_m`;
* each term of `R_M(w)` is at most `1/3` of the previous one for `‖w‖ ≤ 1/8` (`M ≥ 1`), so
  `R_M(w)` is its leading term up to a factor in `[1/2, 3/2]`;
* at `‖Q‖ = r^δ`, `‖a‖ = r^{δ−1}`, `‖z₀‖ = r` (`0 < r ≤ 1/2`, `δ ≥ 1`):
  `r^{E}/96 ≤ ‖W_k R_M(Q^k z₀)‖ ≤ 96 r^{E}` with
  `E = (2δ−1)M + δ(C(M,2) + M²) + (δk+1)(2M+1) + (δ−1)k` whenever `δk ≥ 2`
  (`WF_RF_bounds`), `E(M, M)/M² → 7δ/2`, and `‖B_{M,k}‖ ≤ 576 (M + 1)` (`norm_BF_le`);
* the evaluation of the integer polynomials of the cases `f` and `ω` (`eval_BF_AF_f`,
  `eval_BF_AF_w`).
-/

@[expose] public section

open Finset Filter Topology

namespace MockTheta.V243

open MockTheta.V239

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Norm bounds for `(c; Q)_n` and `[M; j]_Q` -/

lemma fr243_norm_cQ_le {c Q : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2) (k i : ℕ) :
    ‖c * Q ^ (k + i)‖ ≤ (1 / 2 : ℝ) ^ (i + 1) := by
  rw [norm_mul, norm_pow]
  have : ‖Q‖ ^ (k + i) ≤ (1 / 2 : ℝ) ^ i :=
    calc ‖Q‖ ^ (k + i) ≤ (1 / 2 : ℝ) ^ (k + i) := pow_le_pow_left₀ (norm_nonneg _) hQ _
      _ ≤ (1 / 2) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc ‖c‖ * ‖Q‖ ^ (k + i) ≤ (1 / 2) * (1 / 2) ^ i :=
        mul_le_mul hc this (by positivity) (by norm_num)
    _ = (1 / 2) ^ (i + 1) := by ring

/-- `‖(cQ^k; Q)_n‖ ≤ 3` for `‖c‖, ‖Q‖ ≤ 1/2`. -/
lemma fr243_norm_apoch_le {c Q : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2) (k n : ℕ) :
    ‖apoch c Q k n‖ ≤ 3 := by
  have key : ∀ n, ‖apoch c Q k n‖ ≤ Real.exp (1 - (1 / 2) ^ n) := by
    intro n
    induction n with
    | zero => simp [apoch]
    | succ n ih =>
      rw [fs243_apoch_succ, norm_mul]
      have h1 : ‖1 - c * Q ^ (k + n)‖ ≤ 1 + (1 / 2 : ℝ) ^ (n + 1) := by
        have := norm_sub_le (1 : 𝕜) (c * Q ^ (k + n))
        rw [norm_one] at this
        linarith [fr243_norm_cQ_le hc hQ k n]
      have h2 : 1 + (1 / 2 : ℝ) ^ (n + 1) ≤ Real.exp ((1 / 2) ^ (n + 1)) := by
        linarith [Real.add_one_le_exp ((1 / 2 : ℝ) ^ (n + 1))]
      calc ‖apoch c Q k n‖ * ‖1 - c * Q ^ (k + n)‖
          ≤ Real.exp (1 - (1 / 2) ^ n) * Real.exp ((1 / 2) ^ (n + 1)) :=
            mul_le_mul ih (h1.trans h2) (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (1 - (1 / 2) ^ (n + 1)) := by rw [← Real.exp_add]; congr 1; ring
  calc ‖apoch c Q k n‖ ≤ Real.exp (1 - (1 / 2) ^ n) := key n
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n])
    _ ≤ 3 := Real.exp_one_lt_three.le

lemma fr243_norm_qbin_le' {Q : 𝕜} : ∀ M j : ℕ, ‖qbin Q M j‖ ≤ qbin ‖Q‖ M j
  | M, 0 => by simp
  | 0, j + 1 => by simp
  | M + 1, j + 1 => by
    rw [qbin_succ_succ, qbin_succ_succ]
    refine (norm_add_le _ _).trans (add_le_add (fr243_norm_qbin_le' M j) ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (fr243_norm_qbin_le' M (j + 1)) (by positivity)

/-- `‖[M; j]_Q‖ ≤ 64` for `‖Q‖ ≤ 1/2`. -/
lemma fr243_norm_qbin_le {Q : 𝕜} (hQ : ‖Q‖ ≤ 1 / 2) (M j : ℕ) : ‖qbin Q M j‖ ≤ 64 := by
  rcases le_or_gt j M with hj | hj
  · have hQa : |‖Q‖| ≤ 1 / 2 := by rw [abs_of_nonneg (norm_nonneg _)]; exact hQ
    exact (fr243_norm_qbin_le' M j).trans (qbin_bounds hQa hj).2
  · rw [qbin_eq_zero_of_lt Q hj, norm_zero]; norm_num

/-! ### The functional equation and its iteration -/

section func

variable {Q a : 𝕜} (hc : ‖a * Q‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2)
include hc hQ

omit hc hQ in
lemma fr243_partial (Q a z : 𝕜) (hne : ∀ n, apoch (a * Q) Q 0 n ≠ 0) : ∀ L,
    (1 - z) * (∑ n ∈ range (L + 1), z ^ n / apoch (a * Q) Q 0 n) - (1 - a) -
      a * (∑ n ∈ range (L + 1), (Q * z) ^ n / apoch (a * Q) Q 0 n) =
        -(z ^ (L + 1) / apoch (a * Q) Q 0 L)
  | 0 => by simp [apoch]
  | L + 1 => by
    have ih := fr243_partial Q a z hne L
    have hL := hne L
    have hL1 : apoch (a * Q) Q 0 (L + 1) = apoch (a * Q) Q 0 L * (1 - a * Q ^ (L + 1)) := by
      rw [fs243_apoch_succ, zero_add]; ring
    have h1 : 1 - a * Q ^ (L + 1) ≠ 0 := by
      intro h; apply hne (L + 1); rw [hL1, h, mul_zero]
    rw [sum_range_succ, sum_range_succ (fun n ↦ (Q * z) ^ n / apoch (a * Q) Q 0 n), hL1]
    rw [show (1 - z) * (∑ n ∈ range (L + 1), z ^ n / apoch (a * Q) Q 0 n +
        z ^ (L + 1) / (apoch (a * Q) Q 0 L * (1 - a * Q ^ (L + 1)))) - (1 - a) -
        a * (∑ n ∈ range (L + 1), (Q * z) ^ n / apoch (a * Q) Q 0 n +
        (Q * z) ^ (L + 1) / (apoch (a * Q) Q 0 L * (1 - a * Q ^ (L + 1)))) =
        ((1 - z) * (∑ n ∈ range (L + 1), z ^ n / apoch (a * Q) Q 0 n) - (1 - a) -
        a * (∑ n ∈ range (L + 1), (Q * z) ^ n / apoch (a * Q) Q 0 n)) +
        ((1 - z) * (z ^ (L + 1) / (apoch (a * Q) Q 0 L * (1 - a * Q ^ (L + 1)))) -
        a * ((Q * z) ^ (L + 1) / (apoch (a * Q) Q 0 L * (1 - a * Q ^ (L + 1))))) by ring, ih]
    field_simp
    ring

/-- `(1 − z) F_c(z) = (1 − a) + a F_c(Qz)` for `c = aQ`. -/
lemma fr243_Fs_func {z : 𝕜} (hz : ‖z‖ ≤ 1 / 2) :
    (1 - z) * Fs Q (a * Q) z = (1 - a) + a * Fs Q (a * Q) (Q * z) := by
  have hQz : ‖Q * z‖ ≤ 1 / 2 := by
    rw [norm_mul]; nlinarith [norm_nonneg Q, norm_nonneg z]
  have hne := fs243_apoch_ne hc hQ 0
  have t1 := (fs243_summable hc hQ hz).hasSum.tendsto_sum_nat
  have t2 := (fs243_summable hc hQ hQz).hasSum.tendsto_sum_nat
  have t1' := t1.comp (tendsto_add_atTop_nat 1)
  have t2' := t2.comp (tendsto_add_atTop_nat 1)
  have hL := ((t1'.const_mul (1 - z)).sub_const (1 - a)).sub (t2'.const_mul a)
  have hR : Tendsto (fun L : ℕ ↦ -(z ^ (L + 1) / apoch (a * Q) Q 0 L)) atTop (𝓝 0) := by
    have hb : ∀ L : ℕ, ‖z ^ (L + 1) / apoch (a * Q) Q 0 L‖ ≤ 4 * (1 / 2) ^ (L + 1) := by
      intro L
      rw [norm_div, norm_pow, div_le_iff₀ (by linarith [fs243_norm_apoch_ge hc hQ 0 L])]
      have h1 : ‖z‖ ^ (L + 1) ≤ (1 / 2) ^ (L + 1) := pow_le_pow_left₀ (norm_nonneg _) hz _
      have h2 := fs243_norm_apoch_ge hc hQ 0 L
      have h3 : (0 : ℝ) < (1 / 2) ^ (L + 1) := by positivity
      nlinarith
    have hg : Tendsto (fun L : ℕ ↦ 4 * (1 / 2 : ℝ) ^ (L + 1)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul 4
      simpa using this
    simpa using (squeeze_zero_norm hb hg).neg
  have := tendsto_nhds_unique (hL.congr fun L ↦ fr243_partial Q a z hne L) hR
  unfold Fs
  linear_combination this

end func

/-- If `(1 − Qⁱz) g_i = (1 − a) + a g_{i+1}` then `W_k g_k = U_k + V_k g_0`. -/
lemma fr243_iterate (Q a z : 𝕜) (g : ℕ → 𝕜)
    (hg : ∀ i, (1 - Q ^ i * z) * g i = (1 - a) + a * g (i + 1)) :
    ∀ k, WF a k * g k = UF Q a z k + VF Q z k * g 0
  | 0 => by simp [WF, UF, VF, apoch]
  | k + 1 => by
    have ih := fr243_iterate Q a z g hg k
    have hV : VF Q z (k + 1) = VF Q z k * (1 - z * Q ^ k) := by
      rw [VF, VF, fs243_apoch_succ, zero_add]
    rw [hV, UF]
    simp only [WF] at ih ⊢
    rw [pow_succ]
    linear_combination (-(a ^ k)) * hg k + (1 - Q ^ k * z) * ih

/-! ### The remainder `R_M(w) = Q_M(w) F_c(w) − P_M(w)` as a series -/

/-- The terms `r_{2M+1+t} w^{2M+1+t}` of `R_M(w)`, `r_m = rF/(c; Q)_m`. -/
noncomputable def fr243_term (Q c : 𝕜) (M : ℕ) (w : 𝕜) (t : ℕ) : 𝕜 :=
  rF Q c M (2 * M + 1 + t) / apoch c Q 0 (2 * M + 1 + t) * w ^ (2 * M + 1 + t)

/-- `R_M(w) = Σ_{m ≥ 2M+1} r_m w^m`. -/
noncomputable def RF (Q c : 𝕜) (M : ℕ) (w : 𝕜) : 𝕜 := ∑' t : ℕ, fr243_term Q c M w t

section remainder

variable {Q c : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2)
include hc hQ

/-- `Q_M(w) F_c(w) − P_M(w) = Σ_t r_{2M+1+t} w^{2M+1+t}` (Lemma P328 (b)). -/
lemma fr243_hasSum_rem (M : ℕ) {w : 𝕜} (hw : ‖w‖ ≤ 1 / 2) :
    HasSum (fr243_term Q c M w) (QF Q c M w * Fs Q c w - PF Q c M w) := by
  have hne := fs243_apoch_ne hc hQ
  have hG : HasSum (fun n ↦ w ^ n / apoch c Q 0 n) (Fs Q c w) :=
    (fs243_summable hc hQ hw).hasSum
  set f : ℕ → ℕ → 𝕜 := fun j m ↦
    if j ≤ m then eF Q c M j * (w ^ m / apoch c Q 0 (m - j)) else 0
  have hf : ∀ j ∈ range (M + 1), HasSum (f j) (eF Q c M j * w ^ j * Fs Q c w) := by
    intro j _
    rw [← hasSum_nat_add_iff' j]
    have h0 : ∑ i ∈ range j, f j i = 0 :=
      sum_eq_zero fun i hi ↦ by simp [f, show ¬ j ≤ i by have := mem_range.1 hi; omega]
    rw [h0, sub_zero]
    have := hG.mul_left (eF Q c M j * w ^ j)
    refine this.congr_fun fun n ↦ ?_
    simp only [f, ite_eq_left (show j ≤ n + j by omega), Nat.add_sub_cancel, pow_add]; ring
  have hQG := hasSum_sum hf
  rw [← sum_mul] at hQG
  have hP : HasSum (fun m ↦ if m < M + 1 then pF Q c M m * w ^ m else 0) (PF Q c M w) := by
    have : HasSum (fun m ↦ if m < M + 1 then pF Q c M m * w ^ m else 0)
        (∑ m ∈ range (M + 1), if m < M + 1 then pF Q c M m * w ^ m else 0) :=
      hasSum_sum_of_ne_finset_zero (fun m hm ↦ by simp only [mem_range] at hm; simp [hm])
    rw [PF]; convert this using 1
    exact sum_congr rfl fun m hm ↦ by simp [mem_range.1 hm]
  have hD := hQG.sub hP
  have hcoef : ∀ m, ∑ j ∈ range (M + 1), f j m -
      (if m < M + 1 then pF Q c M m * w ^ m else 0) =
      if m < M + 1 then 0 else rF Q c M m / apoch c Q 0 m * w ^ m := by
    intro m
    simp only [f]
    rw [← sum_filter]
    split_ifs with hm
    · rw [show (range (M + 1)).filter (· ≤ m) = range (m + 1) by
        ext j; simp only [mem_filter, mem_range]; omega, pF, sum_mul, sub_eq_zero]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
      rw [eF_split Q c hj' (by omega)]
      have := hne 0 (m - j)
      field_simp
    · rw [filter_true_of_mem fun j hj ↦ by have := mem_range.1 hj; omega, sub_zero, rF,
        sum_div, sum_mul]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have hsplit : apoch c Q 0 m = apoch c Q 0 (m - j) * apoch c Q (m - j) j := by
        have := apoch_add c Q 0 (m - j) j
        rwa [zero_add, Nat.sub_add_cancel (by omega)] at this
      have h1 := hne 0 (m - j)
      have h2 := hne (m - j) j
      rw [hsplit]
      field_simp
  simp_rw [hcoef] at hD
  have h0 : ∑ i ∈ range (M + 1),
      (if i < M + 1 then (0 : 𝕜) else rF Q c M i / apoch c Q 0 i * w ^ i) = 0 :=
    sum_eq_zero fun i hi ↦ ite_eq_left (mem_range.1 hi)
  rw [← hasSum_nat_add_iff' (M + 1), h0, sub_zero] at hD
  have h1 : ∑ n ∈ range M, (if n + (M + 1) < M + 1 then (0 : 𝕜) else
      rF Q c M (n + (M + 1)) / apoch c Q 0 (n + (M + 1)) * w ^ (n + (M + 1))) = 0 :=
    sum_eq_zero fun n hn ↦ by
      have := mem_range.1 hn
      rw [ite_eq_right (by omega), rF_eq Q c (by omega), ite_eq_left (by omega), zero_div,
        zero_mul]
  rw [← hasSum_nat_add_iff' M, h1, sub_zero] at hD
  refine hD.congr_fun fun t ↦ ?_
  rw [ite_eq_right (by omega), fr243_term, show t + M + (M + 1) = 2 * M + 1 + t by omega]

lemma fr243_RF_eq (M : ℕ) {w : 𝕜} (hw : ‖w‖ ≤ 1 / 2) :
    RF Q c M w = QF Q c M w * Fs Q c w - PF Q c M w :=
  (fr243_hasSum_rem hc hQ M hw).tsum_eq

end remainder

/-- **v243 Lemma P328 (b1)**: `B_{M,k} F_c(z) − A_{M,k} = W_k R_M(Q^k z)` for `c = aQ`.
[formalises: v243 Lemma P328 (b1, remainder)] -/
theorem BF_Fs_sub_AF {Q a z : 𝕜} (hc : ‖a * Q‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2)
    (hz : ‖z‖ ≤ 1 / 2) (M k : ℕ) :
    BF Q a z M k * Fs Q (a * Q) z - AF Q a z M k = WF a k * RF Q (a * Q) M (Q ^ k * z) := by
  have hzi : ∀ i, ‖Q ^ i * z‖ ≤ 1 / 2 := fun i ↦ by
    rw [norm_mul, norm_pow]
    have : ‖Q‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
    nlinarith [norm_nonneg z, pow_nonneg (norm_nonneg Q) i]
  set g : ℕ → 𝕜 := fun i ↦ Fs Q (a * Q) (Q ^ i * z)
  have hg : ∀ i, (1 - Q ^ i * z) * g i = (1 - a) + a * g (i + 1) := by
    intro i
    have h := fr243_Fs_func hc hQ (hzi i)
    rw [show Q * (Q ^ i * z) = Q ^ (i + 1) * z by ring] at h
    exact h
  have hit := fr243_iterate Q a z g hg k
  simp only [g, pow_zero, one_mul] at hit
  rw [fr243_RF_eq hc hQ M (hzi k), BF, AF]
  linear_combination (-(QF Q (a * Q) M (Q ^ k * z))) * hit

/-! ### The leading term of `R_M(w)` -/

lemma fr243_term_eq (Q c : 𝕜) (M : ℕ) (w : 𝕜) (t : ℕ) :
    fr243_term Q c M w t = (-1) ^ M * c ^ M * Q ^ (M.choose 2 + M ^ 2) * apoch Q Q t M *
      apoch c Q 0 M / apoch c Q 0 (2 * M + 1 + t) * w ^ (2 * M + 1 + t) := by
  rw [fr243_term, rF_eq Q c (by omega), ite_eq_right (by omega),
    show 2 * M + 1 + t - 2 * M - 1 = t by omega]

lemma fr243_apochQ_succ (Q : 𝕜) (M t : ℕ) :
    apoch Q Q (t + 1) M * (1 - Q ^ (t + 1)) = apoch Q Q t M * (1 - Q ^ (t + 1 + M)) := by
  have a1 : apoch Q Q t (M + 1) = apoch Q Q t M * (1 - Q * Q ^ (t + M)) := by
    rw [apoch, prod_range_succ]; rfl
  have a2 : apoch Q Q t (M + 1) = apoch Q Q (t + 1) M * (1 - Q * Q ^ (t + 0)) := by
    rw [apoch, prod_range_succ', apoch]
    congr 1; exact prod_congr rfl fun i _ ↦ by ring_nf
  have b1 : Q * Q ^ (t + M) = Q ^ (t + 1 + M) := by ring
  have b2 : Q * Q ^ (t + 0) = Q ^ (t + 1) := by ring
  rw [b1] at a1; rw [b2] at a2
  rw [← a2, a1]

section ratio

variable {Q c : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2)
include hc hQ

lemma fr243_term_succ (M : ℕ) (w : 𝕜) (t : ℕ) :
    fr243_term Q c M w (t + 1) * (1 - Q ^ (t + 1)) * (1 - c * Q ^ (2 * M + 1 + t)) =
      fr243_term Q c M w t * ((1 - Q ^ (t + 1 + M)) * w) := by
  have hA := fs243_apoch_ne hc hQ 0 (2 * M + 1 + t)
  have hA1 : apoch c Q 0 (2 * M + 1 + (t + 1)) =
      apoch c Q 0 (2 * M + 1 + t) * (1 - c * Q ^ (2 * M + 1 + t)) := by
    rw [show 2 * M + 1 + (t + 1) = 2 * M + 1 + t + 1 by omega, fs243_apoch_succ, zero_add]
  have h1 : 1 - c * Q ^ (2 * M + 1 + t) ≠ 0 := by
    intro h
    apply fs243_apoch_ne hc hQ 0 (2 * M + 1 + (t + 1))
    rw [hA1, h, mul_zero]
  have e1 := fr243_apochQ_succ Q M t
  rw [fr243_term_eq, fr243_term_eq, hA1,
    show 2 * M + 1 + (t + 1) = 2 * M + 1 + t + 1 by omega, pow_succ w (2 * M + 1 + t)]
  set K := (-1) ^ M * c ^ M * Q ^ (M.choose 2 + M ^ 2)
  set A := apoch c Q 0 (2 * M + 1 + t)
  set B := 1 - c * Q ^ (2 * M + 1 + t)
  calc K * apoch Q Q (t + 1) M * apoch c Q 0 M / (A * B) * (w ^ (2 * M + 1 + t) * w) *
        (1 - Q ^ (t + 1)) * B
      = K * apoch c Q 0 M / A * (w ^ (2 * M + 1 + t) * w) *
          (apoch Q Q (t + 1) M * (1 - Q ^ (t + 1))) * (B / B) := by
        field_simp
    _ = K * apoch Q Q t M * apoch c Q 0 M / A * w ^ (2 * M + 1 + t) *
          ((1 - Q ^ (t + 1 + M)) * w) := by
        rw [div_self h1, e1]; ring

/-- Each term of `R_M(w)` is at most `1/3` of the previous one (`M ≥ 1`, `‖w‖ ≤ 1/8`). -/
lemma fr243_term_succ_le {M : ℕ} (hM : 1 ≤ M) {w : 𝕜} (hw : ‖w‖ ≤ 1 / 8) (t : ℕ) :
    ‖fr243_term Q c M w (t + 1)‖ ≤ ‖fr243_term Q c M w t‖ / 3 := by
  have h := congrArg norm (fr243_term_succ hc hQ M w t)
  simp only [norm_mul] at h
  have hq1 : ‖Q ^ (t + 1)‖ ≤ 1 / 2 := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)).trans hQ
  have hq2 : ‖Q ^ (t + 1 + M)‖ ≤ 1 / 4 := by
    rw [norm_pow]
    calc ‖Q‖ ^ (t + 1 + M) ≤ ‖Q‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) (by linarith)
          (by omega)
      _ ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hQ 2
      _ = 1 / 4 := by norm_num
  have hq3 : ‖c * Q ^ (2 * M + 1 + t)‖ ≤ 1 / 16 := by
    have := fr243_norm_cQ_le hc hQ 0 (2 * M + 1 + t)
    rw [zero_add] at this
    refine this.trans ?_
    calc (1 / 2 : ℝ) ^ (2 * M + 1 + t + 1) ≤ (1 / 2) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 16 := by norm_num
  have n1 : 1 / 2 ≤ ‖1 - Q ^ (t + 1)‖ := by
    have := norm_sub_norm_le (1 : 𝕜) (Q ^ (t + 1)); rw [norm_one] at this; linarith
  have n2 : 15 / 16 ≤ ‖1 - c * Q ^ (2 * M + 1 + t)‖ := by
    have := norm_sub_norm_le (1 : 𝕜) (c * Q ^ (2 * M + 1 + t)); rw [norm_one] at this
    linarith
  have n3 : ‖1 - Q ^ (t + 1 + M)‖ ≤ 5 / 4 := by
    have := norm_sub_le (1 : 𝕜) (Q ^ (t + 1 + M)); rw [norm_one] at this; linarith
  set A := ‖fr243_term Q c M w (t + 1)‖
  set B := ‖fr243_term Q c M w t‖
  have hA := norm_nonneg (fr243_term Q c M w (t + 1))
  have hB := norm_nonneg (fr243_term Q c M w t)
  have hX : ‖1 - Q ^ (t + 1 + M)‖ * ‖w‖ ≤ 5 / 32 := by
    calc ‖1 - Q ^ (t + 1 + M)‖ * ‖w‖ ≤ 5 / 4 * (1 / 8) :=
          mul_le_mul n3 hw (norm_nonneg _) (by norm_num)
      _ = 5 / 32 := by norm_num
  have hY : A * (15 / 32) ≤ A * ‖1 - Q ^ (t + 1)‖ * ‖1 - c * Q ^ (2 * M + 1 + t)‖ := by
    have := mul_le_mul n1 n2 (by norm_num) (norm_nonneg _)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hX hB]

lemma fr243_term_le_geom {M : ℕ} (hM : 1 ≤ M) {w : 𝕜} (hw : ‖w‖ ≤ 1 / 8) :
    ∀ t, ‖fr243_term Q c M w t‖ ≤ ‖fr243_term Q c M w 0‖ * (1 / 3) ^ t
  | 0 => by simp
  | t + 1 => by
    have ih := fr243_term_le_geom hM hw t
    have h1 := fr243_term_succ_le hc hQ hM hw t
    rw [pow_succ]; linarith

/-- `‖R_M(w) − T_0‖ ≤ ‖T_0‖/2` for `M ≥ 1`, `‖w‖ ≤ 1/8`. -/
lemma fr243_RF_bounds {M : ℕ} (hM : 1 ≤ M) {w : 𝕜} (hw : ‖w‖ ≤ 1 / 8) :
    ‖RF Q c M w - fr243_term Q c M w 0‖ ≤ ‖fr243_term Q c M w 0‖ / 2 := by
  have hR' : HasSum (fr243_term Q c M w) (RF Q c M w) := by
    rw [fr243_RF_eq hc hQ M (by linarith)]; exact fr243_hasSum_rem hc hQ M (by linarith)
  have hR1 := (hasSum_nat_add_iff' 1).2 hR'
  simp only [range_one, sum_singleton] at hR1
  have hg : HasSum (fun t ↦ ‖fr243_term Q c M w 0‖ * (1 / 3) ^ (t + 1))
      (‖fr243_term Q c M w 0‖ / 2) := by
    have := (hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (‖fr243_term Q c M w 0‖ * (1 / 3))
    convert this using 1
    · ext t; ring
    · norm_num; ring
  exact hR1.norm_le_of_bounded hg fun t ↦ fr243_term_le_geom hc hQ hM hw (t + 1)

end ratio

/-- The exponent `E(M, k) = (2δ−1)M + δ(C(M,2) + M²) + (δk+1)(2M+1) + (δ−1)k` of
`‖W_k R_M(Q^k z₀)‖`. -/
def EF (δ M k : ℕ) : ℕ :=
  (2 * δ - 1) * M + δ * (M.choose 2 + M ^ 2) + (δ * k + 1) * (2 * M + 1) + (δ - 1) * k

/-- **v243 Lemma P328 (b1)**: at `‖Q‖ = r^δ`, `‖a‖ = r^{δ−1}`, `‖z‖ = r` (`0 < r ≤ 1/2`,
`δ ≥ 1`), `r^{E}/96 ≤ ‖W_k R_M(Q^k z)‖ ≤ 96 r^{E}` for `M ≥ 1`, `δk ≥ 2`.
[formalises: v243 Lemma P328 (b1, remainder)] -/
theorem WF_RF_bounds {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) {δ : ℕ} (hδ : 1 ≤ δ)
    {Q a z : 𝕜} (hQn : ‖Q‖ = r ^ δ) (han : ‖a‖ = r ^ (δ - 1)) (hzn : ‖z‖ = r)
    {M k : ℕ} (hM : 1 ≤ M) (hk : 2 ≤ δ * k) :
    r ^ EF δ M k / 96 ≤ ‖WF a k * RF Q (a * Q) M (Q ^ k * z)‖ ∧
      ‖WF a k * RF Q (a * Q) M (Q ^ k * z)‖ ≤ 96 * r ^ EF δ M k := by
  have hr1 : r ≤ 1 := by linarith
  have hQ : ‖Q‖ ≤ 1 / 2 := by
    rw [hQn]; exact (pow_le_of_le_one hr0.le hr1 (by omega)).trans hr
  set c := a * Q with hcdef
  have hcn : ‖c‖ = r ^ (2 * δ - 1) := by
    rw [hcdef, norm_mul, han, hQn, ← pow_add, show δ - 1 + δ = 2 * δ - 1 by omega]
  have hc : ‖c‖ ≤ 1 / 2 := by
    rw [hcn]; exact (pow_le_of_le_one hr0.le hr1 (by omega)).trans hr
  set w := Q ^ k * z with hwdef
  have hwn : ‖w‖ = r ^ (δ * k + 1) := by
    rw [hwdef, norm_mul, norm_pow, hQn, hzn, ← pow_mul, pow_succ]
  have hw : ‖w‖ ≤ 1 / 8 := by
    rw [hwn]
    calc r ^ (δ * k + 1) ≤ r ^ 3 := pow_le_pow_of_le_one hr0.le hr1 (by omega)
      _ ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hr0.le hr 3
      _ = 1 / 8 := by norm_num
  have hRb := fr243_RF_bounds hc hQ hM hw
  set T := fr243_term Q c M w 0
  set R := RF Q c M w
  have hR1 : ‖T‖ / 2 ≤ ‖R‖ := by
    have := norm_sub_norm_le T R; rw [norm_sub_rev] at this; linarith
  have hR2 : ‖R‖ ≤ 3 / 2 * ‖T‖ := by
    have := norm_sub_norm_le R T; linarith
  -- the size of `T_0`
  have hP1 := fs243_norm_apoch_ge hQ hQ 0 M
  have hP3 := fr243_norm_apoch_le hQ hQ 0 M
  have hC1 := fs243_norm_apoch_ge hc hQ 0 M
  have hC3 := fr243_norm_apoch_le hc hQ 0 M
  have hA1 := fs243_norm_apoch_ge hc hQ 0 (2 * M + 1)
  have hA3 := fr243_norm_apoch_le hc hQ 0 (2 * M + 1)
  set ρ := ‖apoch Q Q 0 M‖ * ‖apoch c Q 0 M‖ / ‖apoch c Q 0 (2 * M + 1)‖
  have hApos : 0 < ‖apoch c Q 0 (2 * M + 1)‖ := by linarith
  have hρ1 : 1 / 48 ≤ ρ := by
    rw [le_div_iff₀ hApos]; nlinarith
  have hρ3 : ρ ≤ 36 := by
    rw [div_le_iff₀ hApos]; nlinarith
  set N := ‖c‖ ^ M * ‖Q‖ ^ (M.choose 2 + M ^ 2) * ‖w‖ ^ (2 * M + 1)
  have hT : ‖T‖ = ρ * N := by
    simp only [T, fr243_term_eq, add_zero, norm_mul, norm_div, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, ρ, N]
    ring
  have hE : ‖a‖ ^ k * N = r ^ EF δ M k := by
    simp only [N, hcn, hQn, hwn, han, ← pow_mul, ← pow_add, EF]
    congr 1; ring
  have hN : 0 ≤ N := by positivity
  have hak : 0 ≤ ‖a‖ ^ k := by positivity
  have hEp := pow_pos hr0 (EF δ M k)
  rw [norm_mul, WF, norm_pow]
  constructor
  · calc r ^ EF δ M k / 96 = ‖a‖ ^ k * N / 96 := by rw [hE]
      _ ≤ ‖a‖ ^ k * (ρ * N / 2) := by
          have := mul_nonneg hak hN; nlinarith
      _ ≤ ‖a‖ ^ k * ‖R‖ := by rw [← hT]; exact mul_le_mul_of_nonneg_left hR1 hak
  · calc ‖a‖ ^ k * ‖R‖ ≤ ‖a‖ ^ k * (3 / 2 * (ρ * N)) := by
          rw [← hT]; exact mul_le_mul_of_nonneg_left hR2 hak
      _ ≤ 96 * (‖a‖ ^ k * N) := by have := mul_nonneg hak hN; nlinarith
      _ = 96 * r ^ EF δ M k := by rw [hE]

/-- `E(M, M) = (7δ/2)(M² + M) + 1`. -/
lemma fr243_EF_cast {δ : ℕ} (hδ : 1 ≤ δ) (M : ℕ) :
    (EF δ M M : ℝ) = 7 * δ / 2 * ((M : ℝ) ^ 2 + M) + 1 := by
  have h1 : ((2 * δ - 1 : ℕ) : ℝ) = 2 * δ - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : ((δ - 1 : ℕ) : ℝ) = δ - 1 := by rw [Nat.cast_sub hδ]; push_cast; ring
  simp only [EF]
  push_cast
  rw [h1, h2, Nat.cast_choose_two]
  ring

/-- `E(M, M)/M² → 7δ/2`. -/
lemma tendsto_EF {δ : ℕ} (hδ : 1 ≤ δ) :
    Tendsto (fun M : ℕ ↦ (EF δ M M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (7 * δ / 2)) := by
  have hs : Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hs).const_mul (7 * (δ : ℝ) / 2) |>.add
    (hs.pow 2)
  simp only [add_zero, mul_one, zero_pow two_ne_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [fr243_EF_cast hδ]
  field_simp

/-! ### `‖B_{M,k}‖` -/

/-- `‖B_{M,k}‖ ≤ 576 (M + 1)` for `‖aQ‖, ‖Q‖, ‖z‖ ≤ 1/2`.
[formalises: v243 Lemma P328 (b1, remainder)] -/
theorem norm_BF_le {Q a z : 𝕜} (hc : ‖a * Q‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2) (hz : ‖z‖ ≤ 1 / 2)
    (M k : ℕ) : ‖BF Q a z M k‖ ≤ 576 * (M + 1) := by
  have hV : ‖VF Q z k‖ ≤ 3 := fr243_norm_apoch_le hz hQ 0 k
  set w := Q ^ k * z
  have hw : ‖w‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    have : ‖Q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
    nlinarith [norm_nonneg z, pow_nonneg (norm_nonneg Q) k]
  have he : ∀ j ∈ range (M + 1), ‖eF Q (a * Q) M j * w ^ j‖ ≤ 192 := fun j _ ↦ by
    have h1 := fr243_norm_qbin_le hQ M j
    have h2 := fr243_norm_apoch_le hc hQ 0 (2 * M - j)
    have h3 : ‖Q‖ ^ (j.choose 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
    have h4 : ‖w‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
    rw [eF]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc ‖Q‖ ^ (j.choose 2) * ‖qbin Q M j‖ * ‖apoch (a * Q) Q 0 (2 * M - j)‖ * ‖w‖ ^ j
        ≤ 1 * 64 * 3 * 1 := by gcongr
      _ = 192 := by norm_num
  have hQF : ‖QF Q (a * Q) M w‖ ≤ 192 * (M + 1) := by
    unfold QF
    refine (norm_sum_le _ _).trans ((sum_le_sum he).trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  rw [BF, norm_mul]
  have : (0 : ℝ) ≤ M := M.cast_nonneg
  nlinarith [norm_nonneg (QF Q (a * Q) M w), norm_nonneg (VF Q z k)]

/-! ### Ring maps and the integer polynomials of `f` and `ω` -/

section map

variable {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')

lemma map_eF (Q c : R) (M j : ℕ) : f (eF Q c M j) = eF (f Q) (f c) M j := by
  simp [eF, map_qbin, map_apoch]

lemma map_pF (Q c : R) (M m : ℕ) : f (pF Q c M m) = pF (f Q) (f c) M m := by
  simp [pF, map_qbin, map_apoch]

lemma map_QF (Q c z : R) (M : ℕ) : f (QF Q c M z) = QF (f Q) (f c) M (f z) := by
  simp [QF, map_eF]

lemma map_PF (Q c z : R) (M : ℕ) : f (PF Q c M z) = PF (f Q) (f c) M (f z) := by
  simp [PF, map_pF]

lemma map_WF (a : R) (k : ℕ) : f (WF a k) = WF (f a) k := by simp [WF]

lemma map_UF (Q a z : R) : ∀ k, f (UF Q a z k) = UF (f Q) (f a) (f z) k
  | 0 => by simp [UF]
  | k + 1 => by simp [UF, map_WF, map_UF Q a z k]

lemma map_VF (Q z : R) (k : ℕ) : f (VF Q z k) = VF (f Q) (f z) k := by simp [VF, map_apoch]

lemma map_BF (Q a z : R) (M k : ℕ) : f (BF Q a z M k) = BF (f Q) (f a) (f z) M k := by
  simp [BF, map_QF, map_VF]

lemma map_AF (Q a z : R) (M k : ℕ) : f (AF Q a z M k) = AF (f Q) (f a) (f z) M k := by
  simp [AF, map_QF, map_PF, map_WF, map_UF]

end map

open Polynomial in
/-- The integer polynomials of the case `f` (`Q = q`, `a = −1`, `z₀ = −q`) at `q = x`. -/
lemma eval_BF_AF_f (x : 𝕜) (M k : ℕ) :
    (BF (X : ℤ[X]) (-1) (-X) M k).eval₂ (Int.castRingHom 𝕜) x = BF x (-1) (-x) M k ∧
      (AF (X : ℤ[X]) (-1) (-X) M k).eval₂ (Int.castRingHom 𝕜) x = AF x (-1) (-x) M k := by
  have h1 := map_BF (eval₂RingHom (Int.castRingHom 𝕜) x) X (-1) (-X) M k
  have h2 := map_AF (eval₂RingHom (Int.castRingHom 𝕜) x) X (-1) (-X) M k
  simp only [coe_eval₂RingHom, eval₂_X, eval₂_neg, eval₂_one] at h1 h2
  exact ⟨h1, h2⟩

open Polynomial in
/-- The integer polynomials of the case `ω` (`Q = q²`, `a = q`, `z₀ = q`) at `q = x`. -/
lemma eval_BF_AF_w (x : 𝕜) (M k : ℕ) :
    (BF ((X : ℤ[X]) ^ 2) X X M k).eval₂ (Int.castRingHom 𝕜) x = BF (x ^ 2) x x M k ∧
      (AF ((X : ℤ[X]) ^ 2) X X M k).eval₂ (Int.castRingHom 𝕜) x = AF (x ^ 2) x x M k := by
  have h1 := map_BF (eval₂RingHom (Int.castRingHom 𝕜) x) (X ^ 2) X X M k
  have h2 := map_AF (eval₂RingHom (Int.castRingHom 𝕜) x) (X ^ 2) X X M k
  simp only [coe_eval₂RingHom, eval₂_X, eval₂_X_pow] at h1 h2
  exact ⟨h1, h2⟩

end MockTheta.V243
