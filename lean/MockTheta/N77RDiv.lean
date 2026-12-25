module

public import QSeries.Analytic.FalseThetaAnalytic
public import QSeries.Analytic.EulerSwap
public import QSeries.Analytic.QPochhammerHolo
public import QSeries.AppellLerch.PsiProduct
import Mathlib.Tactic

/-!
# v166 Theorem 158, side remarks: the shifted family `Φ(e − 2j)` for `|q| < 1`

`H(w) = Σ_{n≥0} q^{n²}wⁿ/(−q)_n`, so that `Φ(2k) = H(q^k)` for all `k ∈ ℤ` (`f₀ = H(1)`,
`f₁ = H(q)`). Results, for `0 < |q| < 1`:

* `n77_rr_H_add`: `H(w) + H(qw) = 2 + qw·H(q²w)` (Lemma P156 for the whole family);
* `n77_rr_laurent`: `Φ(2k) = α_k·f₀ + β_k·f₁ + γ_k` with Laurent polynomials `α_k, β_k, γ_k` in
  `q` (integer coefficients, independent of `q`), for every `k ∈ ℤ`;
* `n77_rr_not_tendsto`: `Φ(−2n) = H(q^{−n})` does not tend to `0` as `n → ∞`;
* `n77_rr_diverge`: hence the series `Σ_{j≥1}(−q)_{j−1}q^{j(1−r)}Φ(e − 2j)` of class `(1, 1, 2)`
  diverges for every `r ≥ 1`, even `e ≥ 0` and `0 < |q| < 1`: its terms do not tend to `0`.

The proof of the third item: the sequence `u_m = H(q^m)` satisfies
`u_m + u_{m+1} = 2 + q^{m+1}u_{m+2}`. So does `v_m = Σ_{i≥0} c_i q^{−m(i+1)}` with
`c_i = −2q^{(i+1)(i+2)/2}(−q)_i` (the solution as a series in `1/w`, which is the part
`−Σ_{n<0} q^{n²}wⁿ/(−q)_n` of the bilateral series), and `v_m → 0` as `m → −∞`. A solution of
the homogeneous equation that tends to `0` at `−∞` vanishes, so `u_m → 0` at `−∞` would give
`u = v`. But `u_m → 1` as `m → +∞`, while `q^{m(m−1)/2}v_m → −4(−q)_∞ψ(q) ≠ 0`
(`ψ(q) = Σ q^{n(n+1)/2} = (q²; q²)_∞/(q; q²)_∞`).
-/

@[expose] public section

open Finset Filter Topology QSeries.Analytic

noncomputable section

namespace MockTheta.N77

/-! ### The function `H` -/

/-- The terms `q^{n²}wⁿ/(−q)_n` of `H`. -/
def n77_rr_Ht (q w : ℂ) (n : ℕ) : ℂ := q ^ (n ^ 2) * w ^ n / qPochhammer (-q) q n

/-- `H(w) = Σ_{n≥0} q^{n²}wⁿ/(−q)_n`; `Φ(2k) = H(q^k)`. -/
def n77_rr_H (q w : ℂ) : ℂ := ∑' n : ℕ, n77_rr_Ht q w n

/-- `u_m = H(q^m) = Φ(2m)`, `m ∈ ℤ`. -/
def n77_rr_u (q : ℂ) (m : ℤ) : ℂ := n77_rr_H q (q ^ m)

lemma n77_rr_poch_succ (q : ℂ) (n : ℕ) :
    qPochhammer (-q) q (n + 1) = qPochhammer (-q) q n * (1 + q ^ (n + 1)) := by
  rw [qPochhammer, prod_range_succ, ← qPochhammer]; ring

lemma n77_rr_poch_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : qPochhammer (-q) q n ≠ 0 := by
  intro h
  have h1 := norm_negPoch_ge hq n
  rw [h, norm_zero] at h1
  have : 0 < (1 - ‖q‖) ^ n := pow_pos (by linarith) n
  linarith

lemma n77_rr_norm_Ht_le {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) (n : ℕ) :
    ‖n77_rr_Ht q w n‖ ≤ ‖q‖ ^ n.choose 2 * (‖w‖ / (1 - ‖q‖)) ^ n := by
  have h1 : 0 < 1 - ‖q‖ := by linarith
  have hP := norm_negPoch_ge hq n
  have hP0 : 0 < (1 - ‖q‖) ^ n := pow_pos h1 n
  rw [n77_rr_Ht, norm_div, norm_mul, norm_pow, norm_pow, div_pow]
  have hc : ‖q‖ ^ (n ^ 2) ≤ ‖q‖ ^ n.choose 2 :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le
      (Nat.choose_le_pow n 2)
  calc ‖q‖ ^ (n ^ 2) * ‖w‖ ^ n / ‖qPochhammer (-q) q n‖
      ≤ ‖q‖ ^ n.choose 2 * ‖w‖ ^ n / (1 - ‖q‖) ^ n := by gcongr
    _ = _ := by ring

lemma n77_rr_summable_Ht {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) : Summable (n77_rr_Ht q w) :=
  Summable.of_norm_bounded
    (summable_pow_choose_two_mul_pow_of_nonneg (norm_nonneg q) hq (‖w‖ / (1 - ‖q‖)))
    (n77_rr_norm_Ht_le hq w)

lemma n77_rr_Ht_zero (q w : ℂ) : n77_rr_Ht q w 0 = 1 := by
  simp [n77_rr_Ht, qPochhammer]

lemma n77_rr_Ht_succ_add {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) (n : ℕ) :
    n77_rr_Ht q w (n + 1) + n77_rr_Ht q (q * w) (n + 1) = q * w * n77_rr_Ht q (q ^ 2 * w) n := by
  have hP := n77_rr_poch_ne_zero hq n
  have h1 : (1 + q ^ (n + 1)) ≠ 0 := by
    intro h
    have : ‖q ^ (n + 1)‖ = 1 := by
      rw [show q ^ (n + 1) = -1 by linear_combination h, norm_neg, norm_one]
    rw [norm_pow] at this
    have : ‖q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
    linarith
  simp only [n77_rr_Ht, n77_rr_poch_succ]
  field_simp
  ring

/-- **Lemma P156** for the whole family: `H(w) + H(qw) = 2 + qw·H(q²w)`. -/
theorem n77_rr_H_add {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) :
    n77_rr_H q w + n77_rr_H q (q * w) = 2 + q * w * n77_rr_H q (q ^ 2 * w) := by
  unfold n77_rr_H
  rw [(n77_rr_summable_Ht hq w).tsum_eq_zero_add, (n77_rr_summable_Ht hq (q * w)).tsum_eq_zero_add,
    n77_rr_Ht_zero, n77_rr_Ht_zero, ← tsum_mul_left]
  have hs1 := (summable_nat_add_iff 1).2 (n77_rr_summable_Ht hq w)
  have hs2 := (summable_nat_add_iff 1).2 (n77_rr_summable_Ht hq (q * w))
  have e := (hs1.tsum_add hs2).symm
  simp only [n77_rr_Ht_succ_add hq] at e
  rw [← e]; ring

lemma n77_rr_zpow_succ {q : ℂ} (hq0 : q ≠ 0) (m : ℤ) : q * q ^ m = q ^ (m + 1) := by
  rw [zpow_add_one₀ hq0]; ring

/-- `u_m + u_{m+1} = 2 + q^{m+1}u_{m+2}`. -/
theorem n77_rr_u_rec {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    n77_rr_u q m + n77_rr_u q (m + 1) = 2 + q ^ (m + 1) * n77_rr_u q (m + 2) := by
  have h := n77_rr_H_add hq (q ^ m)
  unfold n77_rr_u
  rw [n77_rr_zpow_succ hq0] at h
  rw [h, show q ^ 2 * q ^ m = q ^ (m + 2) by
    rw [zpow_add₀ hq0, zpow_two]; ring]

/-- `‖H(w) − 1‖ ≤ 2‖w‖/(1 − ‖q‖)` for `‖w‖ ≤ (1 − ‖q‖)/2`. -/
lemma n77_rr_H_sub_one_le {q : ℂ} (hq : ‖q‖ < 1) {w : ℂ} (hw : ‖w‖ ≤ (1 - ‖q‖) / 2) :
    ‖n77_rr_H q w - 1‖ ≤ 2 * (‖w‖ / (1 - ‖q‖)) := by
  have h1 : 0 < 1 - ‖q‖ := by linarith
  set x := ‖w‖ / (1 - ‖q‖) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by rw [hx, div_le_iff₀ h1]; linarith
  have hg : Summable fun n : ℕ ↦ x ^ (n + 1) :=
    (summable_geometric_of_lt_one hx0 (by linarith)).mul_left x |>.congr fun n ↦ by ring
  have hb : ∀ n : ℕ, ‖n77_rr_Ht q w (n + 1)‖ ≤ x ^ (n + 1) := fun n ↦
    (n77_rr_norm_Ht_le hq w (n + 1)).trans
      (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le))
  unfold n77_rr_H
  rw [(n77_rr_summable_Ht hq w).tsum_eq_zero_add, n77_rr_Ht_zero, add_sub_cancel_left]
  refine (tsum_of_norm_bounded hg.hasSum hb).trans ?_
  rw [show (fun n : ℕ ↦ x ^ (n + 1)) = fun n ↦ x * x ^ n from funext fun n ↦ by ring,
    tsum_mul_left, tsum_geometric_of_lt_one hx0 (by linarith)]
  rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
  nlinarith

/-- `u_m → 1` as `m → +∞`. -/
theorem n77_rr_u_tendsto_one {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ ↦ n77_rr_u q n) atTop (𝓝 1) := by
  have h1 : 0 < 1 - ‖q‖ := by linarith
  have hp : Tendsto (fun n : ℕ ↦ ‖q‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun n : ℕ ↦ 2 * (‖q‖ ^ n / (1 - ‖q‖))) atTop (𝓝 0) := by
    simpa using (hp.div_const (1 - ‖q‖)).const_mul 2
  refine squeeze_zero_norm' ?_ hb
  have hev : ∀ᶠ n : ℕ in atTop, ‖q‖ ^ n ≤ (1 - ‖q‖) / 2 :=
    hp.eventually (ge_mem_nhds (by linarith))
  filter_upwards [hev] with n hn
  rw [norm_norm]
  have hw : ‖q ^ (n : ℤ)‖ = ‖q‖ ^ n := by rw [zpow_natCast, norm_pow]
  have := n77_rr_H_sub_one_le hq (w := q ^ (n : ℤ)) (by rw [hw]; exact hn)
  rwa [hw] at this

/-! ### The solution `v` as a series in `1/w` -/

/-- `c₀ = −2q`, `c_{i+1} = q^{i+2}(1 + q^{i+1})c_i`; so `c_i = −2q^{(i+1)(i+2)/2}(−q)_i`. -/
def n77_rr_c (q : ℂ) : ℕ → ℂ
  | 0 => -2 * q
  | i + 1 => q ^ (i + 2) * (1 + q ^ (i + 1)) * n77_rr_c q i

/-- The terms `c_i q^{−m(i+1)}` of `v_m`. -/
def n77_rr_vt (q : ℂ) (m : ℤ) (i : ℕ) : ℂ := n77_rr_c q i * q ^ (-m * ((i : ℤ) + 1))

/-- `v_m = Σ_{i≥0} c_i q^{−m(i+1)}`, the value at `w = q^m` of `−Σ_{n<0} q^{n²}wⁿ/(−q)_n`. -/
def n77_rr_v (q : ℂ) (m : ℤ) : ℂ := ∑' i : ℕ, n77_rr_vt q m i

lemma n77_rr_choose_succ (n : ℕ) : (n + 1).choose 2 = n + n.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]

lemma n77_rr_choose_two_mul (n : ℕ) : (((n + 1).choose 2 : ℕ) : ℤ) * 2 = (n + 1) * n := by
  have h : (n + 1).choose 2 * 2 = (n + 1) * n := by
    rw [Nat.choose_two_right, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self _)]; simp
  exact_mod_cast h

lemma n77_rr_c_eq (q : ℂ) (i : ℕ) :
    n77_rr_c q i = -2 * q ^ ((i + 2).choose 2) * qPochhammer (-q) q i := by
  induction i with
  | zero => simp [n77_rr_c, qPochhammer]
  | succ i ih =>
    rw [n77_rr_c, ih, n77_rr_poch_succ, show i + 1 + 2 = (i + 2) + 1 by ring,
      n77_rr_choose_succ (i + 2), pow_add]
    ring

lemma n77_rr_norm_c_le {q : ℂ} (hq : ‖q‖ < 1) (i : ℕ) :
    ‖n77_rr_c q i‖ ≤ 2 * Real.exp (‖q‖ / (1 - ‖q‖)) * ‖q‖ ^ i.choose 2 := by
  rw [n77_rr_c_eq, norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_ofNat]
  have hP := norm_qPochhammer_le (-q) hq i
  rw [norm_neg] at hP
  have hc : ‖q‖ ^ (i + 2).choose 2 ≤ ‖q‖ ^ i.choose 2 :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.choose_le_choose 2 (by omega))
  calc 2 * ‖q‖ ^ (i + 2).choose 2 * ‖qPochhammer (-q) q i‖
      ≤ 2 * ‖q‖ ^ i.choose 2 * Real.exp (‖q‖ / (1 - ‖q‖)) := by gcongr
    _ = _ := by ring

lemma n77_rr_summable_c {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun i : ℕ ↦ 2 * Real.exp (‖q‖ / (1 - ‖q‖)) * ‖q‖ ^ i.choose 2 :=
  ((summable_pow_choose_two_mul_pow_of_nonneg (norm_nonneg q) hq 1).congr
    fun i ↦ by simp).mul_left _

lemma n77_rr_norm_zpow_neg_mul {q : ℂ} (m : ℤ) (i : ℕ) :
    ‖q ^ (-m * ((i : ℤ) + 1))‖ = ‖q‖ ^ (-m) * (‖q‖ ^ (-m)) ^ i := by
  rw [norm_zpow, zpow_mul, ← pow_succ']
  norm_cast

lemma n77_rr_summable_vt {q : ℂ} (hq : ‖q‖ < 1) (m : ℤ) : Summable (n77_rr_vt q m) := by
  set R := ‖q‖ ^ (-m)
  have hR : 0 ≤ R := zpow_nonneg (norm_nonneg q) _
  refine Summable.of_norm_bounded (g := fun i ↦ 2 * Real.exp (‖q‖ / (1 - ‖q‖)) * R *
    (‖q‖ ^ i.choose 2 * R ^ i))
    ((summable_pow_choose_two_mul_pow_of_nonneg (norm_nonneg q) hq R).mul_left _) fun i ↦ ?_
  rw [n77_rr_vt, norm_mul, n77_rr_norm_zpow_neg_mul]
  have := n77_rr_norm_c_le hq i
  calc ‖n77_rr_c q i‖ * (R * R ^ i)
      ≤ 2 * Real.exp (‖q‖ / (1 - ‖q‖)) * ‖q‖ ^ i.choose 2 * (R * R ^ i) := by gcongr
    _ = _ := by ring

lemma n77_rr_vt_add {q : ℂ} (hq0 : q ≠ 0) (m : ℤ) (i : ℕ) :
    n77_rr_vt q m i + n77_rr_vt q (m + 1) i = q ^ (m + 1) * n77_rr_vt q (m + 2) (i + 1) := by
  have e1 : q ^ (-m * ((i : ℤ) + 1)) = q ^ (i + 1) * q ^ (-(m + 1) * ((i : ℤ) + 1)) := by
    rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; push_cast; ring
  have e2 : q ^ (m + 1) * q ^ (i + 2) * q ^ (-(m + 2) * (((i + 1 : ℕ) : ℤ) + 1)) =
      q ^ (-(m + 1) * ((i : ℤ) + 1)) := by
    rw [← zpow_natCast, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; push_cast; ring
  simp only [n77_rr_vt, n77_rr_c]
  rw [e1, ← e2]
  ring

/-- `v_m + v_{m+1} = 2 + q^{m+1}v_{m+2}`. -/
theorem n77_rr_v_rec {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    n77_rr_v q m + n77_rr_v q (m + 1) = 2 + q ^ (m + 1) * n77_rr_v q (m + 2) := by
  unfold n77_rr_v
  rw [← (n77_rr_summable_vt hq m).tsum_add (n77_rr_summable_vt hq (m + 1)),
    (n77_rr_summable_vt hq (m + 2)).tsum_eq_zero_add]
  simp only [n77_rr_vt_add hq0]
  rw [tsum_mul_left, mul_add]
  have h0 : q ^ (m + 1) * n77_rr_vt q (m + 2) 0 = -2 := by
    simp only [n77_rr_vt, n77_rr_c]
    have : q ^ (m + 1) * q * q ^ (-(m + 2) * (((0 : ℕ) : ℤ) + 1)) = 1 := by
      rw [← zpow_add_one₀ hq0, ← zpow_add₀ hq0]; push_cast; ring_nf; exact zpow_zero q
    linear_combination (-2) * this
  rw [h0]; ring

/-- `v_m → 0` as `m → −∞`. -/
theorem n77_rr_v_tendsto_zero {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ ↦ n77_rr_v q (-n)) atTop (𝓝 0) := by
  set K := ∑' i : ℕ, ‖n77_rr_c q i‖
  have hK : Summable fun i ↦ ‖n77_rr_c q i‖ :=
    (n77_rr_summable_c hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (n77_rr_norm_c_le hq)
  have hp : Tendsto (fun n : ℕ ↦ ‖q‖ ^ n * K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const K
  refine squeeze_zero_norm (fun n ↦ ?_) hp
  refine tsum_of_norm_bounded (hK.hasSum.mul_left (‖q‖ ^ n)) fun i ↦ ?_
  rw [n77_rr_vt, norm_mul, mul_comm]
  gcongr
  rw [neg_neg, show ((n : ℤ) * ((i : ℤ) + 1)) = ((n * (i + 1) : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_right n (by omega))

/-! ### Uniqueness of the solution that tends to `0` at `−∞` -/

/-- A solution of `e_m + e_{m+1} = q^{m+1}e_{m+2}` (`0 < |q| < 1`) with `e_m → 0` as `m → −∞`
vanishes. -/
theorem n77_rr_eq_zero_of_rec {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {e : ℤ → ℂ}
    (he : ∀ m, e m + e (m + 1) = q ^ (m + 1) * e (m + 2))
    (hlim : Tendsto (fun n : ℕ ↦ e (-n)) atTop (𝓝 0)) (m : ℤ) : e m = 0 := by
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ‖q‖ ^ K ≤ 1 / 2 :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  -- one step to the right does not increase `μ`
  set μ : ℤ → ℝ := fun m ↦ max ‖e m‖ ‖e (m + 1)‖ with hμ
  have hstep : ∀ m : ℤ, m + 1 ≤ -K → μ (m + 1) ≤ μ m := by
    intro m hm
    have h2 : 2 ≤ ‖q ^ (m + 1)‖ := by
      obtain ⟨k, hk⟩ : ∃ k : ℕ, m + 1 = -(k : ℤ) := ⟨(-(m + 1)).toNat, by omega⟩
      have hkK : K ≤ k := by omega
      rw [hk, norm_zpow, zpow_neg, zpow_natCast]
      have : ‖q‖ ^ k ≤ 1 / 2 := (pow_le_pow_of_le_one (norm_nonneg q) hq.le hkK).trans hK
      rw [le_inv_comm₀ (by norm_num) (by positivity)]
      linarith
    have hle : ‖e (m + 2)‖ ≤ μ m := by
      have h := he m
      have hn : ‖q ^ (m + 1)‖ * ‖e (m + 2)‖ ≤ 2 * μ m := by
        rw [← norm_mul, ← h]
        refine (norm_add_le _ _).trans ?_
        have := le_max_left ‖e m‖ ‖e (m + 1)‖
        have := le_max_right ‖e m‖ ‖e (m + 1)‖
        simp only [hμ]; linarith
      nlinarith [norm_nonneg (e (m + 2))]
    simp only [hμ] at hle ⊢
    rw [show m + 1 + 1 = m + 2 by ring]
    exact max_le (le_max_right _ _) hle
  have hmono : ∀ b : ℤ, b ≤ -K → ∀ j : ℕ, μ b ≤ μ (b - j) := by
    intro b hb j
    induction j with
    | zero => simp
    | succ j ih =>
      refine ih.trans ?_
      have := hstep (b - (j + 1 : ℕ)) (by push_cast; omega)
      rwa [show b - ((j + 1 : ℕ) : ℤ) + 1 = b - j by push_cast; ring] at this
  have hμlim : Tendsto (fun n : ℕ ↦ μ (-n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ e (-(n : ℤ) + 1)) atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      refine hlim.congr fun n ↦ ?_
      congr 1; push_cast; ring
    simpa using (tendsto_norm.comp hlim).max (tendsto_norm.comp h1)
  have hzero : ∀ b : ℤ, b ≤ -K → μ b = 0 := by
    intro b hb
    refine le_antisymm ?_ (le_max_of_le_left (norm_nonneg _))
    refine ge_of_tendsto hμlim ?_
    filter_upwards [eventually_ge_atTop (-b).toNat] with n hn
    have := hmono b hb (n - (-b).toNat)
    rwa [show b - ((n - (-b).toNat : ℕ) : ℤ) = -(n : ℤ) by omega] at this
  have hz : ∀ b : ℤ, b ≤ -K → e b = 0 ∧ e (b + 1) = 0 := fun b hb ↦ by
    have := hzero b hb
    simp only [hμ] at this
    exact ⟨norm_eq_zero.1 (le_antisymm (this ▸ le_max_left _ _) (norm_nonneg _)),
      norm_eq_zero.1 (le_antisymm (this ▸ le_max_right _ _) (norm_nonneg _))⟩
  have hup : ∀ n : ℕ, e (-K + n) = 0 ∧ e (-K + n + 1) = 0 := by
    intro n
    induction n with
    | zero => simpa using hz (-K) le_rfl
    | succ n ih =>
      have h := he (-K + n)
      rw [ih.1, ih.2, add_zero] at h
      push_cast
      refine ⟨by rw [← add_assoc]; exact ih.2, ?_⟩
      rw [show -(K : ℤ) + (n + 1) + 1 = -K + n + 2 by ring]
      exact (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ hq0)
  rcases le_total m (-K) with h | h
  · exact (hz m h).1
  · have := (hup (m + K).toNat).1
    rwa [show -(K : ℤ) + ((m + K).toNat : ℕ) = m by omega] at this

/-! ### `q^{m(m−1)/2}v_m` at `+∞` -/

/-- `ψ(q) = Σ_{j≥0} q^{j(j+1)/2} ≠ 0` for `‖q‖ < 1`. -/
lemma n77_rr_psi_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : ∑' j : ℕ, q ^ ((j + 1).choose 2) ≠ 0 := by
  have e : ∀ j : ℕ, (j + 1).choose 2 = j * (j + 1) / 2 := fun j ↦ by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
  simp only [e]
  rw [QSeries.AppellLerch.tsum_psi_eq_qPochhammerInf_div two_ne_zero hq]
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hlt : ∀ (a : ℂ), ‖a‖ < 1 → ∀ i : ℕ, a * (q ^ 2) ^ i ≠ 1 := fun a ha i h ↦ by
    have : ‖a * (q ^ 2) ^ i‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg a)
        (pow_le_one₀ (norm_nonneg _) hq2.le)) ha
    rw [h, norm_one] at this; exact lt_irrefl _ this
  exact div_ne_zero (qPochhammerInf_ne_zero _ hq2 (hlt _ hq2))
    (qPochhammerInf_ne_zero _ hq2 (hlt _ hq))

lemma n77_rr_choose_le {q : ℂ} (hq : ‖q‖ < 1) (j : ℕ) :
    ‖q‖ ^ (j + 1).choose 2 ≤ ‖q‖ ^ j.choose 2 * 1 ^ j := by
  rw [one_pow, mul_one]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.choose_le_choose 2 (by omega))

/-- The dominating sequence `2e^{‖q‖/(1−‖q‖)}‖q‖^{j(j+1)/2}`. -/
lemma n77_rr_summable_bound {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun j : ℕ ↦ 2 * Real.exp (‖q‖ / (1 - ‖q‖)) * ‖q‖ ^ (j + 1).choose 2 :=
  ((summable_pow_choose_two_mul_pow_of_nonneg (norm_nonneg q) hq 1).of_nonneg_of_le
    (fun _ ↦ by positivity) (n77_rr_choose_le hq)).mul_left _

lemma n77_rr_norm_term_le {q : ℂ} (hq : ‖q‖ < 1) (j k : ℕ) :
    ‖-2 * q ^ ((j + 1).choose 2) * qPochhammer (-q) q k‖ ≤
      2 * Real.exp (‖q‖ / (1 - ‖q‖)) * ‖q‖ ^ (j + 1).choose 2 := by
  rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_ofNat]
  have hP := norm_qPochhammer_le (-q) hq k
  rw [norm_neg] at hP
  calc 2 * ‖q‖ ^ (j + 1).choose 2 * ‖qPochhammer (-q) q k‖
      ≤ 2 * ‖q‖ ^ (j + 1).choose 2 * Real.exp (‖q‖ / (1 - ‖q‖)) := by gcongr
    _ = _ := by ring

/-- The exponent identity for the terms `i ≥ M` of `v_{M+1}`. -/
lemma n77_rr_exp1 (M j : ℕ) : (((M + 1).choose 2 : ℕ) : ℤ) + ((j + M + 2).choose 2 : ℕ) -
    (M + 1) * (((j + M : ℕ) : ℤ) + 1) = ((j + 1).choose 2 : ℕ) := by
  have h1 := n77_rr_choose_two_mul M
  have h2 := n77_rr_choose_two_mul (j + M + 1)
  have h3 := n77_rr_choose_two_mul j
  push_cast at h1 h2 h3 ⊢
  linarith

/-- The exponent identity for the terms `i < M` of `v_{M+1}`, `M = i + 1 + j`. -/
lemma n77_rr_exp2 (i j : ℕ) : (((i + j + 1 + 1).choose 2 : ℕ) : ℤ) + ((i + 2).choose 2 : ℕ) -
    ((i + j + 1 : ℕ) + 1) * ((i : ℤ) + 1) = ((j + 1).choose 2 : ℕ) := by
  have h1 := n77_rr_choose_two_mul (i + j + 1)
  have h2 := n77_rr_choose_two_mul (i + 1)
  have h3 := n77_rr_choose_two_mul j
  push_cast at h1 h2 h3 ⊢
  linarith

lemma n77_rr_g_eq {q : ℂ} (hq0 : q ≠ 0) (M i j : ℕ) (hE : (((M + 1).choose 2 : ℕ) : ℤ) +
    ((i + 2).choose 2 : ℕ) - (M + 1) * ((i : ℤ) + 1) = ((j + 1).choose 2 : ℕ)) :
    q ^ ((M + 1).choose 2) * n77_rr_vt q ((M + 1 : ℕ) : ℤ) i =
      -2 * q ^ ((j + 1).choose 2) * qPochhammer (-q) q i := by
  rw [n77_rr_vt, n77_rr_c_eq]
  have : q ^ ((M + 1).choose 2) * q ^ ((i + 2).choose 2) *
      q ^ (-(((M + 1 : ℕ) : ℤ)) * ((i : ℤ) + 1)) = q ^ ((j + 1).choose 2) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← hE]
    congr 1
  linear_combination (-2 * qPochhammer (-q) q i) * this

/-- `q^{M(M+1)/2}·v_{M+1} → −4(−q)_∞ψ(q)`. -/
theorem n77_rr_v_growth {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Tendsto (fun M : ℕ ↦ q ^ ((M + 1).choose 2) * n77_rr_v q ((M + 1 : ℕ) : ℤ)) atTop
      (𝓝 (2 * ∑' j : ℕ, -2 * q ^ ((j + 1).choose 2) * qPochhammerInf (-q) q)) := by
  set B := fun j : ℕ ↦ 2 * Real.exp (‖q‖ / (1 - ‖q‖)) * ‖q‖ ^ (j + 1).choose 2
  have hB : Summable B := n77_rr_summable_bound hq
  have hP : Tendsto (fun n ↦ qPochhammer (-q) q n) atTop (𝓝 (qPochhammerInf (-q) q)) :=
    tendsto_qPochhammer_qPochhammerInf (-q) hq
  -- the split of the sum at `i = M`
  have hsplit : ∀ M : ℕ, q ^ ((M + 1).choose 2) * n77_rr_v q ((M + 1 : ℕ) : ℤ) =
      (∑' j : ℕ, -2 * q ^ ((j + 1).choose 2) * qPochhammer (-q) q (j + M)) +
      ∑' j : ℕ, if j < M then -2 * q ^ ((j + 1).choose 2) * qPochhammer (-q) q (M - 1 - j)
        else 0 := by
    intro M
    rw [n77_rr_v, ← tsum_mul_left,
      ← ((n77_rr_summable_vt hq _).mul_left (q ^ ((M + 1).choose 2))).sum_add_tsum_nat_add M,
      add_comm]
    congr 1
    · refine tsum_congr fun j ↦ n77_rr_g_eq hq0 M (j + M) j ?_
      have := n77_rr_exp1 M j
      rwa [show j + M + 2 = j + M + 2 from rfl] at this
    · rw [tsum_eq_sum (s := range M) (fun j hj ↦ by rw [mem_range] at hj; simp [hj]),
        ← sum_range_reflect]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [mem_range] at hj
      simp only [hj, ite_true]
      refine n77_rr_g_eq hq0 M (M - 1 - j) j ?_
      have := n77_rr_exp2 (M - 1 - j) j
      rwa [show M - 1 - j + j + 1 = M by omega] at this
  simp only [hsplit]
  rw [two_mul]
  refine Tendsto.add ?_ ?_
  · refine tendsto_tsum_of_dominated_convergence hB (fun j ↦ ?_)
      (Eventually.of_forall fun M j ↦ n77_rr_norm_term_le hq j _)
    refine Tendsto.const_mul _ (hP.comp ?_)
    simpa [add_comm] using tendsto_add_atTop_nat j
  · refine tendsto_tsum_of_dominated_convergence hB (fun j ↦ ?_)
      (Eventually.of_forall fun M j ↦ ?_)
    · have h1 : Tendsto (fun M : ℕ ↦ -2 * q ^ ((j + 1).choose 2) * qPochhammer (-q) q (M - 1 - j))
          atTop (𝓝 (-2 * q ^ ((j + 1).choose 2) * qPochhammerInf (-q) q)) := by
        refine Tendsto.const_mul _ (hP.comp ?_)
        simpa [Nat.sub_sub] using tendsto_sub_atTop_nat (1 + j)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop j] with M hM
      simp only [hM, ite_true]
    · split_ifs
      · exact n77_rr_norm_term_le hq j _
      · rw [norm_zero]; simp only [B]; positivity

/-! ### The divergence -/

/-- `Φ(−2n) = H(q^{−n})` does not tend to `0` as `n → ∞` (`0 < |q| < 1`). -/
theorem n77_rr_not_tendsto {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ¬ Tendsto (fun n : ℕ ↦ n77_rr_u q (-n)) atTop (𝓝 0) := by
  intro h
  have he : ∀ m, n77_rr_u q m - n77_rr_v q m = 0 := by
    refine n77_rr_eq_zero_of_rec hq0 hq (fun m ↦ ?_) (by
      simpa using h.sub (n77_rr_v_tendsto_zero hq))
    linear_combination n77_rr_u_rec hq0 hq m - n77_rr_v_rec hq0 hq m
  have hv1 : Tendsto (fun M : ℕ ↦ n77_rr_v q ((M + 1 : ℕ) : ℤ)) atTop (𝓝 1) := by
    refine ((tendsto_add_atTop_iff_nat 1).2 (n77_rr_u_tendsto_one hq)).congr fun M ↦ ?_
    exact sub_eq_zero.1 (he _)
  have hc : Tendsto (fun M : ℕ ↦ q ^ ((M + 1).choose 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun M ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
    rw [norm_pow, n77_rr_choose_succ]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  have h0 := hc.mul hv1
  rw [zero_mul] at h0
  have hlim := tendsto_nhds_unique h0 (n77_rr_v_growth hq0 hq)
  have hne : (2 : ℂ) * ∑' j : ℕ, -2 * q ^ ((j + 1).choose 2) * qPochhammerInf (-q) q ≠ 0 := by
    rw [tsum_mul_right, tsum_mul_left]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (n77_rr_psi_ne_zero hq)) (qPochhammerInf_neg_self_ne_zero hq))
  exact hne hlim.symm

/-- The terms `(−q)_{j−1}q^{j(1−r)}Φ(e − 2j)` (`j ≥ 1`, written `j + 1`, `e = 2k`) of the
series of class `(1, 1, 2)`. -/
def n77_rr_bt (q : ℂ) (r k : ℕ) (j : ℕ) : ℂ :=
  qPochhammer (-q) q j * q ^ (((j + 1 : ℕ) : ℤ) * (1 - r)) * n77_rr_u q (k - (j + 1 : ℕ))

/-- **The series of class `(1, 1, 2)` diverges**: for `0 < |q| < 1`, `r ≥ 1` and `e = 2k ≥ 0`
the terms of `Σ_{j≥1}(−q)_{j−1}q^{j(1−r)}Φ(e − 2j)` do not tend to `0`; so the series is not
summable and its partial sums do not converge. -/
theorem n77_rr_diverge {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ¬ Tendsto (n77_rr_bt q r k) atTop (𝓝 0) ∧ ¬ Summable (n77_rr_bt q r k) ∧
      ¬ ∃ L, Tendsto (fun J ↦ ∑ j ∈ range J, n77_rr_bt q r k j) atTop (𝓝 L) := by
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have hmain : ¬ Tendsto (n77_rr_bt q r k) atTop (𝓝 0) := by
    intro h
    -- divide by `(−q)_j → (−q)_∞ ≠ 0`
    have hP := tendsto_qPochhammer_qPochhammerInf (-q) hq
    have hP0 := qPochhammerInf_neg_self_ne_zero hq
    have h1 : Tendsto (fun j ↦ (qPochhammer (-q) q j)⁻¹ * n77_rr_bt q r k j) atTop (𝓝 0) := by
      simpa using (hP.inv₀ hP0).mul h
    have h2 : Tendsto (fun j ↦ q ^ (((j + 1 : ℕ) : ℤ) * (1 - r)) * n77_rr_u q (k - (j + 1 : ℕ)))
        atTop (𝓝 0) := h1.congr fun j ↦ by
      rw [n77_rr_bt, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (n77_rr_poch_ne_zero hq j),
        one_mul]
    -- `|q^{(j+1)(1−r)}| ≥ 1`
    have h3 : Tendsto (fun j : ℕ ↦ n77_rr_u q (k - (j + 1 : ℕ))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j ↦ ?_) (tendsto_norm.comp h2 |>.trans (by simp))
      rw [Function.comp_apply, norm_mul]
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      rw [norm_zpow]
      refine one_le_zpow_of_nonpos₀ hqn hq.le ?_
      have : (1 : ℤ) - r ≤ 0 := by omega
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
    refine n77_rr_not_tendsto hq0 hq ?_
    refine ((tendsto_add_atTop_iff_nat 1).1 ?_)
    refine ((tendsto_add_atTop_iff_nat k).2 h3).congr fun n ↦ ?_
    congr 1; push_cast; ring
  refine ⟨hmain, fun hs ↦ hmain hs.tendsto_atTop_zero, fun ⟨L, hL⟩ ↦ hmain ?_⟩
  have := ((tendsto_add_atTop_iff_nat 1).2 hL).sub hL
  rw [sub_self] at this
  exact this.congr fun J ↦ by rw [sum_range_succ]; ring

end MockTheta.N77
