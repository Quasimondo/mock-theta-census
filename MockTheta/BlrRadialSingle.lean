module

public import MockTheta.BlrRadialLimit
public import MockTheta.BlrRoots
import Mathlib.Tactic

/-!
# BLR `k = 1` paper, radial limits: the single sums `G₁`, `G₃` (v250 Theorem 275 (1))

For `‖Q‖ < 1`, `‖x‖ ≤ 1`:
`G₁(x; Q) = Σ_n (Q)_n Q^{n+1} H_n(x; Q)` and `G₃(x; Q) = Σ_{n≥1} (Q)_{n−1} Qⁿ H_n(x; Q)` (written
with `n ↦ n + 1`). The coefficient of `xⁱ` in `G₁` is `S(i) = Σ_n (Q)_n Q^{n+1} [n; i]`. Instead of
Euler's identity and the `q`-binomial theorem we use that `S(i)` and the row sum
`ρ(i) = Σ_{b≥1} Q^{(i+1)b} (Q^{i+1+b})_∞` satisfy the same recursion
`Q^{2i} X(i) = (1 − Qⁱ) X(i − 1) − Qⁱ (Q^{i+1})_∞` with `X(0) = 1 − (Q)_∞`: for `S` it is the limit
`M → ∞` of Lemma P338 (1) (`MockTheta.BlrRoots.blc_S1_succ`), for `ρ` a telescoping in `b`.
-/

@[expose] public section

namespace MockTheta.BlrRadial

open Filter Topology Finset
open scoped QTheory
open MockTheta.BlrRoots

variable {Q : ℂ}

lemma bld_poch_eq (n : ℕ) : (Q; Q)_n = ∏ k ∈ range n, (1 - Q ^ (k + 1)) := by
  unfold qPochhammer; exact prod_congr rfl fun k _ ↦ by ring

lemma bld_poch_pinf (hQ : ‖Q‖ < 1) (n : ℕ) : (Q; Q)_n * bld_pinf Q (n + 1) = bld_pinf Q 1 := by
  induction n with
  | zero => simp [qPochhammer_zero]
  | succ n ih => rw [qPochhammer_succ', ← ih, bld_pinf_succ hQ (n + 1)]; ring

lemma bld_pinf_ne_zero (hQ : ‖Q‖ < 1) {n : ℕ} (hn : 1 ≤ n) : bld_pinf Q n ≠ 0 := by
  intro h
  have := bld_norm_pinf_eq_exp hQ hn
  rw [h, norm_zero] at this
  exact (Real.exp_pos _).ne' this.symm

lemma bld_poch_ne_zero (hQ : ‖Q‖ < 1) (n : ℕ) : (Q; Q)_n ≠ 0 := by
  intro h
  have := bld_poch_pinf hQ n
  rw [h, zero_mul] at this
  exact bld_pinf_ne_zero hQ le_rfl this.symm

/-- `‖(Q)_n‖ ≤ E := exp(1/(1 − ‖Q‖))`. -/
lemma bld_norm_poch_le (hQ : ‖Q‖ < 1) (n : ℕ) :
    ‖(Q; Q)_n‖ ≤ Real.exp (1 / (1 - ‖Q‖)) := by
  have hg := summable_geometric_of_lt_one (norm_nonneg Q) hQ
  rw [bld_poch_eq]
  calc ‖∏ k ∈ range n, (1 - Q ^ (k + 1))‖ ≤ ∏ k ∈ range n, ‖1 - Q ^ (k + 1)‖ :=
        Finset.norm_prod_le _ _
    _ ≤ ∏ k ∈ range n, Real.exp (‖Q‖ ^ k) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
        calc ‖1 - Q ^ (k + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖Q ^ (k + 1)‖ := norm_sub_le _ _
          _ ≤ ‖Q‖ ^ k + 1 := by
              rw [norm_one, norm_pow, add_comm, pow_succ]
              gcongr
              exact mul_le_of_le_one_right (by positivity) hQ.le
          _ ≤ _ := Real.add_one_le_exp _
    _ = Real.exp (∑ k ∈ range n, ‖Q‖ ^ k) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
        gcongr
        refine (hg.sum_le_tsum _ fun _ _ ↦ by positivity).trans ?_
        rw [tsum_geometric_of_lt_one (norm_nonneg Q) hQ, one_div]

/-- `‖(Q)_n‖ ≥ ‖(Q)_∞‖ / E`. -/
lemma bld_norm_poch_ge (hQ : ‖Q‖ < 1) (n : ℕ) :
    ‖bld_pinf Q 1‖ / Real.exp (1 / (1 - ‖Q‖)) ≤ ‖(Q; Q)_n‖ := by
  rw [div_le_iff₀ (Real.exp_pos _), ← bld_poch_pinf hQ n, norm_mul]
  gcongr
  exact bld_norm_pinf_le hQ _

/-- `‖(Q)_n [n + c; i]‖ ≤ K := E²/(‖(Q)_∞‖/E)²`. -/
lemma bld_norm_poch_choose_le (hQ : ‖Q‖ < 1) (c n i : ℕ) :
    ‖(Q; Q)_n * qChoose Q (n + c) i‖ ≤
      Real.exp (1 / (1 - ‖Q‖)) ^ 2 / (‖bld_pinf Q 1‖ / Real.exp (1 / (1 - ‖Q‖))) ^ 2 := by
  set E := Real.exp (1 / (1 - ‖Q‖))
  set L := ‖bld_pinf Q 1‖ / E
  have hL : 0 < L := div_pos (norm_pos_iff.mpr (bld_pinf_ne_zero hQ le_rfl)) (Real.exp_pos _)
  rcases lt_or_ge (n + c) i with h | h
  · rw [qChoose_eq_zero_of_lt h, mul_zero, norm_zero]; positivity
  have e := qChoose_mul_qPochhammer_mul_qPochhammer (q := Q) h
  have hi := bld_norm_poch_ge hQ i
  have hni := bld_norm_poch_ge hQ (n + c - i)
  have hb : ‖qChoose Q (n + c) i‖ * (L * L) ≤ E := by
    calc ‖qChoose Q (n + c) i‖ * (L * L)
        ≤ ‖qChoose Q (n + c) i‖ * (‖(Q; Q)_i‖ * ‖(Q; Q)_(n + c - i)‖) := by gcongr
      _ = ‖(Q; Q)_(n + c)‖ := by rw [← e, norm_mul, norm_mul]; ring
      _ ≤ E := bld_norm_poch_le hQ _
  rw [norm_mul, le_div_iff₀ (by positivity)]
  calc ‖(Q; Q)_n‖ * ‖qChoose Q (n + c) i‖ * L ^ 2
      = ‖(Q; Q)_n‖ * (‖qChoose Q (n + c) i‖ * (L * L)) := by ring
    _ ≤ E * E := by gcongr; exact bld_norm_poch_le hQ _
    _ = E ^ 2 := by ring

/-- The terms `(Q)_n Q^{n+1} [n + c; i] xⁱ` of `G₁` (`c = 0`) and `G₃` (`c = 1`). -/
noncomputable def bld_term (c : ℕ) (x Q : ℂ) (n i : ℕ) : ℂ :=
  (Q; Q)_n * Q ^ (n + 1) * qChoose Q (n + c) i * x ^ i

lemma bld_summable_term_norm (hQ : ‖Q‖ < 1) {c : ℕ} (hc : c ≤ 1) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    Summable fun p : ℕ × ℕ ↦ ‖bld_term c x Q p.1 p.2‖ := by
  set K := Real.exp (1 / (1 - ‖Q‖)) ^ 2 / (‖bld_pinf Q 1‖ / Real.exp (1 / (1 - ‖Q‖))) ^ 2
  set ρ := √‖Q‖
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hQ
  have hρ2 : ρ ^ 2 = ‖Q‖ := Real.sq_sqrt (norm_nonneg _)
  have hg := summable_geometric_of_lt_one hρ0 hρ1
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    ((hg.mul_of_nonneg hg (fun _ ↦ by positivity) fun _ ↦ by positivity).mul_left K)
  obtain ⟨n, i⟩ := p
  simp only
  rcases lt_or_ge (n + c) i with h | h
  · rw [bld_term, qChoose_eq_zero_of_lt h]; simp only [mul_zero, zero_mul, norm_zero]
    have : 0 ≤ K := by positivity
    positivity
  have hb := bld_norm_poch_choose_le hQ c n i
  calc ‖bld_term c x Q n i‖ = ‖(Q; Q)_n * qChoose Q (n + c) i‖ * ‖Q‖ ^ (n + 1) * ‖x‖ ^ i := by
        rw [bld_term, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]; ring
    _ ≤ K * ‖Q‖ ^ (n + 1) * 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hx
    _ = K * ρ ^ (2 * n + 2) := by rw [mul_one, ← hρ2, ← pow_mul]; ring_nf
    _ ≤ K * (ρ ^ n * ρ ^ i) := by
        rw [← pow_add]
        have : 0 ≤ K := by positivity
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le (by omega)) this

/-- `S_c(i) = Σ_n (Q)_n Q^{n+1} [n + c; i]`: the coefficient of `xⁱ` in `G₁` (`c = 0`), `G₃`
(`c = 1`). -/
noncomputable def bld_S (c : ℕ) (Q : ℂ) (i : ℕ) : ℂ :=
  ∑' n : ℕ, (Q; Q)_n * Q ^ (n + 1) * qChoose Q (n + c) i

/-- `G₁(x; Q) = Σ_n (Q)_n Q^{n+1} H_n(x; Q)`. -/
noncomputable def bld_G1 (x Q : ℂ) : ℂ := ∑' n : ℕ, (Q; Q)_n * Q ^ (n + 1) * blc_H Q n x

/-- `G₃(x; Q) = Σ_{n≥1} (Q)_{n−1} Qⁿ H_n(x; Q)`, written with `n ↦ n + 1`. -/
noncomputable def bld_G3 (x Q : ℂ) : ℂ := ∑' n : ℕ, (Q; Q)_n * Q ^ (n + 1) * blc_H Q (n + 1) x

lemma bld_Gterm_eq (c : ℕ) (x Q : ℂ) (n : ℕ) :
    (Q; Q)_n * Q ^ (n + 1) * blc_H Q (n + c) x = ∑' i : ℕ, bld_term c x Q n i := by
  rw [tsum_eq_sum (s := range (n + c + 1)) fun i hi ↦ by
    rw [bld_term, qChoose_eq_zero_of_lt (by simp at hi; omega)]; ring]
  rw [blc_H, mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [bld_term]; ring

lemma bld_summable_G (hQ : ‖Q‖ < 1) {c : ℕ} (hc : c ≤ 1) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    Summable fun n : ℕ ↦ ‖(Q; Q)_n * Q ^ (n + 1) * blc_H Q (n + c) x‖ := by
  have hs := bld_summable_term_norm hQ hc hx
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs.prod
  rw [bld_Gterm_eq]
  exact norm_tsum_le_tsum_norm (hs.prod_factor n)

lemma bld_G_eq (hQ : ‖Q‖ < 1) {c : ℕ} (hc : c ≤ 1) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ∑' n : ℕ, (Q; Q)_n * Q ^ (n + 1) * blc_H Q (n + c) x = ∑' i : ℕ, x ^ i * bld_S c Q i := by
  have hs := (bld_summable_term_norm hQ hc hx).of_norm
  simp_rw [bld_Gterm_eq]
  rw [← Summable.tsum_comm' (f := fun n i ↦ bld_term c x Q n i) hs]
  · refine tsum_congr fun i ↦ ?_
    rw [bld_S, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [bld_term]; ring
  · exact fun n ↦ hs.prod_factor n
  · exact fun i ↦ hs.prod_symm.prod_factor i

lemma bld_tendsto_poch (hQ : ‖Q‖ < 1) : Tendsto (fun M ↦ (Q; Q)_M) atTop (𝓝 (bld_pinf Q 1)) := by
  refine (bld_tendsto_partial hQ 1).congr fun M ↦ ?_
  rw [bld_poch_eq]; exact prod_congr rfl fun k _ ↦ by ring

/-- `(Q)_M [M; j] → (Q^{j+1})_∞` as `M → ∞`. -/
lemma bld_tendsto_poch_choose (hQ : ‖Q‖ < 1) (j : ℕ) :
    Tendsto (fun M ↦ (Q; Q)_M * qChoose Q M j) atTop (𝓝 (bld_pinf Q (j + 1))) := by
  have h1 := bld_tendsto_poch hQ
  have h2 := h1.comp (tendsto_sub_atTop_nat j)
  have hp := bld_pinf_ne_zero hQ (le_refl 1)
  have hj := bld_poch_ne_zero hQ j
  have hlim : Tendsto (fun M ↦ (Q; Q)_M * (Q; Q)_M / ((Q; Q)_j * (Q; Q)_(M - j))) atTop
      (𝓝 (bld_pinf Q 1 * bld_pinf Q 1 / ((Q; Q)_j * bld_pinf Q 1))) :=
    (h1.mul h1).div (tendsto_const_nhds.mul h2) (mul_ne_zero hj hp)
  have e : bld_pinf Q 1 * bld_pinf Q 1 / ((Q; Q)_j * bld_pinf Q 1) = bld_pinf Q (j + 1) := by
    rw [← bld_poch_pinf hQ j]; field_simp
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop j] with M hM
  have e2 := qChoose_mul_qPochhammer_mul_qPochhammer (q := Q) hM
  have hMj := bld_poch_ne_zero hQ (M - j)
  rw [div_eq_iff (mul_ne_zero hj hMj)]
  linear_combination -(Q; Q)_M * e2

lemma bld_hasSum_S (hQ : ‖Q‖ < 1) {c : ℕ} (hc : c ≤ 1) (i : ℕ) :
    HasSum (fun n : ℕ ↦ (Q; Q)_n * Q ^ (n + 1) * qChoose Q (n + c) i) (bld_S c Q i) := by
  have := ((bld_summable_term_norm hQ hc (x := 1) (by simp)).prod_symm.prod_factor i).of_norm
  exact (this.congr fun n ↦ by simp [bld_term]).hasSum

lemma bld_S_zero (hQ : ‖Q‖ < 1) : bld_S 0 Q 0 = 1 - bld_pinf Q 1 := by
  have h := (bld_hasSum_S hQ (zero_le_one) 0).tendsto_sum_nat
  have h2 : Tendsto (fun M ↦ blc_S1 Q 0 M) atTop (𝓝 (1 - bld_pinf Q 1)) := by
    simp_rw [blc_S1_zero]; exact tendsto_const_nhds.sub (bld_tendsto_poch hQ)
  exact tendsto_nhds_unique h h2

lemma bld_S_succ (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (k : ℕ) :
    bld_S 0 Q (k + 1) = (1 - Q ^ (k + 1)) * Q⁻¹ ^ (2 * (k + 1)) * bld_S 0 Q k -
      Q⁻¹ ^ (k + 1) * bld_pinf Q (k + 2) := by
  have hq : Q * Q⁻¹ = 1 := mul_inv_cancel₀ hQ0
  have h := (bld_hasSum_S hQ (zero_le_one) (k + 1)).tendsto_sum_nat
  have h2 : Tendsto (fun M ↦ blc_S1 Q (k + 1) M) atTop
      (𝓝 ((1 - Q ^ (k + 1)) * Q⁻¹ ^ (2 * (k + 1)) * bld_S 0 Q k -
        Q⁻¹ ^ (k + 1) * bld_pinf Q (k + 2))) := by
    simp_rw [blc_S1_succ hq]
    refine (tendsto_const_nhds.mul (bld_hasSum_S hQ (zero_le_one) k).tendsto_sum_nat).sub ?_
    have := (bld_tendsto_poch_choose hQ (k + 1)).const_mul (Q⁻¹ ^ (k + 1))
    refine this.congr fun M ↦ ?_
    ring
  exact tendsto_nhds_unique h h2

lemma bld_row_succ (hQ : ‖Q‖ < 1) (k : ℕ) :
    Q ^ (2 * (k + 1)) * bld_row 0 Q (k + 1) =
      (1 - Q ^ (k + 1)) * bld_row 0 Q k - Q ^ (k + 1) * bld_pinf Q (k + 2) := by
  set E : ℕ → ℂ := fun b ↦ Q ^ ((k + 1) * b) * bld_pinf Q (k + 1 + b) with hE
  have hs1 : Summable fun j : ℕ ↦ E (j + 1) :=
    (bld_summable_row hQ 0 k).congr fun j ↦ by simp only [hE]; congr 2; ring
  have hs2 : Summable fun j : ℕ ↦ E (j + 2) := (summable_nat_add_iff 1).mpr hs1
  have hsr := bld_summable_row hQ 0 (k + 1)
  have hterm : ∀ j : ℕ, (1 - Q ^ (k + 1)) * (Q ^ ((k + 1) * (j + 1)) *
      bld_pinf Q (k + j + 2 + 0)) = (E (j + 1) - E (j + 2)) +
        Q ^ (2 * (k + 1)) * (Q ^ ((k + 1 + 1) * (j + 1)) * bld_pinf Q (k + 1 + j + 2 + 0)) := by
    intro j
    simp only [hE, add_zero]
    rw [show k + j + 2 = k + 1 + (j + 1) by ring, bld_pinf_succ hQ (k + 1 + (j + 1)),
      show k + 1 + (j + 1) + 1 = k + 1 + (j + 2) by ring,
      show k + 1 + j + 2 = k + 1 + (j + 2) by ring]
    ring
  have htel : ∑' j : ℕ, (E (j + 1) - E (j + 2)) = E 1 := by
    rw [hs1.tsum_sub hs2, hs1.tsum_eq_zero_add]; ring
  rw [bld_row, bld_row, ← tsum_mul_left, ← tsum_mul_left, tsum_congr hterm,
    (hs1.sub hs2).tsum_add (hsr.mul_left _), htel, tsum_mul_left]
  simp only [hE]
  ring_nf

lemma bld_row_zero (hQ : ‖Q‖ < 1) : bld_row 0 Q 0 = 1 - bld_pinf Q 1 := by
  have := bld_row_eq hQ 0 0
  simpa using this

/-- `S₀(i) = ρ₀(i)`: `Σ_{n} (Q)_n Q^{n+1} [n; i] = Σ_{b≥1} Q^{(i+1)b} (Q^{i+1+b})_∞`. -/
lemma bld_S_eq_row (hQ : ‖Q‖ < 1) (i : ℕ) : bld_S 0 Q i = bld_row 0 Q i := by
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp [bld_S, bld_row]
  induction i with
  | zero => rw [bld_S_zero hQ, bld_row_zero hQ]
  | succ k ih =>
    rw [bld_S_succ hQ hQ0, ih]
    have h := bld_row_succ hQ k
    have hq : Q ^ (2 * (k + 1)) * Q⁻¹ ^ (2 * (k + 1)) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hQ0, one_pow]
    have hq' : Q ^ (k + 1) * Q⁻¹ ^ (2 * (k + 1)) = Q⁻¹ ^ (k + 1) := by
      rw [two_mul, pow_add Q⁻¹ (k + 1) (k + 1), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hQ0,
        one_pow, one_mul]
    linear_combination (-Q⁻¹ ^ (2 * (k + 1))) * h + bld_row 0 Q (k + 1) * hq +
      bld_pinf Q (k + 2) * hq'

lemma bld_row_one (hQ : ‖Q‖ < 1) (i : ℕ) :
    bld_row 1 Q i = bld_row 0 Q i + Q ^ (i + 1) * bld_row 0 Q (i + 1) := by
  rw [bld_row, bld_row, bld_row, ← tsum_mul_left,
    ← (bld_summable_row hQ 0 i).tsum_add ((bld_summable_row hQ 0 (i + 1)).mul_left _)]
  refine tsum_congr fun j ↦ ?_
  rw [show i + j + 2 + 0 = i + j + 2 by ring, bld_pinf_succ hQ (i + j + 2),
    show i + 1 + j + 2 + 0 = i + j + 2 + 1 by ring]
  ring

lemma bld_S_one_zero (hQ : ‖Q‖ < 1) : bld_S 1 Q 0 = 1 - bld_pinf Q 1 := by
  rw [← bld_S_zero hQ, bld_S, bld_S]; simp only [qChoose_zero]

lemma bld_S_one_succ (i : ℕ) (hQ : ‖Q‖ < 1) :
    bld_S 1 Q (i + 1) = bld_row 1 Q i := by
  rw [bld_row_one hQ, ← bld_S_eq_row hQ, ← bld_S_eq_row hQ, bld_S, bld_S, bld_S, ← tsum_mul_left,
    ← (bld_hasSum_S hQ zero_le_one i).summable.tsum_add
      ((bld_hasSum_S hQ zero_le_one (i + 1)).summable.mul_left _)]
  refine tsum_congr fun n ↦ ?_
  rw [qChoose_succ_succ]; simp only [add_zero]; ring

/-- `T_δ(x) = Σ_i x^{i+δ} ρ_δ(i)` (rows first). -/
lemma bld_T_rows (hQ : ‖Q‖ < 1) {x : ℂ} (hx : ‖x‖ ≤ 1) (δ : ℕ) :
    HasSum (fun i : ℕ ↦ x ^ (i + δ) * bld_row δ Q i) (bld_T δ x Q) := by
  have hs := bld_summable_T (δ := δ) hQ hx
  have h := hs.hasSum.prod_fiberwise fun i ↦ (hs.prod_factor i).hasSum
  refine h.congr_fun fun i ↦ ?_
  simp only [bld_row_eq_tsum]
  rw [← tsum_mul_left]

lemma bld_hasSum_xS (hQ : ‖Q‖ < 1) {c : ℕ} (hc : c ≤ 1) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    HasSum (fun i : ℕ ↦ x ^ i * bld_S c Q i)
      (∑' n : ℕ, (Q; Q)_n * Q ^ (n + 1) * blc_H Q (n + c) x) := by
  have hs := (bld_summable_term_norm hQ hc hx).of_norm.prod_symm
  have h := hs.hasSum.prod_fiberwise fun i ↦ (hs.prod_factor i).hasSum
  rw [bld_G_eq hQ hc hx]
  refine (h.congr_fun fun i ↦ ?_).summable.hasSum
  rw [bld_S, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by simp only [bld_term, Prod.swap_prod_mk]; ring

/-- `G₁(x; Q) = T₀(x; Q)`. -/
lemma bld_G1_eq_T (hQ : ‖Q‖ < 1) {x : ℂ} (hx : ‖x‖ ≤ 1) : bld_G1 x Q = bld_T 0 x Q := by
  have h := bld_hasSum_xS hQ (zero_le_one) hx
  simp only [add_zero] at h
  refine h.unique ((bld_T_rows hQ hx 0).congr_fun fun i ↦ ?_)
  rw [add_zero, bld_S_eq_row hQ]

lemma bld_G3_eq_T (hQ : ‖Q‖ < 1) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    bld_G3 x Q = 1 - bld_pinf Q 1 + bld_T 1 x Q := by
  have h := bld_hasSum_xS hQ le_rfl hx
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [range_one, sum_singleton, pow_zero, one_mul, bld_S_one_zero hQ] at h
  have e : (fun i : ℕ ↦ x ^ (i + 1) * bld_S 1 Q (i + 1)) =
      fun i ↦ x ^ (i + 1) * bld_row 1 Q i := funext fun i ↦ by rw [bld_S_one_succ i hQ]
  rw [e] at h
  have := h.unique (bld_T_rows hQ hx 1)
  unfold bld_G3
  linear_combination this

lemma bld_G3_eq_G1 (hQ : ‖Q‖ < 1) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    bld_G3 x Q = bld_G1 (Q * x) Q + x * bld_G1 x Q := by
  have hQx : ‖Q * x‖ ≤ 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg Q, norm_nonneg x]
  have h1 := bld_T_rows hQ hQx 0
  have h2 := (bld_T_rows hQ hx 0).mul_left x
  rw [← hasSum_nat_add_iff' 1] at h1
  simp only [range_one, sum_singleton, pow_zero, one_mul, add_zero, bld_row_zero hQ] at h1 h2
  have h3 := (h1.add h2).unique ((bld_T_rows hQ hx 1).congr_fun fun i ↦ ?_)
  · rw [bld_G3_eq_T hQ hx, bld_G1_eq_T hQ hQx, bld_G1_eq_T hQ hx]
    linear_combination -h3
  · rw [bld_row_one hQ, mul_pow]; ring

lemma bld_pinf_eq_div (hQ : ‖Q‖ < 1) (N : ℕ) : bld_pinf Q (N + 1) = bld_pinf Q 1 / (Q; Q)_N := by
  rw [eq_div_iff (bld_poch_ne_zero hQ N), mul_comm, bld_poch_pinf hQ]

/-- `T_δ(x) = (Q)_∞ Σ_{a,b≥1} x^{a−1+δ} Q^{ab}/(Q)_{a+b−1+δ}`. -/
lemma bld_T_div (hQ : ‖Q‖ < 1) (δ : ℕ) (x : ℂ) :
    bld_T δ x Q = bld_pinf Q 1 *
      ∑' p : ℕ × ℕ, x ^ (p.1 + δ) * Q ^ ((p.1 + 1) * (p.2 + 1)) / (Q; Q)_(p.1 + p.2 + 1 + δ) := by
  rw [bld_T, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [bld_g, show p.1 + p.2 + 2 + δ = p.1 + p.2 + 1 + δ + 1 by ring, bld_pinf_eq_div hQ]
  ring

/-- The row sums in the addendum's form:
`ρ_δ(i) = (Q)_i Q^{−(i+1)(i+δ)} − (Q)_∞ Q^{−(i+1)(i+δ)} Σ_{r ≤ i+δ} Q^{(i+1)r}/(Q)_r`. -/
lemma bld_row_closed (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (δ i : ℕ) :
    bld_row δ Q i = (Q; Q)_i * (Q ^ ((i + 1) * (i + δ)))⁻¹ - bld_pinf Q 1 *
      (Q ^ ((i + 1) * (i + δ)))⁻¹ * ∑ r ∈ range (i + 1 + δ), Q ^ ((i + 1) * r) / (Q; Q)_r := by
  have h := bld_row_eq hQ δ i
  have hp : Q ^ ((i + 1) * (i + δ)) ≠ 0 := pow_ne_zero _ hQ0
  have e : ∑ r ∈ range (i + 1 + δ), Q ^ ((i + 1) * r) * bld_pinf Q (r + 1) =
      bld_pinf Q 1 * ∑ r ∈ range (i + 1 + δ), Q ^ ((i + 1) * r) / (Q; Q)_r := by
    rw [mul_sum]; exact sum_congr rfl fun r _ ↦ by rw [bld_pinf_eq_div hQ]; ring
  rw [e, ← bld_poch_eq] at h
  field_simp
  linear_combination h

end MockTheta.BlrRadial
