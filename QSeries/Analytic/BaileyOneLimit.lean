module

public import QSeries.Analytic.BaileyAvgLimit
public import RogersRamanujan.NumberTheory.QTheory.HypergeometricSeries
import Mathlib.Tactic

/-!
# Bailey's lemma (2.3) of Bringmann–Lovejoy–Rolen for pairs relative to `1`

For `0 < |q| < 1`, `α₀ = 0`, `Σ|α_r| < ∞` and `β_j = Σ_{r≤j} α_r/((q)_{j−r}(q)_{j+r})` (the
Bailey pair relative to `1`):

  `Σ_{j≥1} (q²; q²)_{j−1}(−q)^j β_j = Σ_{r≥1} (−q)^r α_r/(1 − q^{2r})`

(`BaileyOne.tendsto_one`, as a limit of partial sums). Proof: the finite identity
`Σ_{j≤N} ((−q)_{N−j}/(q)_{N−j})(q²; q²)_{j−1}(−q)^jβ_j =
(q²; q²)_N Σ_{r≤N} (−q)^rα_r/((1 − q^{2r})(q)_{N−r}(q)_{N+r})` (`finite_one`), whose kernel is a
balanced `₃φ₂` summed by q-Pfaff–Saalschütz (`kernel_one`), then dominated convergence on both
sides after dividing by `(−q)_N/(q)_N`.
-/

@[expose] public section

open Filter Topology Finset
open scoped QTheory

noncomputable section

namespace QSeries.Analytic.BaileyOne

open QSeries.Analytic.BaileyAvg

lemma poch_sq_eq (a q : ℂ) (n : ℕ) : (a ^ 2; q ^ 2)_n = (a; q)_n * (-a; q)_n := by
  rw [qPochhammer, qPochhammer, qPochhammer, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by ring

/-- **The kernel** (q-Pfaff–Saalschütz): for `R = r + 1 ≥ 1`, `M ≥ 0`,
`Σ_{m≤M} (q²; q²)_{R−1+m}(−q)_{M−m}(−q)^{R+m}/((q)_{M−m}(q)_m(q)_{2R+m}) =
(q²; q²)_{R+M}(−q)^R/((1 − q^{2R})(q)_M(q)_{2R+M})`. -/
theorem kernel_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (r M : ℕ) :
    ∑ m ∈ range (M + 1), (q ^ 2; q ^ 2)_(r + m) * (-q; q)_(M - m) * (-q) ^ (r + 1 + m) /
        ((q; q)_(M - m) * (q; q)_m * (q; q)_(2 * r + 2 + m)) =
      (q ^ 2; q ^ 2)_(r + 1 + M) * (-q) ^ (r + 1) /
        ((1 - q ^ (2 * r + 2)) * (q; q)_M * (q; q)_(2 * r + 2 + M)) := by
  set x := q ^ (r + 1) with hx
  set z := q ^ (2 * r + 3) with hz
  have hx0 : x ≠ 0 := pow_ne_zero _ hq0
  have hy0 : -x ≠ 0 := neg_ne_zero.2 hx0
  have hcl := qPfaffSaalschutz_denom_cleared (q := q) x (-x) z M
    (isUnit_iff_ne_zero.2 hx0) (isUnit_iff_ne_zero.2 hy0)
  simp only at hcl
  have hc : z * bInv x * bInv (-x) = -q := by
    rw [bInv_eq hx0, bInv_eq hy0, hz, hx]; field_simp; ring
  have hzx : z * bInv x = q ^ (r + 2) := by
    rw [bInv_eq hx0, hz, hx]; field_simp; ring
  have hzy : z * bInv (-x) = -q ^ (r + 2) := by
    rw [bInv_eq hy0, hz, hx]; field_simp; ring
  rw [hc, hzx, hzy] at hcl
  have hp := poch_ne hq (le_refl ‖q‖)
  have hzp : ∀ n, (z; q)_n ≠ 0 := fun n ↦ by
    have := hp (2 * r + 2 + n)
    rw [qPochhammer_add'] at this
    rw [hz, show 2 * r + 3 = 2 * r + 2 + 1 by ring, pow_succ, mul_comm _ q]
    exact right_ne_zero_of_mul this
  have h1 : (1 : ℂ) - q ^ (2 * r + 2) ≠ 0 := by
    intro h
    have := hp (2 * r + 2)
    rw [show 2 * r + 2 = (2 * r + 1) + 1 by ring, qPochhammer_succ'] at this
    rw [show q * q ^ (2 * r + 1) = q ^ (2 * r + 2) by ring, h, mul_zero] at this
    exact this rfl
  -- the splittings
  have e1 : ∀ m, (q ^ 2; q ^ 2)_(r + m) = (q ^ 2; q ^ 2)_r * ((x; q)_m * (-x; q)_m) := fun m ↦ by
    rw [qPochhammer_add', ← poch_sq_eq, hx]; congr 1; ring
  have e2 : ∀ m, (q; q)_(2 * r + 2 + m) = (q; q)_(2 * r + 2) * (z; q)_m := fun m ↦ by
    rw [qPochhammer_add', hz]; congr 1; ring
  have e3 : (q ^ 2; q ^ 2)_(r + 1 + M) = (q ^ 2; q ^ 2)_r * (1 - q ^ (2 * r + 2)) *
      ((q ^ (r + 2); q)_M * (-q ^ (r + 2); q)_M) := by
    rw [qPochhammer_add', ← poch_sq_eq, qPochhammer_add', qPochhammer_one]
    congr 2 <;> ring
  rw [e2, e3]
  have hK : ∀ m ∈ range (M + 1), (q ^ 2; q ^ 2)_(r + m) * (-q; q)_(M - m) * (-q) ^ (r + 1 + m) /
      ((q; q)_(M - m) * (q; q)_m * (q; q)_(2 * r + 2 + m)) =
      (q ^ 2; q ^ 2)_r * (-q) ^ (r + 1) / ((q; q)_(2 * r + 2) * (q; q)_M ^ 2 * (z; q)_M) *
        ((x; q)_m * (-x; q)_m * (q ^ (M + 1 - m); q)_m * (-q) ^ m * (q ^ (m + 1); q)_(M - m) *
          (z * q ^ m; q)_(M - m) * (-q; q)_(M - m)) := fun m hm ↦ by
    have hm' : m ≤ M := by have := mem_range.1 hm; omega
    have s1 : (q; q)_M = (q; q)_(M - m) * (q ^ (M + 1 - m); q)_m := by
      rw [← Nat.sub_add_cancel hm', qPochhammer_add', Nat.sub_add_cancel hm']
      congr 2; rw [← pow_succ']; congr 1; omega
    have s2 : (q; q)_M = (q; q)_m * (q ^ (m + 1); q)_(M - m) := by
      rw [← Nat.add_sub_cancel' hm', qPochhammer_add', Nat.add_sub_cancel' hm']
      congr 2; ring
    have s3 : (z; q)_M = (z; q)_m * (z * q ^ m; q)_(M - m) := by
      rw [← qPochhammer_add', Nat.add_sub_cancel' hm']
    have a1 := hp (M - m)
    have a2 := hp m
    have a3 := hzp m
    have a4 := hp (2 * r + 2)
    have a5 := hp M
    have a6 := hzp M
    have t1 : (q ^ (M + 1 - m); q)_m = (q; q)_M / (q; q)_(M - m) := by
      rw [s1]; field_simp
    have t2 : (q ^ (m + 1); q)_(M - m) = (q; q)_M / (q; q)_m := by
      rw [s2]; field_simp
    rw [e1, e2, s3, t1, t2]
    have a7 := hzp m
    have a8 : (z * q ^ m; q)_(M - m) ≠ 0 := fun h ↦ a6 (by rw [s3, h, mul_zero])
    field_simp
    ring
  rw [sum_congr rfl hK, ← mul_sum, hcl]
  have a4 := hp (2 * r + 2)
  have a5 := hp M
  have a6 := hzp M
  field_simp

/-- The Bailey pair `β` relative to `1` of `α`. -/
def beta1 (q : ℂ) (α : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ s ∈ range (j + 1), α s / ((q; q)_(j - s) * (q; q)_(j + s))

/-- `w_m = (−q)_m/(q)_m`. -/
def w (q : ℂ) (m : ℕ) : ℂ := (-q; q)_m / (q; q)_m

lemma beta1_succ (q : ℂ) {α : ℕ → ℂ} (hα0 : α 0 = 0) (i : ℕ) :
    beta1 q α (i + 1) = ∑ r ∈ range (i + 1), α (r + 1) / ((q; q)_(i - r) * (q; q)_(i + r + 2)) := by
  rw [beta1, sum_range_succ', hα0, zero_div, add_zero]
  refine sum_congr rfl fun r _ ↦ ?_
  congr 3 <;> omega

/-- **The finite form of (2.3)**. -/
theorem finite_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (α : ℕ → ℂ) (hα0 : α 0 = 0) (N : ℕ) :
    ∑ i ∈ range N, w q (N - 1 - i) * ((q ^ 2; q ^ 2)_i * (-q) ^ (i + 1) * beta1 q α (i + 1)) =
      (q ^ 2; q ^ 2)_N * ∑ r ∈ range N, (-q) ^ (r + 1) * α (r + 1) /
        ((1 - q ^ (2 * r + 2)) * (q; q)_(N - 1 - r) * (q; q)_(N + 1 + r)) := by
  simp_rw [beta1_succ q hα0, mul_sum]
  rw [sum_comm' (s' := fun r ↦ Ico r N) (t' := range N) (fun i r ↦ by
    simp only [mem_range, mem_Ico]; omega)]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrN : r < N := mem_range.1 hr
  set M := N - 1 - r with hM
  have hNr : N - r = M + 1 := by omega
  rw [sum_Ico_eq_sum_range, hNr]
  have hk := kernel_one hq0 hq r M
  rw [show r + 1 + M = N by omega, show 2 * r + 2 + M = N + 1 + r by omega] at hk
  calc ∑ m ∈ range (M + 1), w q (N - 1 - (r + m)) * ((q ^ 2; q ^ 2)_(r + m) * (-q) ^ (r + m + 1) *
        (α (r + 1) / ((q; q)_(r + m - r) * (q; q)_(r + m + r + 2))))
      = α (r + 1) * ∑ m ∈ range (M + 1), (q ^ 2; q ^ 2)_(r + m) * (-q; q)_(M - m) *
          (-q) ^ (r + 1 + m) / ((q; q)_(M - m) * (q; q)_m * (q; q)_(2 * r + 2 + m)) := by
        rw [mul_sum]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [w, show N - 1 - (r + m) = M - m by omega, show r + m - r = m by omega,
          show r + m + r + 2 = 2 * r + 2 + m by ring, show r + m + 1 = r + 1 + m by ring]
        ring
    _ = _ := by rw [hk]; ring

/-! ### The limit -/

lemma tsum_ite_lt (f : ℕ → ℂ) (N : ℕ) :
    ∑' r, (if r < N then f r else 0) = ∑ r ∈ range N, f r := by
  rw [tsum_eq_sum (s := range N) (fun r hr ↦ ite_eq_right (by simpa using hr))]
  exact sum_congr rfl fun r hr ↦ ite_eq_left (by simpa using hr)

lemma norm_neg_mul_le {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) : ‖-q * q ^ m‖ ≤ ‖q‖ := by
  rw [neg_mul, norm_neg]; exact norm_pow_succ_le hq m

lemma w_ne {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) : w q N ≠ 0 :=
  div_ne_zero (poch_ne hq (by rw [norm_neg]) N) (poch_ne hq le_rfl N)

lemma w_ratio {q : ℂ} (hq : ‖q‖ < 1) (N i : ℕ) (hi : i < N) :
    w q (N - 1 - i) / w q N =
      (q * q ^ (N - (i + 1)); q)_(i + 1) / (-q * q ^ (N - (i + 1)); q)_(i + 1) := by
  have e1 : (q; q)_N = (q; q)_(N - 1 - i) * (q * q ^ (N - (i + 1)); q)_(i + 1) := by
    rw [show N - (i + 1) = N - 1 - i by omega, ← qPochhammer_add']; congr 1; omega
  have e2 : (-q; q)_N = (-q; q)_(N - 1 - i) * (-q * q ^ (N - (i + 1)); q)_(i + 1) := by
    rw [show N - (i + 1) = N - 1 - i by omega, ← qPochhammer_add']; congr 1; omega
  have h1 := poch_ne hq le_rfl (N - 1 - i)
  have h2 := poch_ne (a := -q) hq (by rw [norm_neg]) (N - 1 - i)
  have h3 := poch_ne hq (norm_pow_succ_le hq (N - (i + 1))) (i + 1)
  have h4 := poch_ne hq (norm_neg_mul_le hq (N - (i + 1))) (i + 1)
  rw [w, w, e1, e2]
  field_simp

/-- **Bailey's lemma (2.3) of Bringmann–Lovejoy–Rolen**: for `0 < |q| < 1`, `α₀ = 0` and
`Σ|α_r| < ∞`, the partial sums of `Σ_{j≥1} (q²; q²)_{j−1}(−q)^jβ_j` (`β = beta1 q α`, the pair
relative to `1`) converge to `Σ_{r≥1} (−q)^rα_r/(1 − q^{2r})`. -/
theorem tendsto_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (α : ℕ → ℂ) (hα0 : α 0 = 0)
    (hα : Summable fun r ↦ ‖α r‖) :
    Tendsto (fun N ↦ ∑ i ∈ range N, (q ^ 2; q ^ 2)_i * (-q) ^ (i + 1) * beta1 q α (i + 1)) atTop
      (𝓝 (∑' r, (-q) ^ (r + 1) * α (r + 1) / (1 - q ^ (2 * r + 2)))) := by
  have h0 := c0_pos hq
  have hE : 0 < E1 q := Real.exp_pos _
  have h1q : 0 < 1 - ‖q‖ := by linarith
  set d : ℕ → ℂ := fun i ↦ (q ^ 2; q ^ 2)_i * (-q) ^ (i + 1) * beta1 q α (i + 1) with hd
  set S := ∑' r, ‖α r‖
  -- bounds
  have hβ : ∀ j, ‖beta1 q α j‖ ≤ S / (c0 q * c0 q) := fun j ↦ by
    rw [beta1]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ s ∈ range (j + 1), ‖α s / ((q; q)_(j - s) * (q; q)_(j + s))‖
        ≤ ∑ s ∈ range (j + 1), ‖α s‖ / (c0 q * c0 q) := by
          refine sum_le_sum fun s _ ↦ ?_
          rw [norm_div, norm_mul]
          exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (mul_le_mul (norm_poch_ge hq le_rfl _) (norm_poch_ge hq le_rfl _) h0.le
              (norm_nonneg _))
      _ = (∑ s ∈ range (j + 1), ‖α s‖) / (c0 q * c0 q) := by rw [sum_div]
      _ ≤ S / (c0 q * c0 q) := by
          gcongr
          exact hα.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
  set E2 := Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖))
  have hd_le : ∀ i, ‖d i‖ ≤ E2 * (S / (c0 q * c0 q)) * ‖q‖ ^ (i + 1) := fun i ↦ by
    simp only [hd, norm_mul, norm_pow, norm_neg]
    have := norm_poch_le (a := q ^ 2) (norm_q2 hq) i
    calc ‖(q ^ 2; q ^ 2)_i‖ * ‖q‖ ^ (i + 1) * ‖beta1 q α (i + 1)‖
        ≤ E2 * ‖q‖ ^ (i + 1) * (S / (c0 q * c0 q)) := by gcongr; exact hβ _
      _ = _ := by ring
  have hds : Summable fun i ↦ ‖d i‖ := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hd_le
    (((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖).mul_left
      (E2 * (S / (c0 q * c0 q))) |>.congr fun i ↦ by ring)
  -- the left side divided by `w_N`
  set gl : ℕ → ℕ → ℂ := fun N i ↦ if i < N then w q (N - 1 - i) / w q N * d i else 0
  have hgl : Tendsto (fun N ↦ ∑' i, gl N i) atTop (𝓝 (∑' i, d i)) := by
    refine tendsto_tsum_of_dominated_convergence (hds.mul_left (E1 q / c0 q)) (fun i ↦ ?_)
      (Eventually.of_forall fun N i ↦ ?_)
    · have t1 := tendsto_poch_one (q := q) (tendsto_pow_zero hq q (i + 1)) (i + 1)
      have t2 := tendsto_poch_one (q := q) (tendsto_pow_zero hq (-q) (i + 1)) (i + 1)
      have h := (t1.div t2 one_ne_zero).mul_const (d i)
      rw [show d i = 1 / 1 * d i by ring]
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop i] with N hN
      simp only [gl, ite_eq_left hN, w_ratio hq N i hN, Pi.div_apply]
    · simp only [gl]
      split_ifs with hi
      · rw [norm_mul, w_ratio hq N i hi, norm_div]
        gcongr
        · exact norm_poch_le_E1 hq ((norm_pow_succ_le hq _).trans hq.le) _
        · exact norm_poch_ge hq (norm_neg_mul_le hq _) _
      · rw [norm_zero]; positivity
  -- the right side divided by `w_N`
  set c : ℕ → ℂ := fun r ↦ (-q) ^ (r + 1) * α (r + 1) / (1 - q ^ (2 * r + 2))
  have hc_le : ∀ r, ‖c r‖ ≤ ‖α (r + 1)‖ / (1 - ‖q‖) := fun r ↦ by
    simp only [c, norm_div, norm_mul, norm_pow, norm_neg]
    have hn : 1 - ‖q‖ ≤ ‖1 - q ^ (2 * r + 2)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (q ^ (2 * r + 2))
      rw [norm_one, norm_pow] at this
      have := pow_le_of_le_one (norm_nonneg q) hq.le (show 2 * r + 2 ≠ 0 by omega)
      linarith
    rw [div_le_div_iff₀ (h1q.trans_le hn) h1q]
    have h1 := pow_le_one₀ (n := r + 1) (norm_nonneg q) hq.le
    have h2 := mul_le_mul_of_nonneg_left hn (norm_nonneg (α (r + 1)))
    have h3 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (norm_nonneg (α (r + 1))) h1q.le)
    nlinarith
  have hαs : Summable fun r ↦ ‖α (r + 1)‖ := (summable_nat_add_iff 1).2 hα
  set gr : ℕ → ℕ → ℂ := fun N r ↦ if r < N then c r *
    ((q * q ^ (N - (r + 1)); q)_(r + 1) / (q * q ^ N; q)_(r + 1)) else 0
  have hgr : Tendsto (fun N ↦ ∑' r, gr N r) atTop (𝓝 (∑' r, c r)) := by
    refine tendsto_tsum_of_dominated_convergence
      ((hαs.div_const (1 - ‖q‖)).mul_right (E1 q / c0 q)) (fun r ↦ ?_)
      (Eventually.of_forall fun N r ↦ ?_)
    · have t1 := tendsto_poch_one (q := q) (tendsto_pow_zero hq q (r + 1)) (r + 1)
      have t2 := tendsto_poch_one (q := q) (tendsto_pow_zero hq q 0) (r + 1)
      simp only [Nat.sub_zero] at t2
      have h := (t1.div t2 one_ne_zero).const_mul (c r)
      rw [show c r = c r * (1 / 1) by ring]
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop r] with N hN
      simp only [gr, ite_eq_left hN, Pi.div_apply]
    · simp only [gr]
      split_ifs with hr
      · rw [norm_mul]
        refine mul_le_mul (hc_le r) ?_ (norm_nonneg _) (by positivity)
        rw [norm_div]
        exact div_le_div₀ hE.le (norm_poch_le_E1 hq ((norm_pow_succ_le hq _).trans hq.le) _)
          h0 (norm_poch_ge hq (norm_pow_succ_le hq _) _)
      · rw [norm_zero]; positivity
  -- the finite identity
  have heq : ∀ N, ∑' i, gl N i = ∑' r, gr N r := fun N ↦ by
    simp only [gl, gr]
    rw [tsum_ite_lt, tsum_ite_lt]
    have hf := finite_one hq0 hq α hα0 N
    have hw := w_ne hq N
    have hsum : ∑ i ∈ range N, w q (N - 1 - i) / w q N * d i =
        (∑ i ∈ range N, w q (N - 1 - i) * d i) / w q N := by
      rw [sum_div]; exact sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    simp only [hd]
    rw [hf, mul_sum, sum_div]
    refine sum_congr rfl fun r hr ↦ ?_
    have hrN := mem_range.1 hr
    have e1 : (q; q)_N = (q; q)_(N - 1 - r) * (q * q ^ (N - (r + 1)); q)_(r + 1) := by
      rw [show N - (r + 1) = N - 1 - r by omega, ← qPochhammer_add']; congr 1; omega
    have e2 : (q; q)_(N + 1 + r) = (q; q)_N * (q * q ^ N; q)_(r + 1) := by
      rw [← qPochhammer_add']; congr 1; omega
    have h1 := poch_ne hq le_rfl (N - 1 - r)
    have h2 := poch_ne hq le_rfl N
    have h3 := poch_ne hq (norm_pow_succ_le hq N) (r + 1)
    have h4 := poch_ne (a := -q) hq (by rw [norm_neg]) N
    have h5 : (1 : ℂ) - q ^ (2 * r + 2) ≠ 0 := by
      intro h
      have := poch_ne hq le_rfl (2 * r + 2)
      rw [show 2 * r + 2 = (2 * r + 1) + 1 by ring, qPochhammer_succ',
        show q * q ^ (2 * r + 1) = q ^ (2 * r + 2) by ring, h, mul_zero] at this
      exact this rfl
    simp only [c]
    rw [w, poch_sq, e2, e1]
    field_simp
  have hval : ∑' i, d i = ∑' r, c r := tendsto_nhds_unique (hgl.congr heq) hgr
  rw [← hval]
  exact hds.of_norm.hasSum.tendsto_sum_nat

end QSeries.Analytic.BaileyOne
