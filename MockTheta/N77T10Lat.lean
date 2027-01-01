module

public import MockTheta.N77AL1Real
public import QSeries.Analytic.EulerExpansion
import Mathlib.Tactic

/-!
# The identity (10) of KKSW: a lattice family

For real `0 < p < 1`, `q = p²` and `n ∈ ℤ` let

* `t(n) = T(qⁿ) = Σ_j c(j)q^{nj}`, `c(j) = (−1)ʲp^{j(j+1)}/(−q; q)_j²` (`n77_t10_t`), the series
  `T(z) = Σ_j (−1)ʲq^{j(j+1)/2}zʲ/(−q; q)_j²` of Andrews at `z = qⁿ`;
* `S(n) = Σ_{m≥0} (−1)ᵐτ(n, m)` (`n77_t10_S`) with `τ(n, m) = ∏_{j<m}(1 − i·p^{n+1+2j−m})⁻¹` of
  `MockTheta/N77AL1Lat.lean`.

Then `t(n − 1) + (2 + qⁿ)t(n) + t(n + 1) = 4` (`n77_t10_t_rec`, from the coefficients) and
`S(n + 1) + S(n − 1) + (2 + qⁿ)S(n) = 2 + qⁿ − i·pⁿ` (`n77_t10_S_rec`, a telescoping sum), so
`E(n) = (−1)ⁿ(t(n) − 2 + 2 Re S(n))` solves `E(n + 1) + E(n − 1) = (2 + qⁿ)E(n)`. `E` is bounded on
`ℕ`, and `E(−k) → 0`: `S(−k) → 1` termwise, and `t(−k) → 0` (`n77_t10_t_neg_tendsto`) by Euler's
expansion of `1/(−q; q)_j = (−q^{j+1}; q)_∞/(−q; q)_∞`, which writes `(−q; q)_∞²·t(n)` as
`Σ_{a,b} u_a u_b Θ(n + a + b)` with the partial theta function `Θ(M) = Σ_j (−1)ʲp^{j(j+1)}q^{Mj}`;
`|Θ(−N)| ≤ p^{2N}/(1 − p)`, since the terms `j` and `2N − 1 − j` cancel. The maximum principle
gives `E = 0` (`n77_t10_E_eq_zero`), so `T(q) = t(0) = 2 − 2 Re S(0)` (`n77_t10_t_zero`). The
family `S` was found for this formalisation; the text quotes (10) from KKSW and the lost notebook.
-/

@[expose] public section

open Complex Filter Topology Finset QSeries.Analytic

noncomputable section

namespace MockTheta.N77

/-! ### The sequence `S` -/

/-- `S(n) = Σ_{m≥0} (−1)ᵐτ(n, m)`. -/
def n77_t10_S (p : ℝ) (n : ℤ) : ℂ := ∑' m : ℕ, (-1 : ℂ) ^ m * n77_a_tau p n m

lemma n77_t10_norm_sign (m : ℕ) (z : ℂ) : ‖(-1 : ℂ) ^ m * z‖ = ‖z‖ := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

section S

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)

include hp0 hp1

lemma n77_t10_S_summable (n : ℤ) : Summable fun m : ℕ ↦ (-1 : ℂ) ^ m * n77_a_tau p n m := by
  refine (summable_nat_add_iff 1).1 (Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hp0.le hp1).mul_left (p ^ (-n))) fun m ↦ ?_)
  rw [n77_t10_norm_sign]
  exact n77_a_norm_tau_succ_le' hp0 n m

omit hp1 in
lemma n77_t10_S_partial (n : ℤ) (N : ℕ) :
    ∑ m ∈ range (N + 1), (-1 : ℂ) ^ m * (n77_a_tau p (n + 1) m + n77_a_tau p (n - 1) m +
        (2 + (((p ^ 2) ^ n : ℝ) : ℂ)) * n77_a_tau p n m) =
      2 + (((p ^ 2) ^ n : ℝ) : ℂ) - I * ((p ^ n : ℝ) : ℂ) + (-1 : ℂ) ^ N *
        (n77_a_tau p n N + (1 + (((p ^ 2) ^ n : ℝ) : ℂ)) * n77_a_tau p n (N + 1)) := by
  induction N with
  | zero =>
    rw [sum_range_one, n77_a_tau_zero, n77_a_tau_zero, n77_a_tau_zero, n77_a_tau_one]
    have hG := n77_a_G_ne_zero p n
    have e : (1 + (((p ^ 2) ^ n : ℝ) : ℂ)) = (1 + I * ((p ^ n : ℝ) : ℂ)) * n77_a_G p n := by
      have : ((p ^ 2) ^ n : ℝ) = p ^ n * p ^ n := by
        rw [← zpow_add₀ hp0.ne', ← two_mul, zpow_mul]; norm_cast
      rw [n77_a_G, this]; push_cast
      linear_combination (((p : ℂ) ^ n) * ((p : ℂ) ^ n)) * Complex.I_sq
    rw [e]
    field_simp
    ring
  | succ N ih =>
    rw [sum_range_succ, ih]
    have h := n77_a_tau_s hp0 n N
    rw [show N + 2 = N + 1 + 1 from rfl] at h
    rw [pow_succ (-1 : ℂ) N]
    linear_combination (-(-1 : ℂ) ^ N) * h

/-- `S(n + 1) + S(n − 1) + (2 + qⁿ)S(n) = 2 + qⁿ − i·pⁿ`. -/
theorem n77_t10_S_rec (n : ℤ) :
    n77_t10_S p (n + 1) + n77_t10_S p (n - 1) + (2 + (((p ^ 2) ^ n : ℝ) : ℂ)) * n77_t10_S p n =
      2 + (((p ^ 2) ^ n : ℝ) : ℂ) - I * ((p ^ n : ℝ) : ℂ) := by
  have s1 := n77_t10_S_summable hp0 hp1 (n + 1)
  have s2 := n77_t10_S_summable hp0 hp1 (n - 1)
  have s3 := (n77_t10_S_summable hp0 hp1 n).mul_left (2 + (((p ^ 2) ^ n : ℝ) : ℂ))
  have ht := (((s1.add s2).add s3).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hA : Tendsto (fun N : ℕ ↦ n77_a_tau p n N) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 (n77_a_tau_tendsto hp0 hp1 n)
  have hB := n77_a_tau_tendsto hp0 hp1 n
  have h1 : Tendsto (fun N : ℕ ↦ n77_a_tau p n N +
      (1 + (((p ^ 2) ^ n : ℝ) : ℂ)) * n77_a_tau p n (N + 1)) atTop (𝓝 0) := by
    have := hA.add (hB.const_mul (1 + (((p ^ 2) ^ n : ℝ) : ℂ)))
    rwa [mul_zero, add_zero] at this
  have h2 : Tendsto (fun N : ℕ ↦ (-1 : ℂ) ^ N * (n77_a_tau p n N +
      (1 + (((p ^ 2) ^ n : ℝ) : ℂ)) * n77_a_tau p n (N + 1))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ (n77_t10_norm_sign N _).le) (by simpa using h1.norm)
  have h0 := (tendsto_const_nhds (x := 2 + (((p ^ 2) ^ n : ℝ) : ℂ) - I * ((p ^ n : ℝ) : ℂ))).add h2
  rw [add_zero] at h0
  have e := tendsto_nhds_unique ht (h0.congr fun N ↦ by
    rw [← n77_t10_S_partial hp0 n N]
    exact sum_congr rfl fun m _ ↦ by ring)
  rw [n77_t10_S, n77_t10_S, n77_t10_S, ← tsum_mul_left, ← s1.tsum_add s2,
    ← (s1.add s2).tsum_add s3]
  exact e

/-- `Re S(n + 1) + Re S(n − 1) + (2 + qⁿ)Re S(n) = 2 + qⁿ`. -/
theorem n77_t10_reS_rec (n : ℤ) :
    (n77_t10_S p (n + 1)).re + (n77_t10_S p (n - 1)).re + (2 + (p ^ 2) ^ n) * (n77_t10_S p n).re =
      2 + (p ^ 2) ^ n := by
  have h := congrArg Complex.re (n77_t10_S_rec hp0 hp1 n)
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.add_im, zero_mul, sub_zero, add_zero, mul_zero] at h
  linarith

/-- `‖S(−k) − 1‖ ≤ p^k/(1 − p)`. -/
lemma n77_t10_S_neg_near (k : ℕ) : ‖n77_t10_S p (-k) - 1‖ ≤ p ^ k / (1 - p) := by
  have hs := n77_t10_S_summable hp0 hp1 (-k)
  rw [n77_t10_S, hs.tsum_eq_zero_add, n77_a_tau_zero, pow_zero, one_mul, add_sub_cancel_left]
  have hg := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left (p ^ k)
  refine (tsum_of_norm_bounded hg fun m ↦ ?_).trans_eq (by ring)
  rw [n77_t10_norm_sign]
  refine (n77_a_norm_tau_succ_le' hp0 _ m).trans_eq ?_
  simp

omit hp0 hp1 in
lemma n77_t10_norm_alt_sum (n : ℕ) : ‖∑ m ∈ range n, (-1 : ℂ) ^ m‖ ≤ 1 := by
  have h := geom_sum_mul (-1 : ℂ) n
  have h2 : ∑ m ∈ range n, (-1 : ℂ) ^ m = (1 - (-1) ^ n) / 2 := by
    linear_combination (-1 / 2 : ℂ) * h
  rw [h2, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_one (by norm_num)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_pow, norm_neg, norm_one, one_pow]; norm_num

/-- `S` is bounded on `ℕ`. -/
theorem n77_t10_S_bdd : ∃ C : ℝ, ∀ N : ℕ, ‖n77_t10_S p N‖ ≤ C := by
  have h1p : 0 < 1 - p := by linarith
  set K := Real.exp (1 / (1 - p)) / (1 - p)
  have hK : 0 ≤ K := by positivity
  refine ⟨1 + K * (1 / (1 - p)) + 1 / (1 - p), fun N ↦ ?_⟩
  have hs := n77_t10_S_summable hp0 hp1 N
  have hhead : ‖∑ m ∈ range (N + 1), (-1 : ℂ) ^ m * n77_a_tau p N m‖ ≤
      1 + K * (1 / (1 - p)) := by
    have e : ∑ m ∈ range (N + 1), (-1 : ℂ) ^ m * n77_a_tau p N m =
        ∑ m ∈ range (N + 1), (-1 : ℂ) ^ m +
          ∑ m ∈ range (N + 1), (-1 : ℂ) ^ m * (n77_a_tau p N m - 1) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun m _ ↦ by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (n77_t10_norm_alt_sum _) ?_)
    refine (norm_sum_le _ _).trans ?_
    simp_rw [n77_t10_norm_sign]
    refine (sum_le_sum fun m hm ↦ n77_a_tau_sub_one hp0 hp1
      (Nat.lt_succ_iff.1 (mem_range.1 hm))).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [show ∑ m ∈ range (N + 1), p ^ (N + 1 - m) = ∑ m ∈ range (N + 1), p * p ^ (N + 1 - 1 - m)
      from sum_congr rfl fun m hm ↦ by
        rw [← pow_succ']; congr 1; have := mem_range.1 hm; omega,
      ← mul_sum, sum_range_reflect (fun k ↦ p ^ k) (N + 1)]
    calc p * ∑ k ∈ range (N + 1), p ^ k ≤ 1 * (1 / (1 - p)) :=
          mul_le_mul hp1.le (n77_a_geom_le p hp0.le hp1 _) (sum_nonneg fun _ _ ↦ by positivity)
            zero_le_one
      _ = _ := one_mul _
  have htail : ‖∑' j, (-1 : ℂ) ^ (j + (N + 1)) * n77_a_tau p N (j + (N + 1))‖ ≤ 1 / (1 - p) := by
    have hg := hasSum_geometric_of_lt_one hp0.le hp1
    refine (tsum_of_norm_bounded hg fun j ↦ ?_).trans_eq (by rw [one_div])
    rw [n77_t10_norm_sign, show j + (N + 1) = (j + N) + 1 by ring]
    refine (n77_a_norm_tau_succ_le hp0 N (j + N)).trans_eq ?_
    rw [show ((j + N : ℕ) : ℤ) - N = (j : ℤ) by push_cast; ring, zpow_natCast]
  rw [n77_t10_S, ← hs.sum_add_tsum_nat_add (N + 1)]
  exact (norm_add_le _ _).trans (add_le_add hhead htail)

end S

/-! ### The sequence `t` -/

/-- `c(j) = (−1)ʲp^{j(j+1)}/(−q; q)_j²`, `q = p²`. -/
def n77_t10_c (p : ℝ) (j : ℕ) : ℝ :=
  (-1) ^ j * p ^ (j * (j + 1)) * ((∏ i ∈ Icc 1 j, (1 + (p ^ 2) ^ i))⁻¹) ^ 2

/-- `t(n) = Σ_j c(j)·q^{nj}`, `q = p²`. -/
def n77_t10_t (p : ℝ) (n : ℤ) : ℝ := ∑' j : ℕ, n77_t10_c p j * ((p ^ 2) ^ n) ^ j

/-- A real sequence with `|a(j + 1)| ≤ ρ(j)|a(j)|`, `ρ → 0`, is summable. -/
lemma n77_t10_summable_ratio {a ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (h : ∀ j, |a (j + 1)| ≤ ρ j * |a j|) : Summable a := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [(tendsto_order.1 hρ).2 (1 / 2) (by norm_num)] with j hj
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (h j).trans (mul_le_mul_of_nonneg_right hj.le (abs_nonneg _))

section t

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)

include hp0

omit hp0 in
lemma n77_t10_c_zero : n77_t10_c p 0 = 1 := by simp [n77_t10_c]

/-- `c(j + 1)(1 + q^{j+1})² = −q^{j+1}c(j)`. -/
lemma n77_t10_c_succ (j : ℕ) :
    n77_t10_c p (j + 1) * (1 + (p ^ 2) ^ (j + 1)) ^ 2 = -(p ^ 2) ^ (j + 1) * n77_t10_c p j := by
  rw [n77_t10_c, n77_t10_c, prod_Icc_succ_top (by omega)]
  have h1 : (0 : ℝ) < 1 + (p ^ 2) ^ (j + 1) := by positivity
  have h2 : ∏ i ∈ Icc 1 j, (1 + (p ^ 2) ^ i) ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ by positivity
  rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring, pow_add p, pow_mul p 2]
  field_simp
  ring

lemma n77_t10_abs_c_succ_le (j : ℕ) :
    |n77_t10_c p (j + 1)| ≤ (p ^ 2) ^ (j + 1) * |n77_t10_c p j| := by
  have h := congrArg abs (n77_t10_c_succ hp0 j)
  have hx : (0 : ℝ) < (p ^ 2) ^ (j + 1) := by positivity
  have hx2 : (0 : ℝ) < (1 + (p ^ 2) ^ (j + 1)) ^ 2 := by positivity
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos hx, abs_of_pos hx2] at h
  have h1 : 1 ≤ (1 + (p ^ 2) ^ (j + 1)) ^ 2 := by nlinarith
  calc |n77_t10_c p (j + 1)| ≤ |n77_t10_c p (j + 1)| * (1 + (p ^ 2) ^ (j + 1)) ^ 2 :=
        le_mul_of_one_le_right (abs_nonneg _) h1
    _ = _ := h

include hp1 in
lemma n77_t10_c_summable (y : ℝ) : Summable fun j ↦ n77_t10_c p j * y ^ j := by
  have hq1 : p ^ 2 < 1 := by nlinarith
  refine n77_t10_summable_ratio (ρ := fun j ↦ (p ^ 2) ^ (j + 1) * |y|) ?_ fun j ↦ ?_
  · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq1).comp
      (tendsto_add_atTop_nat 1)).mul_const |y|
  · rw [abs_mul, abs_mul, abs_pow, abs_pow, pow_succ]
    have := n77_t10_abs_c_succ_le hp0 j
    calc |n77_t10_c p (j + 1)| * (|y| ^ j * |y|) ≤
          ((p ^ 2) ^ (j + 1) * |n77_t10_c p j|) * (|y| ^ j * |y|) := by gcongr
      _ = _ := by ring

include hp1 in
/-- `t(n − 1) + (2 + qⁿ)t(n) + t(n + 1) = 4`. -/
theorem n77_t10_t_rec (n : ℤ) :
    n77_t10_t p (n - 1) + (2 + (p ^ 2) ^ n) * n77_t10_t p n + n77_t10_t p (n + 1) = 4 := by
  have hq0 : p ^ 2 ≠ 0 := by positivity
  have hx : (p ^ 2) ^ n = (p ^ 2) ^ (n - 1) * p ^ 2 := by
    rw [← zpow_add_one₀ hq0, sub_add_cancel]
  have hx2 : (p ^ 2) ^ (n + 1) = (p ^ 2) ^ (n - 1) * p ^ 2 * p ^ 2 := by
    rw [zpow_add_one₀ hq0, hx]
  simp only [n77_t10_t]
  rw [hx2, hx]
  set a := (p ^ 2) ^ (n - 1)
  set q := p ^ 2
  have s1 := n77_t10_c_summable hp0 hp1 a
  have s2 := n77_t10_c_summable hp0 hp1 (a * q)
  have s3 := n77_t10_c_summable hp0 hp1 (a * q * q)
  set f : ℕ → ℝ := fun j ↦ n77_t10_c p j * a ^ j + 2 * (n77_t10_c p j * (a * q) ^ j) +
    n77_t10_c p j * (a * q * q) ^ j with hf
  have sf : Summable f := (s1.add (s2.mul_left 2)).add s3
  have e1 : ∑' j, n77_t10_c p j * a ^ j + 2 * ∑' j, n77_t10_c p j * (a * q) ^ j +
      ∑' j, n77_t10_c p j * (a * q * q) ^ j = ∑' j, f j := by
    rw [hf, (s1.add (s2.mul_left 2)).tsum_add s3, s1.tsum_add (s2.mul_left 2), tsum_mul_left]
  have e2 : ∀ j : ℕ, f (j + 1) = -(a * q) * (n77_t10_c p j * (a * q) ^ j) := fun j ↦ by
    have h := n77_t10_c_succ hp0 j
    simp only [hf]
    linear_combination a ^ (j + 1) * h
  have e3 : f 0 = 4 := by simp only [hf, n77_t10_c_zero]; ring
  rw [show ∑' j, n77_t10_c p j * a ^ j + (2 + a * q) * ∑' j, n77_t10_c p j * (a * q) ^ j +
      ∑' j, n77_t10_c p j * (a * q * q) ^ j = (∑' j, n77_t10_c p j * a ^ j +
        2 * ∑' j, n77_t10_c p j * (a * q) ^ j + ∑' j, n77_t10_c p j * (a * q * q) ^ j) +
        a * q * ∑' j, n77_t10_c p j * (a * q) ^ j by ring, e1, sf.tsum_eq_zero_add, e3,
    tsum_congr e2, tsum_mul_left]
  ring

include hp1 in
/-- `t` is bounded on `ℕ`. -/
theorem n77_t10_t_bdd : ∃ C : ℝ, ∀ N : ℕ, |n77_t10_t p N| ≤ C := by
  have hs : Summable fun j ↦ |n77_t10_c p j| :=
    (by simpa using n77_t10_c_summable hp0 hp1 1 : Summable (n77_t10_c p)).abs
  refine ⟨∑' j, |n77_t10_c p j|, fun N ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hs.hasSum fun j ↦ ?_
  have hx0 : 0 < (p ^ 2) ^ (N : ℤ) := by positivity
  have hx1 : (p ^ 2) ^ (N : ℤ) ≤ 1 := by
    rw [zpow_natCast]; exact pow_le_one₀ (by positivity) (by nlinarith)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0.le hx1)

end t

/-! ### `t(−k) → 0` -/

/-- The partial theta function `Θ(M) = Σ_j (−1)ʲp^{j(j+1)}q^{Mj}`, `q = p²`. -/
def n77_t10_th (p : ℝ) (M : ℤ) : ℝ := ∑' j : ℕ, (-1) ^ j * p ^ (j * (j + 1)) * ((p ^ 2) ^ M) ^ j

section theta

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)

include hp0 hp1

lemma n77_t10_th_summable (y : ℝ) :
    Summable fun j : ℕ ↦ (-1 : ℝ) ^ j * p ^ (j * (j + 1)) * y ^ j := by
  have hq1 : p ^ 2 < 1 := by nlinarith
  refine n77_t10_summable_ratio (ρ := fun j ↦ (p ^ 2) ^ (j + 1) * |y|) ?_ fun j ↦ ?_
  · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq1).comp
      (tendsto_add_atTop_nat 1)).mul_const |y|
  · simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hp0]
    rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring, pow_add, pow_mul p 2,
      pow_succ |y|]
    apply le_of_eq; ring

omit hp1 in
lemma n77_t10_th_term (N j : ℕ) :
    (-1 : ℝ) ^ j * p ^ (j * (j + 1)) * ((p ^ 2) ^ (-(N : ℤ))) ^ j =
      (-1) ^ j * p ^ ((j : ℤ) * ((j : ℤ) + 1 - 2 * N)) := by
  rw [mul_assoc]; congr 1
  rw [← zpow_natCast ((p ^ 2) ^ (-(N : ℤ))) j, ← zpow_mul, ← zpow_natCast p 2, ← zpow_mul,
    ← zpow_natCast p (j * (j + 1)), ← zpow_add₀ hp0.ne']
  congr 1; push_cast; ring

/-- `|Θ(−N)| ≤ p^{2N}/(1 − p)`: the terms `j` and `2N − 1 − j` cancel. -/
lemma n77_t10_th_neg_le (N : ℕ) : |n77_t10_th p (-N)| ≤ p ^ (2 * N) / (1 - p) := by
  set f : ℕ → ℝ := fun j ↦ (-1) ^ j * p ^ ((j : ℤ) * ((j : ℤ) + 1 - 2 * N)) with hf
  have hs : Summable f := by
    have := n77_t10_th_summable hp0 hp1 ((p ^ 2) ^ (-(N : ℤ)))
    exact this.congr fun j ↦ n77_t10_th_term hp0 N j
  have hth : n77_t10_th p (-N) = ∑' j, f j := tsum_congr fun j ↦ n77_t10_th_term hp0 N j
  have hpair : ∑ j ∈ range (2 * N), f j = 0 := by
    have h := sum_range_reflect f (2 * N)
    have h2 : ∀ j ∈ range (2 * N), f (2 * N - 1 - j) = -f j := fun j hj ↦ by
      have hj' := mem_range.1 hj
      simp only [hf]
      have e1 : ((2 * N - 1 - j : ℕ) : ℤ) = 2 * N - 1 - j := by omega
      have e2 : (-1 : ℝ) ^ (2 * N - 1 - j) = -(-1) ^ j := by
        have : (-1 : ℝ) ^ (2 * N - 1 - j) * (-1) ^ j = -1 := by
          rw [← pow_add, show 2 * N - 1 - j + j = 2 * (N - 1) + 1 by omega, pow_succ, pow_mul]
          norm_num
        have h1 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        linear_combination (-1 : ℝ) ^ j * this - (-1 : ℝ) ^ (2 * N - 1 - j) * h1
      have e3 : (2 * (N : ℤ) - 1 - j) * (2 * (N : ℤ) - 1 - j + 1 - 2 * N) =
          (j : ℤ) * ((j : ℤ) + 1 - 2 * N) := by ring
      rw [e1, e3, e2]; ring
    rw [sum_congr rfl h2, sum_neg_distrib] at h
    linarith
  rw [hth, ← hs.sum_add_tsum_nat_add (2 * N), hpair, zero_add]
  have hg := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left (p ^ (2 * N))
  rw [← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded hg fun i ↦ ?_).trans_eq (by ring)
  simp only [hf]
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    show ((i + 2 * N : ℕ) : ℤ) * (((i + 2 * N : ℕ) : ℤ) + 1 - 2 * N) =
      (((i + 2 * N) * (i + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    Real.norm_of_nonneg (by positivity), ← pow_add]
  exact pow_le_pow_of_le_one hp0.le hp1.le (by nlinarith)

/-- `|Θ(M)| ≤ 1/(1 − p)` for all `M`. -/
lemma n77_t10_th_le (M : ℤ) : |n77_t10_th p M| ≤ 1 / (1 - p) := by
  have h1p : 0 < 1 - p := by linarith
  rcases le_or_gt M 0 with hM | hM
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, M = -N := ⟨M.natAbs, by omega⟩
    refine (n77_t10_th_neg_le hp0 hp1 N).trans ?_
    exact div_le_div_of_nonneg_right (pow_le_one₀ hp0.le hp1.le) h1p.le
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, M = N := ⟨M.natAbs, by omega⟩
    have hg := hasSum_geometric_of_lt_one hp0.le hp1
    rw [← Real.norm_eq_abs, n77_t10_th]
    refine (tsum_of_norm_bounded hg fun j ↦ ?_).trans_eq (by rw [one_div])
    have hx0 : 0 < (p ^ 2) ^ (N : ℤ) := by positivity
    have hx1 : (p ^ 2) ^ (N : ℤ) ≤ 1 := by
      rw [zpow_natCast]; exact pow_le_one₀ (by positivity) (by nlinarith)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow,
      Real.norm_of_nonneg hp0.le, Real.norm_of_nonneg hx0.le]
    calc p ^ (j * (j + 1)) * ((p ^ 2) ^ (N : ℤ)) ^ j ≤ p ^ j * 1 :=
          mul_le_mul (pow_le_pow_of_le_one hp0.le hp1.le (by nlinarith))
            (pow_le_one₀ hx0.le hx1) (by positivity) (by positivity)
      _ = p ^ j := mul_one _

end theta

section euler

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)

include hp0 hp1

/-- `(−q; q)_∞ = (−q; q)_j·(−q^{j+1}; q)_∞`. -/
lemma n77_t10_B_one (j : ℕ) :
    n77_a_B (p ^ 2) 1 = (∏ i ∈ Icc 1 j, (1 + (p ^ 2) ^ i)) * n77_a_B (p ^ 2) ((j : ℤ) + 1) := by
  have hq0 : 0 < p ^ 2 := by positivity
  have hq1 : p ^ 2 < 1 := by nlinarith
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ih, n77_a_B_succ hq0 hq1 ((j : ℤ) + 1), prod_Icc_succ_top (by omega)]
    rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    push_cast
    ring

/-- `u(a) = (−1)ᵃq^{a(a−1)/2}(−q)ᵃ/(q; q)_a`, Euler's coefficients of `(−q·x; q)_∞`. -/
def n77_t10_u (p : ℝ) (a : ℕ) : ℝ := eulerCoeff (p ^ 2) a * (-(p ^ 2)) ^ a

omit hp0 hp1 in
lemma n77_t10_u_summable_norm (hp0 : 0 < p) (hp1 : p < 1) :
    Summable fun a ↦ ‖n77_t10_u p a‖ := by
  have hq0 : (p ^ 2 : ℝ) ≠ 0 := by positivity
  have hq1 : ‖(p ^ 2 : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]; nlinarith
  exact (summable_eulerCoeff_mul hq0 hq1 (-(p ^ 2))).abs

/-- `(−q^{j+1}; q)_∞ = Σ_a u(a)q^{ja}`. -/
lemma n77_t10_B_euler (j : ℕ) :
    HasSum (fun a ↦ n77_t10_u p a * ((p ^ 2) ^ j) ^ a) (n77_a_B (p ^ 2) ((j : ℤ) + 1)) := by
  have hq0 : (p ^ 2 : ℝ) ≠ 0 := by positivity
  have hq1 : ‖(p ^ 2 : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]; nlinarith
  have h := hasSum_qPochhammerInf_euler hq0 hq1 (-((p ^ 2) ^ (j + 1)))
  rw [n77_a_B, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  refine h.congr_fun fun a ↦ ?_
  rw [n77_t10_u, pow_succ (p ^ 2) j,
    show -((p ^ 2) ^ j * p ^ 2) = -(p ^ 2) * (p ^ 2) ^ j by ring, mul_pow]
  ring

/-- `(−q; q)_∞²·t(n) = Σ_{a,b} u(a)u(b)Θ(n + a + b)`. -/
theorem n77_t10_t_eq (n : ℤ) :
    n77_a_B (p ^ 2) 1 ^ 2 * n77_t10_t p n =
      ∑' x : ℕ × ℕ, n77_t10_u p x.1 * n77_t10_u p x.2 * n77_t10_th p (n + x.1 + x.2) := by
  have hq0 : (p ^ 2 : ℝ) ≠ 0 := by positivity
  have hq0' : (0 : ℝ) < p ^ 2 := by positivity
  have hq1 : p ^ 2 < 1 := by nlinarith
  have hu := n77_t10_u_summable_norm hp0 hp1
  set x := (p ^ 2) ^ n with hxdef
  have hx0 : 0 < x := by positivity
  -- the summand `G(j, (a, b))`
  set G : ℕ → ℕ × ℕ → ℝ := fun j y ↦ (-1) ^ j * p ^ (j * (j + 1)) * x ^ j *
    (n77_t10_u p y.1 * ((p ^ 2) ^ j) ^ y.1 * (n77_t10_u p y.2 * ((p ^ 2) ^ j) ^ y.2)) with hG
  have hB0 : n77_a_B (p ^ 2) 1 ≠ 0 := (n77_a_B_pos hq0' hq1 1).ne'
  -- each term of `t` as a double sum
  have hterm : ∀ j : ℕ, n77_a_B (p ^ 2) 1 ^ 2 * (n77_t10_c p j * x ^ j) = ∑' y, G j y := by
    intro j
    have hB := n77_t10_B_one hp0 hp1 j
    have hDj : ∏ i ∈ Icc 1 j, (1 + (p ^ 2) ^ i) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ ↦ by positivity
    have hsj : Summable fun a ↦ ‖n77_t10_u p a * ((p ^ 2) ^ j) ^ a‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) hu
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [norm_pow, norm_pow, Real.norm_of_nonneg hq0'.le]
      exact pow_le_one₀ (by positivity) (pow_le_one₀ hq0'.le hq1.le)
    have hprod := tsum_mul_tsum_of_summable_norm hsj hsj
    rw [(n77_t10_B_euler hp0 hp1 j).tsum_eq] at hprod
    simp only [hG]
    rw [tsum_mul_left, ← hprod, n77_t10_c, hB]
    field_simp
  -- the double series converges absolutely
  have hsum : Summable (Function.uncurry G) := by
    have h1 : Summable fun j : ℕ ↦ p ^ (j * (j + 1)) * x ^ j := by
      have := (n77_t10_th_summable hp0 hp1 x).abs
      refine this.congr fun j ↦ ?_
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hp0,
        abs_of_pos hx0]
    have h2 : Summable fun y : ℕ × ℕ ↦ ‖n77_t10_u p y.1‖ * ‖n77_t10_u p y.2‖ :=
      hu.mul_of_nonneg hu (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have h3 := h1.mul_of_nonneg h2 (fun j ↦ by positivity)
      (fun y ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    refine Summable.of_norm_bounded h3 fun z ↦ ?_
    obtain ⟨j, a, b⟩ := z
    simp only [Function.uncurry_apply_pair, hG]
    have hpj : (p ^ 2) ^ j ≤ 1 := pow_le_one₀ hq0'.le hq1.le
    have ha : ((p ^ 2) ^ j) ^ a ≤ 1 := pow_le_one₀ (by positivity) hpj
    have hb : ((p ^ 2) ^ j) ^ b ≤ 1 := pow_le_one₀ (by positivity) hpj
    have e : ‖(-1 : ℝ) ^ j * p ^ (j * (j + 1)) * x ^ j * (n77_t10_u p a * ((p ^ 2) ^ j) ^ a *
        (n77_t10_u p b * ((p ^ 2) ^ j) ^ b))‖ = (p ^ (j * (j + 1)) * x ^ j) *
        (‖n77_t10_u p a‖ * ‖n77_t10_u p b‖) * (((p ^ 2) ^ j) ^ a * ((p ^ 2) ^ j) ^ b) := by
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg hp0.le, Real.norm_of_nonneg hx0.le]
      ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1))
  -- the inner sums over `j` are the values of `Θ`
  have hinner : ∀ y : ℕ × ℕ, ∑' j, G j y =
      n77_t10_u p y.1 * n77_t10_u p y.2 * n77_t10_th p (n + y.1 + y.2) := by
    intro y
    rw [n77_t10_th, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    simp only [hG]
    have e : ((p ^ 2) ^ (n + y.1 + y.2)) ^ j =
        x ^ j * ((p ^ 2) ^ j) ^ y.1 * ((p ^ 2) ^ j) ^ y.2 := by
      rw [zpow_add₀ hq0, zpow_add₀ hq0, zpow_natCast, zpow_natCast, mul_pow, mul_pow, ← hxdef,
        pow_right_comm (p ^ 2) y.1 j, pow_right_comm (p ^ 2) y.2 j]
    rw [e]; ring
  have htsum : n77_a_B (p ^ 2) 1 ^ 2 * n77_t10_t p n = ∑' j, ∑' y, G j y := by
    rw [n77_t10_t, ← tsum_mul_left]
    exact tsum_congr hterm
  rw [htsum, ← hsum.tsum_comm]
  exact tsum_congr hinner

/-- `t(−k) → 0` as `k → ∞`. -/
theorem n77_t10_t_neg_tendsto :
    Tendsto (fun k : ℕ ↦ n77_t10_t p (-k)) atTop (𝓝 0) := by
  have hq0' : (0 : ℝ) < p ^ 2 := by positivity
  have hq1 : p ^ 2 < 1 := by nlinarith
  have h1p : 0 < 1 - p := by linarith
  have hu := n77_t10_u_summable_norm hp0 hp1
  have hB0 : n77_a_B (p ^ 2) 1 ≠ 0 := (n77_a_B_pos hq0' hq1 1).ne'
  have hbound : Summable fun y : ℕ × ℕ ↦ ‖n77_t10_u p y.1‖ * ‖n77_t10_u p y.2‖ * (1 / (1 - p)) :=
    (hu.mul_of_nonneg hu (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_right _
  have hlim : Tendsto (fun k : ℕ ↦ ∑' y : ℕ × ℕ,
      n77_t10_u p y.1 * n77_t10_u p y.2 * n77_t10_th p (-(k : ℤ) + y.1 + y.2)) atTop
      (𝓝 (∑' _ : ℕ × ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun y ↦ ?_)
      (Eventually.of_forall fun k y ↦ ?_)
    · rw [← mul_zero (n77_t10_u p y.1 * n77_t10_u p y.2)]
      refine Tendsto.const_mul _ ?_
      have hg : Tendsto (fun k : ℕ ↦ p ^ (2 * (k - (y.1 + y.2))) / (1 - p)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0'.le hq1).comp
          (tendsto_sub_atTop_nat (y.1 + y.2))).div_const (1 - p)
        simpa [Function.comp_def, pow_mul] using this
      refine squeeze_zero_norm' ?_ hg
      filter_upwards [eventually_ge_atTop (y.1 + y.2)] with k hk
      rw [Real.norm_eq_abs, show -(k : ℤ) + y.1 + y.2 = -((k - (y.1 + y.2) : ℕ) : ℤ) by
        push_cast [hk]; ring]
      exact n77_t10_th_neg_le hp0 hp1 _
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact n77_t10_th_le hp0 hp1 _)
        (by positivity)
  rw [tsum_zero] at hlim
  have e : ∀ k : ℕ, n77_t10_t p (-k) = (n77_a_B (p ^ 2) 1 ^ 2)⁻¹ * ∑' y : ℕ × ℕ,
      n77_t10_u p y.1 * n77_t10_u p y.2 * n77_t10_th p (-(k : ℤ) + y.1 + y.2) := fun k ↦ by
    rw [← n77_t10_t_eq hp0 hp1]; field_simp
  simpa [e] using hlim.const_mul (n77_a_B (p ^ 2) 1 ^ 2)⁻¹

end euler

/-! ### `E = 0` -/

/-- `E(n) = (−1)ⁿ(t(n) − 2 + 2 Re S(n))`. -/
def n77_t10_E (p : ℝ) (n : ℤ) : ℝ :=
  (-1 : ℝ) ^ n * (n77_t10_t p n - 2 + 2 * (n77_t10_S p n).re)

/-- `E = 0` on `ℤ`. -/
theorem n77_t10_E_eq_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℤ) : n77_t10_E p n = 0 := by
  have hq0 : 0 < p ^ 2 := by positivity
  obtain ⟨Ct, hCt⟩ := n77_t10_t_bdd hp0 hp1
  obtain ⟨CS, hCS⟩ := n77_t10_S_bdd hp0 hp1
  refine QSeries.Analytic.eq_zero_of_two_add_mul (c := fun n ↦ (p ^ 2) ^ n)
    (fun n ↦ (zpow_pos hq0 n).le) (fun n ↦ ?_) (B := Ct + 2 + 2 * CS) (fun N ↦ ?_) ?_ n
  · simp only [n77_t10_E]
    have h1 := n77_t10_t_rec hp0 hp1 n
    have h2 := n77_t10_reS_rec hp0 hp1 n
    rw [zpow_add_one₀ (by norm_num), zpow_sub_one₀ (by norm_num)]
    norm_num
    linear_combination (-(-1 : ℝ) ^ n) * h1 + (-2 * (-1 : ℝ) ^ n) * h2
  · rw [n77_t10_E, abs_mul, abs_neg_one_zpow, one_mul]
    have h1 := hCt N
    have h2 := (Complex.abs_re_le_norm (n77_t10_S p N)).trans (hCS N)
    calc |n77_t10_t p N - 2 + 2 * (n77_t10_S p N).re| ≤
          |n77_t10_t p N| + 2 + 2 * |(n77_t10_S p N).re| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_two]
          linarith [abs_sub (n77_t10_t p N) 2, (abs_two : |(2 : ℝ)| = 2)]
      _ ≤ _ := by linarith
  · have ht := n77_t10_t_neg_tendsto hp0 hp1
    have hS : Tendsto (fun k : ℕ ↦ ‖n77_t10_S p (-k) - 1‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ n77_t10_S_neg_near hp0 hp1 k) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1).div_const (1 - p)
    have hlim : Tendsto (fun k : ℕ ↦ |n77_t10_t p (-k)| + 2 * ‖n77_t10_S p (-k) - 1‖) atTop
        (𝓝 0) := by
      have := ht.abs.add (hS.const_mul 2)
      rwa [abs_zero, mul_zero, add_zero] at this
    refine squeeze_zero_norm (fun k ↦ ?_) hlim
    rw [n77_t10_E, Real.norm_eq_abs, abs_mul, abs_neg_one_zpow, one_mul]
    have h3 : |(n77_t10_S p (-k)).re - 1| ≤ ‖n77_t10_S p (-k) - 1‖ := by
      simpa using Complex.abs_re_le_norm (n77_t10_S p (-k) - 1)
    calc |n77_t10_t p (-k) - 2 + 2 * (n77_t10_S p (-k)).re| =
          |n77_t10_t p (-k) + 2 * ((n77_t10_S p (-k)).re - 1)| := by ring_nf
      _ ≤ |n77_t10_t p (-k)| + 2 * |(n77_t10_S p (-k)).re - 1| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_two]
      _ ≤ _ := by linarith

/-- `T(q) = t(0) = 2 − 2 Re S(0)` for `q = p²`, `0 < p < 1`. -/
theorem n77_t10_t_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    n77_t10_t p 0 = 2 - 2 * (n77_t10_S p 0).re := by
  have h := n77_t10_E_eq_zero hp0 hp1 0
  rw [n77_t10_E, zpow_zero, one_mul] at h
  linarith

end MockTheta.N77
