module

public import MockTheta.N55CT163
import Mathlib.Tactic

/-!
# v169 Theorem 163: `𝔉_C(d, e)/ψ_d → 2φ/√5` at `q = e^{−t}`, `t → 0⁺`

`𝔉_C(d, e) = Σ_{m,n≥0} q^{(m²+2mn+2n²+dm+en)/2}(−q)_m/(−q)_n = Σ_m b_m·Φ(e + 2m)` with
`b_m = q^{m(m+d)/2}(−q)_m` (`N55.n55c_b`), `ψ_d = Σ_m b_m` (`N55.n55c_psi`) and
`Φ(e) = Σ_n c_n(e)`, `c_n(e) = q^{n²+en/2}/(−q)_n`.

* The inner sums: `c_n(e + 2m) = c_n(e)·y^n` with `y = e^{−mt}`, `0 ≤ c_n(e) ≤ 1`,
  `c_n(e) ≤ q^n`, so `0 ≤ Φ(e + 2m) ≤ 1/(1 − q) ≤ 1 + 1/t`; and `c_n(e) → 2^{−n}` as `t → 0`, so
  by dominated convergence `D(t) = Σ_n |c_n(e) − 2^{−n}|·y₀^n → 0`, and
  `|Φ(e + 2m) − 1/(1 − y/2)| ≤ D(t)` for `y ≤ y₀ < 1`.
* The weights: for `|mt − log φ| > ε`, `b_m ≤ e^{π²/(60t)}·e^{−ε²/(2t)}·e^{−dmt/2}`
  (`N55.n55c_b_bounds`, `N55.n55c_k_le`), and `ψ_d ≥ c·e^{π²/(60t)}`
  (`N55.n55c_theorem163_bounds`). The polynomial bound `1 + 1/t` for `Φ` (instead of the text's
  `Φ ≤ 5`) is enough against `e^{−ε²/(2t)}`.
-/

@[expose] public section

open Real Set Filter Topology
open MockTheta.N55 QSeries.Analytic

noncomputable section

namespace MockTheta.N57

/-! ### The inner sums `Φ` -/

/-- `(−q)_n` at `q = e^{−t}`. -/
def n57d_P (t : ℝ) (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, (1 + rexp (-((j + 1) * t)))

lemma n57d_P_one_le (t : ℝ) (n : ℕ) : 1 ≤ n57d_P t n := by
  induction n with
  | zero => simp [n57d_P]
  | succ n ih =>
    rw [n57d_P, Finset.prod_range_succ]
    exact one_le_mul_of_one_le_of_one_le ih (by linarith [exp_pos (-(((n : ℝ) + 1) * t))])

lemma n57d_P_pos (t : ℝ) (n : ℕ) : 0 < n57d_P t n := lt_of_lt_of_le one_pos (n57d_P_one_le t n)

/-- `c_n(e) = q^{n²+en/2}/(−q)_n` at `q = e^{−t}`. -/
def n57d_c (e t : ℝ) (n : ℕ) : ℝ := rexp (-(t * (n ^ 2 + e * n / 2))) / n57d_P t n

/-- `Φ(e) = Σ_{n≥0} q^{n²+en/2}/(−q)_n` at `q = e^{−t}`. -/
def n57d_Phi (e t : ℝ) : ℝ := ∑' n : ℕ, n57d_c e t n

/-- `𝔉_C(d, e) = Σ_{m≥0} q^{m(m+d)/2}(−q)_m·Φ(e + 2m)` at `q = e^{−t}`. -/
def n57d_F (d e t : ℝ) : ℝ := ∑' m : ℕ, n55c_b d t m * n57d_Phi (e + 2 * m) t

/-- The term `q^{(m²+2mn+2n²+dm+en)/2}(−q)_m/(−q)_n` of the double sum for `𝔉_C(d, e)`. -/
def n57d_term (d e t : ℝ) (p : ℕ × ℕ) : ℝ :=
  rexp (-(t * (p.1 ^ 2 + 2 * p.1 * p.2 + 2 * p.2 ^ 2 + d * p.1 + e * p.2) / 2)) *
    n57d_P t p.1 / n57d_P t p.2

lemma n57d_c_nonneg (e t : ℝ) (n : ℕ) : 0 ≤ n57d_c e t n :=
  div_nonneg (exp_pos _).le (n57d_P_pos t n).le

lemma n57d_c_shift (e t : ℝ) (m n : ℕ) :
    n57d_c (e + 2 * m) t n = n57d_c e t n * rexp (-(m * t)) ^ n := by
  rw [n57d_c, n57d_c, ← exp_nat_mul, div_mul_eq_mul_div, ← exp_add]
  congr 2; ring

lemma n57d_c_le_one {e t : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) (n : ℕ) : n57d_c e t n ≤ 1 := by
  rw [n57d_c, div_le_one (n57d_P_pos t n)]
  refine le_trans ?_ (n57d_P_one_le t n)
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have := mul_nonneg ht (add_nonneg (sq_nonneg (n : ℝ)) (div_nonneg (mul_nonneg he h0)
    two_pos.le))
  exact exp_le_one_iff.2 (by linarith)

lemma n57d_c_le_geom {e t : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) (n : ℕ) :
    n57d_c e t n ≤ rexp (-t) ^ n := by
  rw [n57d_c, div_le_iff₀ (n57d_P_pos t n), ← exp_nat_mul]
  have h1 : (n : ℝ) ≤ n ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have h2 : 0 ≤ e * n / 2 := by positivity
  calc rexp (-(t * (n ^ 2 + e * n / 2))) ≤ rexp (n * -t) := exp_le_exp.2 (by nlinarith)
    _ ≤ rexp (n * -t) * n57d_P t n :=
      le_mul_of_one_le_right (exp_pos _).le (n57d_P_one_le t n)

lemma n57d_summable_c {e t : ℝ} (he : 0 ≤ e) (ht : 0 < t) : Summable (n57d_c e t) :=
  Summable.of_nonneg_of_le (n57d_c_nonneg e t) (n57d_c_le_geom he ht.le)
    (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.2 (by linarith)))

lemma n57d_Phi_nonneg (e t : ℝ) : 0 ≤ n57d_Phi e t := tsum_nonneg (n57d_c_nonneg e t)

/-- `Φ(e) ≤ 1/(1 − q) ≤ 1 + 1/t`. -/
lemma n57d_Phi_le {e t : ℝ} (he : 0 ≤ e) (ht : 0 < t) : n57d_Phi e t ≤ 1 + 1 / t := by
  have hq : rexp (-t) < 1 := exp_lt_one_iff.2 (by linarith)
  have hg := summable_geometric_of_lt_one (exp_pos (-t)).le hq
  refine ((n57d_summable_c he ht).tsum_le_tsum (n57d_c_le_geom he ht.le) hg).trans ?_
  rw [tsum_geometric_of_lt_one (exp_pos _).le hq, ← one_div]
  exact one_div_one_sub_exp_neg_le ht

/-- `c_n(e) → 2^{−n}` as `t → 0⁺`. -/
lemma n57d_tendsto_c (e : ℝ) (n : ℕ) :
    Tendsto (fun t ↦ n57d_c e t n) (𝓝[>] 0) (𝓝 ((1 / 2) ^ n)) := by
  have hc : Continuous fun t ↦ n57d_c e t n := by
    refine Continuous.div (by fun_prop) ?_ fun t ↦ (n57d_P_pos t n).ne'
    unfold n57d_P
    fun_prop
  have h0 : n57d_c e 0 n = (1 / 2) ^ n := by
    simp only [n57d_c, n57d_P, zero_mul, mul_zero, neg_zero, exp_zero]
    norm_num
    rw [one_div, inv_pow]
  rw [← h0]
  exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- `D(t) = Σ_n |c_n(e) − 2^{−n}|·y₀^n → 0` as `t → 0⁺`, for `0 ≤ y₀ < 1`. -/
lemma n57d_tendsto_D {e y₀ : ℝ} (he : 0 ≤ e) (hy0 : 0 ≤ y₀) (hy1 : y₀ < 1) :
    Tendsto (fun t ↦ ∑' n : ℕ, |n57d_c e t n - (1 / 2) ^ n| * y₀ ^ n) (𝓝[>] 0) (𝓝 0) := by
  have hg := (summable_geometric_of_lt_one hy0 hy1).mul_left 2
  have := tendsto_tsum_of_dominated_convergence (f := fun t n ↦ |n57d_c e t n - (1 / 2) ^ n| *
    y₀ ^ n) (g := fun _ ↦ (0 : ℝ)) hg (fun n ↦ by
      have h := ((n57d_tendsto_c e n).sub_const ((1 / 2) ^ n)).abs.mul_const (y₀ ^ n)
      simpa using h) ?_
  · simpa using this
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) n
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 := n57d_c_le_one he ht.le n
  have h2 := n57d_c_nonneg e t n
  have h3 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  have h4 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [abs_le]; constructor <;> linarith

/-- For `0 ≤ y ≤ y₀ < 1`: `|Σ_n c_n(e)·y^n − 1/(1 − y/2)| ≤ D(t)`. -/
lemma n57d_inner_close {e t y y₀ : ℝ} (he : 0 ≤ e) (ht : 0 < t) (hy : 0 ≤ y) (hyy : y ≤ y₀)
    (hy1 : y₀ < 1) :
    |∑' n : ℕ, n57d_c e t n * y ^ n - (1 - y / 2)⁻¹| ≤
      ∑' n : ℕ, |n57d_c e t n - (1 / 2) ^ n| * y₀ ^ n := by
  have hy0 : 0 ≤ y₀ := hy.trans hyy
  have hy2 : y / 2 < 1 := by linarith
  have hgeo : (1 - y / 2)⁻¹ = ∑' n : ℕ, (1 / 2) ^ n * y ^ n := by
    rw [← tsum_geometric_of_lt_one (by positivity) hy2]
    congr 1; ext n; rw [← mul_pow]; ring
  have hs1 : Summable fun n : ℕ ↦ n57d_c e t n * y ^ n :=
    Summable.of_nonneg_of_le (fun n ↦ by have := n57d_c_nonneg e t n; positivity)
      (fun n ↦ mul_le_of_le_one_left (by positivity) (n57d_c_le_one he ht.le n))
      (summable_geometric_of_lt_one hy (hyy.trans_lt hy1))
  have hs2 : Summable fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n * y ^ n := by
    simp_rw [← mul_pow]
    exact summable_geometric_of_lt_one (by positivity) (by linarith)
  have hb : ∀ n : ℕ, |n57d_c e t n - (1 / 2) ^ n| * y₀ ^ n ≤ 2 * y₀ ^ n := by
    intro n
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 := n57d_c_le_one he ht.le n
    have h2 := n57d_c_nonneg e t n
    have h4 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    rw [abs_le]; constructor <;> linarith
  have hsD : Summable fun n : ℕ ↦ |n57d_c e t n - (1 / 2) ^ n| * y₀ ^ n :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity) hb
      ((summable_geometric_of_lt_one hy0 hy1).mul_left 2)
  rw [hgeo, ← hs1.tsum_sub hs2]
  have hn : ∀ n : ℕ, ‖n57d_c e t n * y ^ n - (1 / 2) ^ n * y ^ n‖ ≤
      |n57d_c e t n - (1 / 2) ^ n| * y₀ ^ n := by
    intro n
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg hy n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyy n) (abs_nonneg _)
  have hsn := Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) hn hsD
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hn hsD)

/-! ### The double sum -/

lemma n57d_summable_F {d e t : ℝ} (hd : 0 < d) (he : 0 ≤ e) (ht : 0 < t) (ht1 : t ≤ 1) :
    Summable fun m : ℕ ↦ n55c_b d t m * n57d_Phi (e + 2 * m) t := by
  obtain ⟨c, C, -, -, h⟩ := n55c_theorem163_bounds hd
  have hb := (h t ht ht1).1
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (n55c_b_nonneg d t m) (n57d_Phi_nonneg _ t))
    (fun m ↦ mul_le_mul_of_nonneg_left (n57d_Phi_le (add_nonneg he (by positivity)) ht)
      (n55c_b_nonneg d t m)) (hb.mul_right (1 + 1 / t))

lemma n57d_term_eq (d e t : ℝ) (m n : ℕ) :
    n57d_term d e t (m, n) = n55c_b d t m * n57d_c (e + 2 * m) t n := by
  rw [n57d_term, n55c_b, n57d_c]
  simp only
  rw [show rexp (-(t * ((m : ℝ) ^ 2 + 2 * m * n + 2 * n ^ 2 + d * m + e * n) / 2)) =
    rexp (-(t * (m * (m + d)) / 2)) * rexp (-(t * (n ^ 2 + (e + 2 * m) * n / 2))) by
      rw [← exp_add]; congr 1; ring]
  unfold n57d_P
  ring

/-- `𝔉_C(d, e)` is the double sum `Σ_{m,n≥0} q^{(m²+2mn+2n²+dm+en)/2}(−q)_m/(−q)_n`. -/
lemma n57d_F_eq_tsum_prod {d e t : ℝ} (hd : 0 < d) (he : 0 ≤ e) (ht : 0 < t) (ht1 : t ≤ 1) :
    Summable (n57d_term d e t) ∧ n57d_F d e t = ∑' p : ℕ × ℕ, n57d_term d e t p := by
  have hnn : 0 ≤ n57d_term d e t := fun p ↦ by
    unfold n57d_term
    have := n57d_P_pos t p.1
    have := n57d_P_pos t p.2
    positivity
  have hfib : ∀ m : ℕ, Summable fun n ↦ n57d_term d e t (m, n) := by
    intro m
    simp_rw [n57d_term_eq]
    exact (n57d_summable_c (add_nonneg he (by positivity)) ht).mul_left _
  have hfs : ∀ m : ℕ, ∑' n, n57d_term d e t (m, n) = n55c_b d t m * n57d_Phi (e + 2 * m) t := by
    intro m
    simp_rw [n57d_term_eq]
    rw [tsum_mul_left, n57d_Phi]
  have hs : Summable (n57d_term d e t) := by
    refine (summable_prod_of_nonneg hnn).2 ⟨hfib, ?_⟩
    simp_rw [hfs]
    exact n57d_summable_F hd he ht ht1
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod' hfib, n57d_F]
  simp_rw [hfs]

/-! ### The limit -/

/-- `1/(1 − 1/(2φ)) = 2φ/√5`. -/
lemma n57d_limit_eq : (1 - goldenRatio⁻¹ / 2)⁻¹ = 2 * goldenRatio / √5 := by
  have h5 : (0 : ℝ) < √5 := by positivity
  have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : (0 : ℝ) < 1 + √5 := by positivity
  rw [goldenRatio, inv_div]
  have : 1 - 2 / (1 + √5) / 2 = √5 / (1 + √5) := by field_simp; ring
  rw [this, inv_div]
  field_simp

/-- The terms with `|mt − log φ| > ε`:
`b_m·|Φ(e + 2m) − L| ≤ ((2 + L)/t)·e^{π²/(60t)}·e^{−ε²/(2t)}·e^{−dmt/2}`. -/
lemma n57d_off (d : ℝ) {e t L ε : ℝ} (he : 0 ≤ e) (ht : 0 < t) (ht1 : t ≤ 1) (hL0 : 0 ≤ L)
    (hε0 : 0 ≤ ε) {m : ℕ} (hm : ε < |m * t - log goldenRatio|) :
    n55c_b d t m * |n57d_Phi (e + 2 * m) t - L| ≤
      (2 + L) / t * (rexp (π ^ 2 / (60 * t)) * rexp (-(ε ^ 2 / 2 / t))) *
        rexp (-(d * t / 2)) ^ m := by
  have hbm := n55c_b_nonneg d t m
  have hem : 0 ≤ e + 2 * (m : ℝ) := add_nonneg he (by positivity)
  have hb := (n55c_b_bounds d ht m).2
  have hk := n55c_k_le (m * t)
  have hsq : ε ^ 2 ≤ (m * t - log goldenRatio) ^ 2 := by
    rw [← sq_abs (m * t - log goldenRatio)]; exact pow_le_pow_left₀ hε0 hm.le 2
  have hb2 : n55c_b d t m ≤
      rexp (π ^ 2 / (60 * t)) * rexp (-(ε ^ 2 / 2 / t)) * rexp (-(d * t / 2)) ^ m := by
    refine hb.trans ?_
    rw [← exp_nat_mul, ← exp_add, ← exp_add]
    refine exp_le_exp.2 ?_
    have : n55c_k (m * t) / t ≤ (π ^ 2 / 60 - ε ^ 2 / 2) / t :=
      div_le_div_of_nonneg_right (by linarith) ht.le
    rw [sub_div, div_div] at this
    have e1 : d * m * t / 2 = m * (d * t / 2) := by ring
    rw [e1]
    linarith
  have hPhi := n57d_Phi_le hem ht
  have hPhi0 := n57d_Phi_nonneg (e + 2 * m) t
  have hA : L ≤ (2 + L) / t := by
    rw [le_div_iff₀ ht]
    have := mul_le_mul_of_nonneg_left ht1 hL0
    linarith
  have hB : 1 + 1 / t ≤ (2 + L) / t := by
    have e2 : (2 + L) / t = 1 / t + 1 / t + L / t := by ring
    have : 0 ≤ L / t := by positivity
    have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
    linarith
  have h5 : |n57d_Phi (e + 2 * m) t - L| ≤ (2 + L) / t := by
    rw [abs_le]; constructor <;> linarith
  calc n55c_b d t m * |n57d_Phi (e + 2 * m) t - L| ≤ n55c_b d t m * ((2 + L) / t) :=
        mul_le_mul_of_nonneg_left h5 hbm
    _ ≤ rexp (π ^ 2 / (60 * t)) * rexp (-(ε ^ 2 / 2 / t)) * rexp (-(d * t / 2)) ^ m *
          ((2 + L) / t) := mul_le_mul_of_nonneg_right hb2 (by positivity)
    _ = _ := by ring

/-- **Theorem 163 (the limit)** of v169: at `q = e^{−t}`, `t → 0⁺`,
`𝔉_C(d, e)/ψ_d → 2φ/√5`, where
`𝔉_C(d, e) = Σ_{m,n≥0} q^{(m²+2mn+2n²+dm+en)/2}(−q)_m/(−q)_n = Σ_m q^{m(m+d)/2}(−q)_m·Φ(e + 2m)`,
`Φ(e) = Σ_n q^{n²+en/2}/(−q)_n` and `ψ_d = Σ_m q^{m(m+d)/2}(−q)_m`.

[formalises: v169 Theorem 163 (the limit of 𝔉_C/ψ_d)]

Scope: `d` is any real `d > 0` and `e` any real `e ≥ 0` (the text: odd `d ≥ 1`, even `e ≥ 0`);
`𝔉_C(d, e)` is `n57d_F d e t`, the iterated sum `Σ_m b_m·Φ(e + 2m)` (it equals the double sum
for `0 < t ≤ 1`: `n57d_F_eq_tsum_prod`), `ψ_d` is `N55.n55c_psi d t`. The consequence
`t·log 𝔉_C → π²/60` is `n57d_theorem163_log`. -/
theorem n57d_theorem163_limit {d e : ℝ} (hd : 0 < d) (he : 0 ≤ e) :
    Tendsto (fun t ↦ n57d_F d e t / n55c_psi d t) (𝓝[>] 0) (𝓝 (2 * goldenRatio / √5)) := by
  rw [← n57d_limit_eq]
  set L := (1 - goldenRatio⁻¹ / 2)⁻¹ with hLdef
  set u₁ := log goldenRatio with hu₁def
  have hu₁ : 0 < u₁ := n55c_L_pos
  have hφi : goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio
  have hφ0 : 0 < goldenRatio⁻¹ := inv_pos.2 goldenRatio_pos
  have hL0 : 0 < L := inv_pos.2 (by linarith)
  obtain ⟨c, C, hc, hC, hbd⟩ := n55c_theorem163_bounds hd
  rw [Metric.tendsto_nhds]
  intro η hη
  have hcont : ContinuousAt (fun u : ℝ ↦ (1 - rexp (-u) / 2)⁻¹) u₁ := by
    refine ContinuousAt.inv₀ (by fun_prop) ?_
    rw [hu₁def, n55c_exp_neg_L]; linarith
  have hhu : (1 - rexp (-u₁) / 2)⁻¹ = L := by rw [hu₁def, n55c_exp_neg_L]
  obtain ⟨δ, hδ, hδh⟩ := Metric.continuousAt_iff.1 hcont (η / 4) (by positivity)
  set ε := min (δ / 2) (u₁ / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hεu : ε ≤ u₁ / 2 := min_le_right _ _
  set y₀ := rexp (-(u₁ / 2))
  have hy0 : 0 ≤ y₀ := (exp_pos _).le
  have hy1 : y₀ < 1 := exp_lt_one_iff.2 (by linarith)
  have hD' := (n57d_tendsto_D he hy0 hy1).eventually
    (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))
  have hE := (tendsto_one_div_pow_mul_exp_neg_div 2
    (show 0 < ε ^ 2 / 2 by positivity)).const_mul ((2 + L) * (1 + 2 / d))
  rw [mul_zero] at hE
  have hE' := hE.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 * c by positivity))
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 1 := Ioc_mem_nhdsGT one_pos
  filter_upwards [hD', hE', hI] with t hDt hEt ⟨ht, ht1⟩
  obtain ⟨hsb, hlow, -⟩ := hbd t ht ht1
  set ψ := n55c_psi d t with hψdef
  have hψ : 0 < ψ := lt_of_lt_of_le (by positivity) hlow
  set r := rexp (-(d * t / 2)) with hrdef
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := exp_lt_one_iff.2 (by nlinarith)
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  set K := (2 + L) / t * (rexp (π ^ 2 / (60 * t)) * rexp (-(ε ^ 2 / 2 / t))) with hK
  have hK0 : 0 ≤ K := by positivity
  -- the pointwise bound
  have hpt : ∀ m : ℕ, n55c_b d t m * |n57d_Phi (e + 2 * m) t - L| ≤
      η / 2 * n55c_b d t m + K * r ^ m := by
    intro m
    have hbm := n55c_b_nonneg d t m
    have hem : 0 ≤ e + 2 * (m : ℝ) := add_nonneg he (by positivity)
    have hKr : 0 ≤ K * r ^ m := by positivity
    by_cases hm : |m * t - u₁| ≤ ε
    · rw [abs_le] at hm
      have hy : rexp (-(m * t)) ≤ y₀ := exp_le_exp.2 (by linarith)
      have h1 := n57d_inner_close he ht (exp_pos (-(m * t))).le hy hy1
      have h2 : n57d_Phi (e + 2 * m) t = ∑' n : ℕ, n57d_c e t n * rexp (-(m * t)) ^ n := by
        simp only [n57d_Phi, n57d_c_shift]
      have h3 : |(1 - rexp (-(m * t)) / 2)⁻¹ - L| < η / 4 := by
        have := hδh (x := m * t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        rwa [Real.dist_eq, hhu] at this
      have h4 : |n57d_Phi (e + 2 * m) t - L| ≤ η / 2 := by
        rw [h2]
        have := abs_sub_le (∑' n : ℕ, n57d_c e t n * rexp (-(m * t)) ^ n)
          (1 - rexp (-(m * t)) / 2)⁻¹ L
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h4 hbm]
    · exact (n57d_off d he ht ht1 hL0.le hε0.le (not_le.1 hm)).trans
        (le_add_of_nonneg_left (by positivity))
  -- summing
  have hsF := n57d_summable_F hd he ht ht1
  have hsR : Summable fun m : ℕ ↦ η / 2 * n55c_b d t m + K * r ^ m :=
    (hsb.mul_left (η / 2)).add ((summable_geometric_of_lt_one hr0 hr1).mul_left K)
  have hsA : Summable fun m : ℕ ↦ n55c_b d t m * |n57d_Phi (e + 2 * m) t - L| :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (n55c_b_nonneg d t m) (abs_nonneg _)) hpt hsR
  have hdiff : n57d_F d e t - L * ψ = ∑' m : ℕ, n55c_b d t m * (n57d_Phi (e + 2 * m) t - L) := by
    rw [n57d_F, hψdef, n55c_psi, ← tsum_mul_left, ← hsF.tsum_sub (hsb.mul_left L)]
    congr 1; ext m; ring
  have hnorm : ∀ m : ℕ, n55c_b d t m * |n57d_Phi (e + 2 * m) t - L| =
      ‖n55c_b d t m * (n57d_Phi (e + 2 * m) t - L)‖ := fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (n55c_b_nonneg d t m)]
  have hsum : |n57d_F d e t - L * ψ| ≤ η / 2 * ψ + K * (1 - r)⁻¹ := by
    rw [hdiff, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (hsA.congr hnorm)).trans ?_
    simp_rw [← hnorm]
    refine (hsA.tsum_le_tsum hpt hsR).trans (le_of_eq ?_)
    rw [(hsb.mul_left (η / 2)).tsum_add ((summable_geometric_of_lt_one hr0 hr1).mul_left K),
      tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    rfl
  -- the geometric factor
  have hgeo : (1 - r)⁻¹ ≤ (1 + 2 / d) / t := by
    have := one_div_one_sub_exp_neg_le (show 0 < d * t / 2 by positivity)
    rw [one_div, ← hrdef] at this
    refine this.trans ?_
    have e1 : 1 / (d * t / 2) = 2 / d * (1 / t) := by field_simp
    have e2 : (1 + 2 / d) / t = 1 / t + 2 / d * (1 / t) := by ring
    rw [e1, e2]; linarith
  have hoff : K * (1 - r)⁻¹ ≤ η / 4 * ψ := by
    have hr' : 0 ≤ (1 - r)⁻¹ := inv_nonneg.2 (by linarith)
    calc K * (1 - r)⁻¹ ≤ K * ((1 + 2 / d) / t) := mul_le_mul_of_nonneg_left hgeo hK0
      _ = (2 + L) * (1 + 2 / d) * ((1 / t) ^ 2 * rexp (-(ε ^ 2 / 2 / t))) *
          rexp (π ^ 2 / (60 * t)) := by rw [hK]; ring
      _ ≤ η / 4 * c * rexp (π ^ 2 / (60 * t)) :=
          mul_le_mul_of_nonneg_right hEt.le (exp_pos _).le
      _ ≤ η / 4 * ψ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlow (by positivity)
  rw [Real.dist_eq, show n57d_F d e t / ψ - L = (n57d_F d e t - L * ψ) / ψ by field_simp,
    abs_div, abs_of_pos hψ, div_lt_iff₀ hψ]
  have := mul_pos hη hψ
  linarith

/-- The consequence in Theorem 163 of v169: `t·log 𝔉_C(d, e) → π²/60` as `t → 0⁺`. -/
theorem n57d_theorem163_log {d e : ℝ} (hd : 0 < d) (he : 0 ≤ e) :
    Tendsto (fun t ↦ t * log (n57d_F d e t)) (𝓝[>] 0) (𝓝 (π ^ 2 / 60)) := by
  have hlim := n57d_theorem163_limit hd he
  have hL0 : 0 < 2 * goldenRatio / √5 := by have := goldenRatio_pos; positivity
  obtain ⟨c, C, hc, hC, hbd⟩ := n55c_theorem163_bounds hd
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpsi : Tendsto (fun t ↦ t * log (n55c_psi d t)) (𝓝[>] 0) (𝓝 (π ^ 2 / 60)) := by
    have hlo : Tendsto (fun t : ℝ ↦ t * log c + π ^ 2 / 60) (𝓝[>] 0) (𝓝 (π ^ 2 / 60)) := by
      simpa using (hid.mul_const (log c)).add_const (π ^ 2 / 60)
    have hhi : Tendsto (fun t : ℝ ↦ t ^ (1 : ℝ) * (log C - log t) + π ^ 2 / 60) (𝓝[>] 0)
        (𝓝 (π ^ 2 / 60)) := by
      simpa using (tendsto_rpow_mul_sub_log one_pos (log C)).add_const (π ^ 2 / 60)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ⟨ht, ht1⟩
      obtain ⟨-, hl, -⟩ := hbd t ht ht1
      have := log_le_log (by positivity) hl
      rw [log_mul hc.ne' (exp_pos _).ne', log_exp] at this
      have h2 := mul_le_mul_of_nonneg_left this ht.le
      have e : t * (log c + π ^ 2 / (60 * t)) = t * log c + π ^ 2 / 60 := by field_simp
      linarith
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ⟨ht, ht1⟩
      obtain ⟨-, hl, hu⟩ := hbd t ht ht1
      have := log_le_log (lt_of_lt_of_le (by positivity) hl) hu
      rw [log_mul (by positivity) (exp_pos _).ne', log_exp, log_div hC.ne' ht.ne'] at this
      have h2 := mul_le_mul_of_nonneg_left this ht.le
      have e : t * (log C - log t + π ^ 2 / (60 * t)) =
          t ^ (1 : ℝ) * (log C - log t) + π ^ 2 / 60 := by rw [rpow_one]; field_simp
      linarith
  have hr : Tendsto (fun t ↦ t * log (n57d_F d e t / n55c_psi d t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul (hlim.log hL0.ne')
  have h := hpsi.add hr
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hlim.eventually (lt_mem_nhds hL0), Ioc_mem_nhdsGT one_pos] with t hpos
    ⟨ht, ht1⟩
  obtain ⟨-, hl, -⟩ := hbd t ht ht1
  have hψ : 0 < n55c_psi d t := lt_of_lt_of_le (by positivity) hl
  rw [← mul_add, ← log_mul hψ.ne' (by positivity), mul_div_cancel₀ _ hψ.ne']

/-- **Theorem 163** of v169: at `q = e^{−t}`, `t → 0⁺`: `c·e^{π²/(60t)} ≤ ψ_d ≤ (C/t)·e^{π²/(60t)}`,
and `𝔉_C(d, e)/ψ_d → 2φ/√5`; so `t·log 𝔉_C(d, e) → π²/60`. Here
`𝔉_C(d, e) = Σ_{m,n≥0} q^{(m²+2mn+2n²+dm+en)/2}(−q)_m/(−q)_n` and `ψ_d = Σ_m q^{m(m+d)/2}(−q)_m`.

[formalises: v169 Theorem 163]

Scope: `d` is any real `d > 0` and `e` any real `e ≥ 0` (the text: odd `d ≥ 1`, even `e ≥ 0`);
the bounds hold for all `0 < t ≤ 1` (from `N55.n55c_theorem163_bounds`); `𝔉_C(d, e)` is
`n57d_F d e t = Σ_m b_m·Φ(e + 2m)`, shown equal to the (summable) double sum for `0 < t ≤ 1`. -/
theorem n57d_theorem163 {d e : ℝ} (hd : 0 < d) (he : 0 ≤ e) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      c * rexp (π ^ 2 / (60 * t)) ≤ n55c_psi d t ∧
        n55c_psi d t ≤ C / t * rexp (π ^ 2 / (60 * t))) ∧
    (∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (n57d_term d e t) ∧ n57d_F d e t = ∑' p : ℕ × ℕ, n57d_term d e t p) ∧
    Tendsto (fun t ↦ n57d_F d e t / n55c_psi d t) (𝓝[>] 0) (𝓝 (2 * goldenRatio / √5)) ∧
    Tendsto (fun t ↦ t * log (n57d_F d e t)) (𝓝[>] 0) (𝓝 (π ^ 2 / 60)) := by
  obtain ⟨c, C, hc, hC, h⟩ := n55c_theorem163_bounds hd
  exact ⟨⟨c, C, hc, hC, fun t ht ht1 ↦ (h t ht ht1).2⟩,
    fun t ht ht1 ↦ n57d_F_eq_tsum_prod hd he ht ht1, n57d_theorem163_limit hd he,
    n57d_theorem163_log hd he⟩

end MockTheta.N57
