module

public import MockTheta.N62TCoeff
import Mathlib.Tactic

/-!
# v33 §4: the trivial series `𝓕(z; x)` with `z`, `x` replaced by functions of `x`

`𝓕(z; x) = Σ_k c_k(z)·xᵏ` with `c_k` the rational continuation `n62_t_c` (holomorphic for
`z ≠ ½`). For `w`, `y` holomorphic at `0` with `y(0) = 0`, `𝓕(w; y)` denotes the formal power
series `Σ_k c_k(w(x))·y(x)ᵏ` in `x` (each `c_k(w(x))·y(x)ᵏ` expanded at `x = 0`; only `k ≤ m`
contributes to `xᵐ`), e.g. `𝓕(zq; x)` (`w = z·e^{2πix}`, `y = x`) and `𝓕(z′; x′)`.

* `n62_t_Fs`: the series `𝓕(w; y)`; `n62_t_Fs_triv`: `𝓕(z; x) = Σ c_k(z)xᵏ`;
* `n62_t_c_diff`, `n62_t_c_series`: `c_k` is holomorphic on `z ≠ ½` and for `|z| < ½` equals
  `Σ_n [xᵏ]` (`n`-th term of `F(z; e^{2πix})`);
* `n62_t_bridge`: for `|w(0)| < ½` the coefficients `Σ_n [xᵐ]τ_n` of v33 §4 (`n58_T_core`) are
  the coefficients of `𝓕(w; y)`.
-/

@[expose] public section

open Complex Set Filter Topology Metric PowerSeries
open scoped QTheory Real

noncomputable section

namespace MockTheta.N62

open MockTheta.N58 QSeries.Analytic QSeries.Modular

/-- `𝓕(w; y) = Σ_k c_k(w(x))·y(x)ᵏ` as a formal power series in `x`. -/
def n62_t_Fs (w y : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun m ↦
    ∑ k ∈ Finset.range (m + 1), taylorCoeff (fun x ↦ n62_t_c k (w x) * y x ^ k) m

/-- `𝓕(z; x) = Σ_k c_k(z)·xᵏ`. -/
lemma n62_t_Fs_triv (z : ℂ) :
    n62_t_Fs (fun _ ↦ z) (fun x ↦ x) = PowerSeries.mk fun k ↦ n62_t_c k z := by
  ext m
  simp only [n62_t_Fs, coeff_mk]
  have h : ∀ k, taylorCoeff (fun x ↦ n62_t_c k z * x ^ k) m = if m = k then n62_t_c k z else 0 :=
    fun k ↦ by
      rw [← coeff_taylorSer, taylorSer_const_mul (f := fun x ↦ x ^ k) _ (analyticAt_id.pow k),
        taylorSer_id_pow, coeff_C_mul_X_pow]
  simp_rw [h]
  rw [Finset.sum_ite_eq]
  simp

lemma n62_t_c_diff (k : ℕ) : DifferentiableOn ℂ (n62_t_c k) {z | z ≠ 1 / 2} := by
  refine (n62_t_G_diff k).comp (f := fun z : ℂ ↦ 2 * z) (by fun_prop) fun z hz h ↦ hz ?_
  linear_combination h / 2

lemma n62_t_c_analyticAt (k : ℕ) {z : ℂ} (hz : z ≠ 1 / 2) : AnalyticAt ℂ (n62_t_c k) z :=
  (n62_t_c_diff k).analyticAt (isOpen_ne.mem_nhds hz)

lemma n62_t_ne_half {z : ℂ} (hz : ‖z‖ < 1 / 2) : z ≠ 1 / 2 := by
  rintro rfl; norm_num at hz

/-- For `|z| < ½`, `c_k(z) = Σ_n [xᵏ](zⁿ·q^{n(n+1)/2}(−q; q)_n)`, `q = e^{2πix}`. -/
lemma n62_t_c_series (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    n62_t_c k z = ∑' n, taylorCoeff (n58_T_tau (fun _ ↦ z) (fun x ↦ x) n) k := by
  have h2 : ‖2 * z‖ < 1 := by rw [norm_mul]; norm_num; linarith
  rw [n62_t_c, n62_t_G_series k h2]
  refine tsum_congr fun n ↦ ?_
  have he : n58_T_tau (fun _ ↦ z) (fun x ↦ x) n = fun x ↦ (2 * z) ^ n * n62_t_A n x := by
    funext x; exact n62_t_tau_eq _ _ n x
  rw [he, ← coeff_taylorSer, taylorSer_const_mul _ ((n62_t_A_diff n).analyticAt 0),
    coeff_C_mul, coeff_taylorSer, ← n62_t_a, mul_comm]

/-- **The bridge**: for `|w(0)| < ½`, `y(0) = 0`, the coefficients `Σ_n τ_n⁽ᵐ⁾(0)/m!` of the
boundary Taylor series of `F(w(x); e^{2πi y(x)})` (v33 §4) are those of `𝓕(w; y)`. -/
theorem n62_t_bridge {w y : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hw : DifferentiableOn ℂ w (ball 0 R))
    (hy : DifferentiableOn ℂ y (ball 0 R)) (hy0 : y 0 = 0) (hw0 : ‖w 0‖ < 1 / 2) (m : ℕ) :
    (∑' n, iteratedDeriv m (n58_T_tau w y n) 0) / m.factorial = coeff m (n62_t_Fs w y) := by
  set t : ℝ := (2 * ‖w 0‖ + 1) / 2
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by simp only [t]; linarith
  have hwa : AnalyticAt ℂ w 0 := hw.analyticAt (ball_mem_nhds 0 hR)
  have hya : AnalyticAt ℂ y 0 := hy.analyticAt (ball_mem_nhds 0 hR)
  have hev : ∀ᶠ x in 𝓝 (0 : ℂ), ‖w x‖ < t / 2 ∧ ‖y x‖ < 1 := by
    refine (hwa.continuousAt.norm.eventually (gt_mem_nhds ?_)).and
      (hya.continuousAt.norm.eventually (gt_mem_nhds ?_))
    · simp only [t]; linarith
    · simp [hy0]
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set r := min δ R
  have hr : 0 < r := lt_min hδ hR
  have hrR : ball (0 : ℂ) r ⊆ ball 0 R := ball_subset_ball (min_le_right _ _)
  have hrb : ∀ x ∈ ball (0 : ℂ) r, ‖2 * w x‖ < t ∧ ‖y x‖ < 1 := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hδb x (ball_subset_ball (min_le_left _ _) hx)
    refine ⟨?_, h2⟩
    rw [norm_mul]; norm_num; linarith
  -- the truncated terms
  set σ : ℕ → ℂ → ℂ := fun n x ↦
    (2 * w x) ^ n * ∑ k ∈ Finset.range (m + 1), n62_t_a k n * y x ^ k
  have hW : ∀ n, AnalyticAt ℂ (fun x ↦ (2 * w x) ^ n) 0 := fun n ↦
    (analyticAt_const.mul hwa).pow n
  have hτ : ∀ n, taylorCoeff (n58_T_tau w y n) m = taylorCoeff (σ n) m := by
    intro n
    have he : n58_T_tau w y n = fun x ↦ (2 * w x) ^ n * n62_t_A n (y x) := by
      funext x; exact n62_t_tau_eq w y n x
    have hP : AnalyticAt ℂ (fun x ↦ ∑ k ∈ Finset.range (m + 1), n62_t_a k n * y x ^ k) 0 :=
      Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul (hya.pow k)
    rw [he, taylorCoeff_mul_comp (hW n) ((n62_t_A_diff n).analyticAt 0) hya hy0 le_rfl,
      ← coeff_taylorSer (σ n), taylorSer_mul (hW n) hP,
      taylorSer_sum (F := fun k x ↦ n62_t_a k n * y x ^ k) _
        fun k _ ↦ analyticAt_const.mul (hya.pow k)]
    congr 3
    funext k
    rw [taylorSer_const_mul (f := fun x ↦ y x ^ k) _ (hya.pow k), taylorSer_pow hya, n62_t_a]
  -- the bound
  set M : ℕ → ℝ := fun n ↦
    ∑ k ∈ Finset.range (m + 1), Real.exp (4 * π) * (((n : ℝ) + 1) ^ (2 * k) * t ^ n)
  have hMs : Summable M := summable_sum fun k _ ↦
    (PolyGrowth.summable_real (2 * k) ht0 ht1).mul_left _
  have hσd : ∀ n, DifferentiableOn ℂ (σ n) (ball 0 r) := fun n ↦ by
    have hw' := hw.mono hrR
    have hy' := hy.mono hrR
    exact ((differentiableOn_const _).mul hw').pow n |>.mul
      (DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_const _).mul (hy'.pow k))
  have hσM : ∀ n, ∀ x ∈ ball (0 : ℂ) r, ‖σ n x‖ ≤ M n := by
    intro n x hx
    obtain ⟨h1, h2⟩ := hrb x hx
    simp only [σ, M]
    rw [norm_mul ((2 * w x) ^ n), norm_pow (2 * w x)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_mul (n62_t_a k n), norm_pow (y x)]
    have ha := n62_t_a_bound k n
    have hyk : ‖y x‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) h2.le
    have htn : ‖2 * w x‖ ^ n ≤ t ^ n := pow_le_pow_left₀ (norm_nonneg _) h1.le n
    calc ‖2 * w x‖ ^ n * (‖n62_t_a k n‖ * ‖y x‖ ^ k) ≤
        t ^ n * (Real.exp (4 * π) * ((n : ℝ) + 1) ^ (2 * k) * 1) := by gcongr
      _ = Real.exp (4 * π) * (((n : ℝ) + 1) ^ (2 * k) * t ^ n) := by ring
  -- the sum of the truncated terms
  have hsum : (fun x ↦ ∑' n, σ n x) =ᶠ[𝓝 0]
      fun x ↦ ∑ k ∈ Finset.range (m + 1), n62_t_c k (w x) * y x ^ k := by
    filter_upwards [ball_mem_nhds 0 hr] with x hx
    obtain ⟨h1, -⟩ := hrb x hx
    have h1' : ‖2 * w x‖ < 1 := h1.trans ht1
    simp only [σ, Finset.mul_sum]
    rw [Summable.tsum_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [n62_t_c, n62_t_G_series k h1', ← tsum_mul_right]
      exact tsum_congr fun n ↦ by ring
    · intro k _
      exact ((n62_t_a_poly k).summable h1').mul_right (y x ^ k) |>.congr fun n ↦ by ring
  have hc : ∀ k, AnalyticAt ℂ (fun x ↦ n62_t_c k (w x) * y x ^ k) 0 := fun k ↦
    ((n62_t_c_analyticAt k (n62_t_ne_half hw0)).comp hwa).mul (hya.pow k)
  rw [← tsum_div_const]
  change ∑' n, taylorCoeff (n58_T_tau w y n) m = _
  simp_rw [hτ]
  rw [← taylorCoeff_tsum hr hσd hσM hMs, ← coeff_taylorSer, taylorSer_congr hsum,
    taylorSer_sum _ fun k _ ↦ hc k, map_sum]
  simp only [coeff_taylorSer, n62_t_Fs, coeff_mk]

end MockTheta.N62
