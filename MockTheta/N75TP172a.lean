module

public import MockTheta.N75MP172f
public import QSeries.Analytic.PrimitiveStepSums
import Mathlib.Tactic

/-!
# v178 Lemma P172 (d), sharp power: the dilogarithm as a primitive

`F_w(x) = Re Li₂(we^{−x})` for `‖w‖ ≤ 1` is continuous on `[0, ∞)` with
`F_w′(x) = log ‖1 − we^{−x}‖` for `x > 0`, and the distribution relation
`Σ_{c<m} Li₂(uζ^{c+1}) = Li₂(u^m)/m` holds for a primitive `m`-th root of unity `ζ`, `‖u‖ ≤ 1`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.V189

/-- `Li₂` is continuous on the closed unit disc. -/
lemma n75_t_li2_contOn : ContinuousOn li2 (Metric.closedBall 0 1) := by
  have h := continuousOn_tsum (f := fun (n : ℕ) (z : ℂ) ↦ z ^ (n + 1) / ((n : ℂ) + 1) ^ 2)
    (u := fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (s := Metric.closedBall 0 1)
    (fun n ↦ (continuous_pow (n + 1)).continuousOn.div_const _) summable_inv_sq'
    (fun n z hz ↦ n75_m_norm_li2_term_le (by simpa using hz) n)
  exact h

/-- `F_w(x) = Re Li₂(we^{−x})`. -/
def n75_t_F (w : ℂ) (x : ℝ) : ℝ := (li2 (w * (Real.exp (-x) : ℂ))).re

lemma n75_t_norm_we {w : ℂ} (hw : ‖w‖ ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    ‖w * (Real.exp (-x) : ℂ)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_one₀ hw (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))

lemma n75_t_norm_we_lt {w : ℂ} (hw : ‖w‖ ≤ 1) {x : ℝ} (hx : 0 < x) :
    ‖w * (Real.exp (-x) : ℂ)‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ‖w‖ * Real.exp (-x) ≤ 1 * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
    _ < 1 := by rw [one_mul]; exact Real.exp_lt_one_iff.2 (by linarith)

/-- `F_w` is continuous on `[0, ∞)`. -/
lemma n75_t_F_cont {w : ℂ} (hw : ‖w‖ ≤ 1) : ContinuousOn (n75_t_F w) (Set.Ici 0) := by
  have hp : Continuous fun x : ℝ ↦ w * (Real.exp (-x) : ℂ) := by fun_prop
  refine Complex.continuous_re.comp_continuousOn
    (n75_t_li2_contOn.comp hp.continuousOn fun x hx ↦ ?_)
  simpa using n75_t_norm_we hw hx

/-- `F_w′(x) = log ‖1 − we^{−x}‖` for `x > 0`. -/
lemma n75_t_F_deriv {w : ℂ} (hw : ‖w‖ ≤ 1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (n75_t_F w) (Real.log ‖1 - w * (Real.exp (-x) : ℂ)‖) x := by
  set z := w * (Real.exp (-x) : ℂ) with hz
  have hz1 := n75_t_norm_we_lt hw hx
  have hp : HasDerivAt (fun x : ℝ ↦ w * (Real.exp (-x) : ℂ)) (-z) x := by
    have h1 : HasDerivAt (fun x : ℝ ↦ ((Real.exp (-x) : ℝ) : ℂ)) ((-Real.exp (-x) : ℝ) : ℂ) x := by
      have := ((hasDerivAt_neg x).exp).ofReal_comp
      convert this using 1; push_cast; ring
    convert h1.const_mul w using 1
    rw [hz]; push_cast; ring
  have hc := (hasDerivAt_Li2_series hz1).comp x hp
  have hre : HasDerivAt (n75_t_F w) (Complex.reCLM (fL z * -z)) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
  refine hre.congr_deriv ?_
  simp only [Complex.reCLM_apply]
  rcases eq_or_ne z 0 with h0 | h0
  · rw [h0]; simp
  · rw [fL_eq h0, div_mul_eq_mul_div, neg_mul_neg, mul_div_assoc, div_self h0, mul_one,
      Complex.log_re]

/-- `F_w(x) → 0` as `x → ∞`. -/
lemma n75_t_F_tendsto {w : ℂ} (hw : ‖w‖ ≤ 1) : Tendsto (n75_t_F w) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ ↦ w * (Real.exp (-x) : ℂ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ ((Real.exp (-x) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
      rw [Complex.ofReal_zero] at this
      exact this
    have := h1.const_mul w
    rw [mul_zero] at this
    exact this
  have hc : ContinuousWithinAt li2 (Metric.closedBall 0 1) 0 :=
    n75_t_li2_contOn 0 (by simp)
  have h2 : Tendsto (fun x : ℝ ↦ li2 (w * (Real.exp (-x) : ℂ))) atTop (𝓝 (li2 0)) := by
    refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hp, ?_⟩)
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact mem_closedBall_zero_iff.2 (n75_t_norm_we hw hx)
  have h3 : li2 0 = 0 := by simp [li2]
  rw [h3] at h2
  have h4 := (Complex.continuous_re.tendsto 0).comp h2
  rw [Complex.zero_re] at h4
  exact h4

/-- `F_w(0) = Re Li₂(w)`. -/
lemma n75_t_F_zero (w : ℂ) : n75_t_F w 0 = (li2 w).re := by simp [n75_t_F]

/-- `Σ_{c<m} ζ^{(c+1)j}` is `m` if `m ∣ j` and `0` otherwise. -/
lemma n75_t_root_sum {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (j : ℕ) :
    ∑ c ∈ range m, ζ ^ ((c + 1) * j) = if m ∣ j then (m : ℂ) else 0 := by
  have e : ∀ c, ζ ^ ((c + 1) * j) = ζ ^ j * (ζ ^ j) ^ c := fun c ↦ by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  simp_rw [e]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd j).2 h]; simp
  · have h1 : ζ ^ j ≠ 1 := fun h' ↦ h ((hζ.pow_eq_one_iff_dvd j).1 h')
    rw [← mul_sum, geom_sum_eq h1, ← pow_mul, mul_comm j m, pow_mul, hζ.pow_eq_one, one_pow,
      sub_self, zero_div, mul_zero]

/-- **Distribution relation**: `Σ_{c<m} Li₂(uζ^{c+1}) = Li₂(u^m)/m`, `‖u‖ ≤ 1`. -/
lemma n75_t_li2_dist {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {u : ℂ}
    (hu : ‖u‖ ≤ 1) : ∑ c ∈ range m, li2 (u * ζ ^ (c + 1)) = li2 (u ^ m) / m := by
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hnorm : ∀ c : ℕ, ‖u * ζ ^ (c + 1)‖ ≤ 1 := fun c ↦ by
    rw [norm_mul, norm_pow, hζn, one_pow, mul_one]; exact hu
  unfold li2
  rw [← Summable.tsum_finsetSum (fun c _ ↦ n75_m_li2_summable (hnorm c))]
  set f : ℕ → ℂ := fun n ↦ u ^ (n + 1) / ((n : ℂ) + 1) ^ 2 * (if m ∣ n + 1 then (m : ℂ) else 0)
    with hf
  have h1 : ∀ n : ℕ, ∑ c ∈ range m, (u * ζ ^ (c + 1)) ^ (n + 1) / ((n : ℂ) + 1) ^ 2 = f n := by
    intro n
    simp only [hf]
    rw [← n75_t_root_sum hζ (n + 1), mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [mul_pow, ← pow_mul, mul_comm (c + 1) (n + 1)]
    ring
  simp_rw [h1]
  set g : ℕ → ℕ := fun k ↦ m * k + (m - 1) with hg
  have hginj : Function.Injective g := fun a b hab ↦ by
    simp only [hg] at hab
    have := Nat.eq_of_mul_eq_mul_left hm (by omega : m * a = m * b)
    exact this
  have hsupp : Function.support f ⊆ Set.range g := by
    intro n hn
    by_contra hng
    apply hn
    simp only [hf]
    rw [if_neg, mul_zero]
    rintro ⟨d, hd⟩
    apply hng
    refine ⟨d - 1, ?_⟩
    simp only [hg]
    have hd1 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · rw [h, mul_zero] at hd; omega
      · exact h
    have : m * d = m * (d - 1) + m := by rw [← mul_add_one]; congr 1; omega
    omega
  rw [← hginj.tsum_eq hsupp]
  have h2 : ∀ k : ℕ, f (g k) = (u ^ m) ^ (k + 1) / ((k : ℂ) + 1) ^ 2 / m := by
    intro k
    have hgk : g k + 1 = m * (k + 1) := by simp only [hg]; rw [mul_add_one]; omega
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [hf]
    rw [if_pos ⟨k + 1, hgk⟩, hgk, ← pow_mul]
    have e : ((g k : ℕ) : ℂ) + 1 = (m : ℂ) * ((k : ℂ) + 1) := by
      have : ((g k + 1 : ℕ) : ℂ) = ((m * (k + 1) : ℕ) : ℂ) := by rw [hgk]
      push_cast at this; exact this
    rw [e]
    field_simp
  simp_rw [h2]
  rw [tsum_div_const]

end MockTheta.N75
