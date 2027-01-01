module

public import MockTheta.N6C101
public import QSeries.Analytic.GaussSumBound
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# v69 Theorem 58 (a) and v70 Theorem 61 (a): `φ₀`, `φ₁` near the unit circle

* `n73c_theorem58_a`: for `|r| < 1`, `ε = log(1/|r|)`: `|φ₀(r)|` and `|φ₁(r)/r|` are at most
  `(1 + √(π/ε))·e^{(log 2)²/(4ε)}`.
* `n73c_theorem61_a`: `φ₀(r) → 1` and `φ₁(r) → −1` as `r → −1` along the radius.

`φ₀ = N6.n6_c101_phi0`, `φ₁ = N6.n6_c101_phi1` (the series `Σ r^{n²}(−r; r²)_n`,
`Σ r^{(n+1)²}(−r; r²)_n`).
-/

@[expose] public section

open Complex Filter Topology Finset MockTheta.N6
open scoped QTheory Real

noncomputable section

namespace MockTheta.N73

lemma n73c_mul_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

/-- `|(−r; r²)_n| ≤ 2ⁿ` for `|r| ≤ 1`. -/
lemma n73c_norm_poch_le {r : ℂ} (hr : ‖r‖ ≤ 1) (n : ℕ) : ‖(-r; r ^ 2)_n‖ ≤ 2 ^ n := by
  rw [qPochhammer, norm_prod]
  calc ∏ i ∈ range n, ‖1 - -r * (r ^ 2) ^ i‖ ≤ ∏ _i ∈ range n, (2 : ℝ) := by
        refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, norm_neg, norm_pow, norm_pow]
        have : ‖r‖ * (‖r‖ ^ 2) ^ i ≤ 1 :=
          n73c_mul_le_one hr (by positivity) (pow_le_one₀ (by positivity)
            (pow_le_one₀ (norm_nonneg _) hr))
        linarith
    _ = 2 ^ n := by simp

/-- The common bound of the terms: `|r|^{n²}·2ⁿ = e^{−εn² + n·log 2}`. -/
lemma n73c_term_eq {r : ℂ} (hr0 : r ≠ 0) (n : ℕ) :
    ‖r‖ ^ (n ^ 2) * 2 ^ n =
      Real.exp (-Real.log ‖r‖⁻¹ * (n : ℝ) ^ 2 + Real.log 2 * n) := by
  have hr : 0 < ‖r‖ := norm_pos_iff.2 hr0
  rw [Real.exp_add, Real.log_inv, neg_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos hr,
    ← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
  push_cast; ring_nf

/-- **Theorem 58 (a)** of v69. For `|r| < 1` and `ε = log(1/|r|)`:
`|φ₀(r)| ≤ (1 + √(π/ε))·e^{(log 2)²/(4ε)}` and `|φ₁(r)/r| ≤ (1 + √(π/ε))·e^{(log 2)²/(4ε)}`.

Scope: `φ₀ = N6.n6_c101_phi0`, `φ₁ = N6.n6_c101_phi1`; at `r = 0` (where Lean's `log` gives
`ε = 0` and the bound reads `1`) the statement holds as well.
[formalises: v69 Theorem 58 (a)] -/
theorem n73c_theorem58_a {r : ℂ} (hr : ‖r‖ < 1) :
    ‖n6_c101_phi0 r‖ ≤ (1 + √(π / Real.log ‖r‖⁻¹)) *
        Real.exp (Real.log 2 ^ 2 / (4 * Real.log ‖r‖⁻¹)) ∧
      ‖n6_c101_phi1 r / r‖ ≤ (1 + √(π / Real.log ‖r‖⁻¹)) *
        Real.exp (Real.log 2 ^ 2 / (4 * Real.log ‖r‖⁻¹)) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · have h0 : n6_c101_phi0 0 = 1 := by
      rw [n6_c101_phi0, tsum_eq_single 0 fun n hn ↦ by simp [hn]]; simp
    simp [h0]
  have hrpos : 0 < ‖r‖ := norm_pos_iff.2 hr0
  have hε : 0 < Real.log ‖r‖⁻¹ := Real.log_pos (one_lt_inv_iff₀.2 ⟨hrpos, hr⟩)
  obtain ⟨hs, hle⟩ := QSeries.Analytic.tsum_exp_quad_le hε (Real.log 2)
  simp_rw [← n73c_term_eq hr0] at hs hle
  have hr1 : ‖r‖ ≤ 1 := hr.le
  constructor
  · refine (tsum_of_norm_bounded hs.hasSum fun n ↦ ?_).trans hle
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (n73c_norm_poch_le hr1 n) (by positivity)
  · rw [n6_c101_phi1, ← tsum_div_const]
    refine (tsum_of_norm_bounded hs.hasSum fun n ↦ ?_).trans hle
    rw [mul_div_right_comm, norm_mul, norm_div, norm_pow]
    refine mul_le_mul ?_ (n73c_norm_poch_le hr1 n) (norm_nonneg _) (by positivity)
    rw [div_le_iff₀ hrpos, ← pow_succ]
    exact pow_le_pow_of_le_one (norm_nonneg _) hr1
      (Nat.succ_le_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self n) two_ne_zero))

/-! ### Theorem 61 (a) -/

/-- `ϱ^N(1 − ϱ)(N + 1) ≤ 1` for `0 ≤ ϱ ≤ 1`. -/
lemma n73c_pow_mul_one_sub_le {ϱ : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) (N : ℕ) :
    ϱ ^ N * (1 - ϱ) * (N + 1) ≤ 1 := by
  have hgeom : (∑ i ∈ range (N + 1), ϱ ^ i) * (1 - ϱ) = 1 - ϱ ^ (N + 1) := by
    have := geom_sum_mul ϱ (N + 1); linear_combination -this
  have hsum : ((N : ℝ) + 1) * ϱ ^ N ≤ ∑ i ∈ range (N + 1), ϱ ^ i := by
    have : ∑ _i ∈ range (N + 1), ϱ ^ N ≤ ∑ i ∈ range (N + 1), ϱ ^ i :=
      sum_le_sum fun i hi ↦ pow_le_pow_of_le_one h0 h1 (by simp at hi; omega)
    simpa using this
  have : 0 ≤ ϱ ^ (N + 1) := pow_nonneg h0 _
  nlinarith [mul_le_mul_of_nonneg_right hsum (by linarith : (0 : ℝ) ≤ 1 - ϱ)]

/-- `(ϱ; ϱ²)_n` for real `0 ≤ ϱ ≤ 1` lies in `[0, 1]`, and in `[0, 1 − ϱ]` for `n ≥ 1`. -/
lemma n73c_poch_real_bound {ϱ : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) (n : ℕ) :
    0 ≤ (ϱ; ϱ ^ 2)_n ∧ (ϱ; ϱ ^ 2)_n ≤ 1 ∧ (1 ≤ n → (ϱ; ϱ ^ 2)_n ≤ 1 - ϱ) := by
  have hf : ∀ i, 0 ≤ 1 - ϱ * (ϱ ^ 2) ^ i ∧ 1 - ϱ * (ϱ ^ 2) ^ i ≤ 1 := fun i ↦ by
    have a : ϱ * (ϱ ^ 2) ^ i ≤ 1 := n73c_mul_le_one h1 (by positivity)
      (pow_le_one₀ (by positivity) (pow_le_one₀ h0 h1))
    exact ⟨by linarith, by have : 0 ≤ ϱ * (ϱ ^ 2) ^ i := by positivity
                           linarith⟩
  have hn : ∀ n, 0 ≤ (ϱ; ϱ ^ 2)_n ∧ (ϱ; ϱ ^ 2)_n ≤ 1 := fun n ↦
    ⟨prod_nonneg fun i _ ↦ (hf i).1, prod_le_one₀ (fun i _ ↦ (hf i).1) fun i _ ↦ (hf i).2⟩
  refine ⟨(hn n).1, (hn n).2, fun h ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [qPochhammer, prod_range_succ']
  simp only [pow_zero, mul_one]
  have := hn k
  rw [qPochhammer] at this
  have e : ∏ i ∈ range k, (1 - ϱ * (ϱ ^ 2) ^ (i + 1)) ≤ 1 :=
    prod_le_one₀ (fun i _ ↦ (hf _).1) fun i _ ↦ (hf _).2
  have e0 : 0 ≤ ∏ i ∈ range k, (1 - ϱ * (ϱ ^ 2) ^ (i + 1)) := prod_nonneg fun i _ ↦ (hf _).1
  nlinarith

/-- `(−(−ϱ); (−ϱ)²)_n = (ϱ; ϱ²)_n`, cast to `ℂ`. -/
lemma n73c_poch_neg (ϱ : ℝ) (n : ℕ) :
    (-(-(ϱ : ℂ)); (-(ϱ : ℂ)) ^ 2)_n = (((ϱ; ϱ ^ 2)_n : ℝ) : ℂ) := by
  simp [qPochhammer]

lemma n73c_summable_bound : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2 + 1)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left 2)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast; nlinarith [sq_nonneg ((n : ℝ) - 1)]

/-- The general bound: `|(−ϱ)^N(ϱ; ϱ²)_n| ≤ 1/(n² + 1)` for `N ≥ n²`, `0 ≤ ϱ < 1`. -/
lemma n73c_term_bound {ϱ : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) (n N : ℕ) (hN : n ^ 2 ≤ N) :
    ‖(-(ϱ : ℂ)) ^ N * (((ϱ; ϱ ^ 2)_n : ℝ) : ℂ)‖ ≤ 1 / ((n : ℝ) ^ 2 + 1) := by
  obtain ⟨p0, p1, p2⟩ := n73c_poch_real_bound h0 h1 n
  rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg p0, le_div_iff₀ (by positivity)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, mul_one]
    exact n73c_mul_le_one (pow_le_one₀ h0 h1) p0 p1
  · have h2 := p2 hn
    have h3 := n73c_pow_mul_one_sub_le h0 h1 N
    have hNr : ((n : ℝ) ^ 2 + 1) ≤ N + 1 := by exact_mod_cast Nat.add_le_add_right hN 1
    have hp : 0 ≤ ϱ ^ N := pow_nonneg h0 N
    calc ϱ ^ N * (ϱ; ϱ ^ 2)_n * ((n : ℝ) ^ 2 + 1) ≤ ϱ ^ N * (1 - ϱ) * (N + 1) := by
          gcongr
      _ ≤ 1 := h3

/-- The terms `(−ϱ)^N(ϱ; ϱ²)_n` with `n ≥ 1` tend to `0` as `ϱ → 1`. -/
lemma n73c_term_tendsto (n N : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun ϱ : ℝ ↦ (-(ϱ : ℂ)) ^ N * (((ϱ; ϱ ^ 2)_n : ℝ) : ℂ)) (𝓝[<] 1) (𝓝 0) := by
  have hc : Continuous (fun ϱ : ℝ ↦ (-(ϱ : ℂ)) ^ N * (((ϱ; ϱ ^ 2)_n : ℝ) : ℂ)) := by
    unfold qPochhammer; fun_prop
  have h1 : (1 : ℝ) ∈ Set.univ := trivial
  have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  convert this using 2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [qPochhammer]

/-- **Theorem 61 (a)** of v70. `φ₀(r) → 1` and `φ₁(r) → −1` as `r → −1` along the radius:
`φ₀(−ϱ) → 1`, `φ₁(−ϱ) → −1` as `ϱ → 1⁻`.

Scope: `φ₀ = N6.n6_c101_phi0`, `φ₁ = N6.n6_c101_phi1`, `r = −ϱ` with real `ϱ ↑ 1`.
[formalises: v70 Theorem 61 (a)] -/
theorem n73c_theorem61_a :
    Tendsto (fun ϱ : ℝ ↦ n6_c101_phi0 (-(ϱ : ℂ))) (𝓝[<] 1) (𝓝 1) ∧
      Tendsto (fun ϱ : ℝ ↦ n6_c101_phi1 (-(ϱ : ℂ))) (𝓝[<] 1) (𝓝 (-1)) := by
  have hev : ∀ᶠ ϱ : ℝ in 𝓝[<] 1, 0 ≤ ϱ ∧ ϱ ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ϱ hϱ
    exact ⟨hϱ.1.le, hϱ.2.le⟩
  constructor
  · have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[<] (1 : ℝ))
      (f := fun ϱ n ↦ (-(ϱ : ℂ)) ^ (n ^ 2) * (((ϱ; ϱ ^ 2)_n : ℝ) : ℂ))
      (g := fun n ↦ if n = 0 then 1 else 0) n73c_summable_bound (fun n ↦ ?_) ?_
    · rw [tsum_ite_eq] at h
      refine h.congr fun ϱ ↦ ?_
      rw [n6_c101_phi0]; congr 1; funext n; rw [n73c_poch_neg]
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [qPochhammer]
      · simpa [hn.ne'] using n73c_term_tendsto n (n ^ 2) hn
    · filter_upwards [hev] with ϱ hϱ n using n73c_term_bound hϱ.1 hϱ.2 n _ le_rfl
  · have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[<] (1 : ℝ))
      (f := fun ϱ n ↦ (-(ϱ : ℂ)) ^ ((n + 1) ^ 2) * (((ϱ; ϱ ^ 2)_n : ℝ) : ℂ))
      (g := fun n ↦ if n = 0 then -1 else 0) n73c_summable_bound (fun n ↦ ?_) ?_
    · rw [tsum_ite_eq] at h
      refine h.congr fun ϱ ↦ ?_
      rw [n6_c101_phi1]; congr 1; funext n; rw [n73c_poch_neg]
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [zero_add, one_pow, pow_one, qPochhammer, range_zero, prod_empty,
          Complex.ofReal_one, mul_one, ite_true]
        have := ((Complex.continuous_ofReal).tendsto 1).mono_left
          (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
        simpa using this
      · simpa [hn.ne'] using n73c_term_tendsto n ((n + 1) ^ 2) hn
    · filter_upwards [hev] with ϱ hϱ n
      exact n73c_term_bound hϱ.1 hϱ.2 n _ (Nat.pow_le_pow_left (Nat.le_succ n) 2)

end MockTheta.N73
