module

public import MockTheta.N73BT62d
public import MockTheta.N73BT62
public import MockTheta.N18T80
import Mathlib.Tactic

/-!
# v71 Theorem 62 (a): `s₀` and `W` at `R = −e^{−ε}`

With `p = e^{−ε}`: `s₀(−p) = Σ_{M≥1} c_M·T_M` (`n73b_t62a_s0_eq`), `T_M = p^{M(M+1)/2}/(p²;p²)_M`
the terms of Lemma P34, case (i) (`b = ½`), and `c_M = Σ_{j<M} (−1)^j p^{jM − j(j+1)/2}` an
alternating sum of decreasing terms, so `1 − p^{M−1} ≤ c_M ≤ 1` (`n73b_t62a_c_bounds`).
-/

@[expose] public section

open Real Set Filter Topology Finset QSeries.Analytic
open MockTheta.N14 MockTheta.N18

noncomputable section

namespace MockTheta.N73

/-- `((n(n+1)/2 : ℕ) : ℝ) = n(n+1)/2`. -/
lemma n73b_t62a_tri (n : ℕ) : ((n * (n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) * (n + 1) / 2 := by
  rw [Nat.cast_div (Nat.even_mul_succ_self n).two_dvd (by norm_num)]; push_cast; ring

/-- The exponent `jM − j(j+1)/2`. -/
def n73b_t62a_e (M j : ℕ) : ℝ := (j : ℝ) * M - (j : ℝ) * (j + 1) / 2

/-- `c_M = Σ_{j<M} (−1)^j e^{−ε(jM − j(j+1)/2)}`. -/
def n73b_t62a_c (ε : ℝ) (M : ℕ) : ℝ :=
  ∑ j ∈ range M, (-1) ^ j * exp (-(ε * n73b_t62a_e M j))

/-- `T_M = p^{M(M+1)/2}/(p²; p²)_M` at `p = e^{−ε}`, as the term of Lemma P34. -/
abbrev n73b_t62a_T (ε : ℝ) (M : ℕ) : ℝ := lapT n73b_t62d_g1 (1 / 2) (1 / 2) 2 2 0 ε M

/-- `1 − e^{−ε(M−1)} ≤ c_M ≤ 1` for `M ≥ 1`. -/
lemma n73b_t62a_c_bounds {ε : ℝ} (hε : 0 < ε) {M : ℕ} (hM : 1 ≤ M) :
    1 - exp (-(ε * (M - 1))) ≤ n73b_t62a_c ε M ∧ n73b_t62a_c ε M ≤ 1 := by
  set F : ℕ → ℝ := fun j ↦ if j < M then exp (-(ε * n73b_t62a_e M j)) else 0 with hF
  have hanti : Antitone F := by
    refine antitone_nat_of_succ_le fun j ↦ ?_
    simp only [hF]
    split_ifs with h1 h2 h2
    · refine exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hε.le))
      simp only [n73b_t62a_e]; push_cast
      have : (j : ℝ) + 1 < M := by exact_mod_cast h1
      nlinarith
    · omega
    · exact (exp_pos _).le
    · exact le_rfl
  have hsum : ∀ n, M ≤ n → ∑ i ∈ range n, (-1) ^ i * F i = n73b_t62a_c ε M := by
    intro n hn
    rw [n73b_t62a_c, ← sum_range_add_sum_Ico _ hn]
    rw [sum_eq_zero (s := Ico M n) fun i hi ↦ by
      rw [Finset.mem_Ico] at hi; simp [hF, show ¬ i < M by omega], add_zero]
    exact sum_congr rfl fun i hi ↦ by rw [Finset.mem_range] at hi; simp [hF, hi]
  have ht : Tendsto (fun n ↦ ∑ i ∈ range n, (-1) ^ i * F i) atTop (𝓝 (n73b_t62a_c ε M)) :=
    tendsto_atTop_of_eventually_const (i₀ := M) hsum
  have h1 := hanti.tendsto_le_alternating_series ht 0
  have h2 := hanti.alternating_series_le_tendsto ht 1
  have hF0 : F 0 = 1 := by simp [hF, show 0 < M by omega, n73b_t62a_e]
  rw [mul_zero, zero_add, sum_range_one, pow_zero, one_mul, hF0] at h1
  refine ⟨?_, h1⟩
  rw [mul_one, sum_range_succ, sum_range_one, pow_zero, one_mul, hF0, pow_one] at h2
  rcases Nat.lt_or_ge 1 M with hM1 | hM1
  · have hF1 : F 1 = exp (-(ε * (M - 1))) := by
      simp only [hF, hM1, ite_true, n73b_t62a_e]; congr 2; push_cast; ring
    rw [hF1] at h2; linarith
  · have hM' : M = 1 := by omega
    subst hM'
    have hc : n73b_t62a_c ε 1 = 1 := by simp [n73b_t62a_c, n73b_t62a_e]
    rw [hc]; simp

lemma n73b_t62a_pe (ε : ℝ) (n : ℕ) : exp (-ε) ^ n = exp (-(n * ε)) := by
  rw [← exp_nat_mul]; ring_nf

lemma n73b_t62a_term_j (ε : ℝ) {M j : ℕ} (hj : j < M) :
    -((-1) ^ M * exp (-ε) ^ (M ^ 2) * ((-1) ^ (M - 1 - j) *
      (exp (-ε) ^ ((M - 1 - j) * (M - 1 - j + 1) / 2))⁻¹)) =
      (-1) ^ j * exp (-(ε * n73b_t62a_e M j)) * exp (-(ε * (M * (M + 1) / 2))) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + j + 1 := ⟨M - 1 - j, by omega⟩
  rw [show k + j + 1 - 1 - j = k by omega, n73b_t62a_pe, n73b_t62a_pe, n73b_t62a_tri,
    ← exp_neg]
  have hs : ((-1 : ℝ) ^ (k + j + 1) * (-1) ^ k) = -(-1) ^ j := by
    rw [← pow_add, show k + j + 1 + k = 2 * k + j + 1 by ring, pow_succ, pow_add, pow_mul]
    norm_num
  have e : -(((k + j + 1 : ℕ) ^ 2 : ℕ) * ε) + -(-((k : ℝ) * (k + 1) / 2 * ε)) =
      -(ε * n73b_t62a_e (k + j + 1) j) + -(ε * ((k + j + 1 : ℕ) * ((k + j + 1 : ℕ) + 1) / 2)) := by
    simp only [n73b_t62a_e]; push_cast; ring
  rw [show ∀ a b c d : ℝ, -(a * c * (b * d)) = -(a * b) * (c * d) by intros; ring, hs,
    ← exp_add, mul_assoc, ← exp_add, e, neg_neg]

lemma n73b_t62a_T_eq {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    n73b_t62a_T ε M = exp (-(ε * (M * (M + 1) / 2))) /
      ∏ k ∈ range M, (1 - exp (-ε) ^ 2 * (exp (-ε) ^ 2) ^ k) := by
  have hk : ∀ k ∈ range M, exp (n73b_t62d_g1 ((2 + k * 2) * ε)) =
      (1 - exp (-ε) ^ 2 * (exp (-ε) ^ 2) ^ k)⁻¹ := by
    intro k _
    have hx : 0 < (2 + k * 2) * ε := by positivity
    have hy : 0 < 1 - exp (-((2 + k * 2) * ε)) := by linarith [n73b_t62d_exp_lt hx]
    rw [n73b_t62d_g1, exp_neg, exp_log hy, ← pow_mul, n73b_t62a_pe, n73b_t62a_pe, ← exp_add]
    congr 3; push_cast; ring
  rw [n73b_t62a_T, lapT, exp_add, add_zero, exp_sum, prod_congr rfl hk, prod_inv_distrib,
    div_eq_mul_inv]
  congr 2; ring

/-- The terms of `s₀(−p)`: `−(−1)^M p^{M²}σ_M/(p²;p²)_M = c_M·T_M` at `p = e^{−ε}`. -/
lemma n73b_t62a_term {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    -((-1) ^ M * (exp (-ε) : ℂ) ^ (M ^ 2) * n14_sigma (exp (-ε) : ℂ) M /
      qPochhammer ((exp (-ε) : ℂ) ^ 2) ((exp (-ε) : ℂ) ^ 2) M) =
      ((n73b_t62a_c ε M * n73b_t62a_T ε M : ℝ) : ℂ) := by
  have hR : -((-1) ^ M * exp (-ε) ^ (M ^ 2) *
      (∑ n ∈ range M, (-1) ^ n * (exp (-ε) ^ (n * (n + 1) / 2))⁻¹) /
      ∏ k ∈ range M, (1 - exp (-ε) ^ 2 * (exp (-ε) ^ 2) ^ k)) =
      n73b_t62a_c ε M * n73b_t62a_T ε M := by
    rw [n73b_t62a_T_eq hε, n73b_t62a_c, ← sum_range_reflect, mul_sum, sum_div, ← sum_neg_distrib,
      sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [← neg_div, n73b_t62a_term_j ε hj]
    ring
  rw [← hR, n14_sigma, qPochhammer]
  push_cast
  rfl

lemma n73b_t62a_c_nonneg {ε : ℝ} (hε : 0 < ε) (M : ℕ) : 0 ≤ n73b_t62a_c ε M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [n73b_t62a_c]
  · have h := (n73b_t62a_c_bounds hε hM).1
    have : exp (-(ε * (M - 1))) ≤ 1 := by
      rw [exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hε.le (by have : (1 : ℝ) ≤ M := by exact_mod_cast hM
                                 linarith)
    linarith

lemma n73b_t62a_c_le_one {ε : ℝ} (hε : 0 < ε) (M : ℕ) : n73b_t62a_c ε M ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [n73b_t62a_c]
  · exact (n73b_t62a_c_bounds hε hM).2

/-- `1.6 ≤ φ`. -/
lemma n73b_t62a_gold_ge : (8 / 5 : ℝ) ≤ goldenRatio := by
  have h : (11 / 5 : ℝ) ≤ √5 := by
    rw [show (11 / 5 : ℝ) = √((11 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [goldenRatio]; linarith

/-- At `n* = ⌊log φ/ε⌋`, `ε ≤ 1/10`: `c_{n*} ≥ 1/5`. -/
lemma n73b_t62a_c_star {ε : ℝ} (hε : 0 < ε) (h10 : ε ≤ 1 / 10) :
    1 / 5 ≤ n73b_t62a_c ε ⌊log goldenRatio / ε⌋₊ := by
  set ξ := log goldenRatio
  have hg := n73b_t62a_gold_ge
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  have hξ : 3 / 8 ≤ ξ := by
    have := Real.one_sub_inv_le_log_of_pos hφ0
    have : goldenRatio⁻¹ ≤ 5 / 8 := by
      rw [inv_le_comm₀ hφ0 (by norm_num)]; linarith
    linarith
  set n := ⌊ξ / ε⌋₊
  have hn1 : (ξ / ε) < n + 1 := Nat.lt_floor_add_one _
  have hge : 1 ≤ ξ / ε := by rw [le_div_iff₀ hε]; linarith
  have hn : 1 ≤ n := Nat.le_floor (by exact_mod_cast hge)
  have h := (n73b_t62a_c_bounds hε hn).1
  have hlt : ξ - 1 / 5 < ε * (n - 1) := by
    have : ξ < ε * (n + 1) := by rwa [div_lt_iff₀ hε, mul_comm] at hn1
    nlinarith
  have hexp : exp (-(ε * (n - 1))) ≤ goldenRatio⁻¹ * exp (1 / 5) := by
    calc exp (-(ε * (n - 1))) ≤ exp (-(ξ - 1 / 5)) := exp_le_exp.2 (by linarith)
      _ = goldenRatio⁻¹ * exp (1 / 5) := by
        rw [neg_sub, sub_eq_add_neg, exp_add, exp_neg, exp_log hφ0]; ring
  have he : exp (1 / 5) ≤ 5 / 4 := by
    have h1 := add_one_le_exp (-(1 / 5) : ℝ)
    have h2 : exp (1 / 5) * exp (-(1 / 5)) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (1 / 5 : ℝ)]
  have hi : goldenRatio⁻¹ ≤ 5 / 8 := by rw [inv_le_comm₀ hφ0 (by norm_num)]; linarith
  have : goldenRatio⁻¹ * exp (1 / 5) ≤ 4 / 5 := by
    calc goldenRatio⁻¹ * exp (1 / 5) ≤ 5 / 8 * (5 / 4) :=
          mul_le_mul hi he (exp_pos _).le (by norm_num)
      _ ≤ 4 / 5 := by norm_num
  linarith

/-- `(p; p²)∞` at `p = e^{−ε}` is a real number in `(0, 1]`. -/
lemma n73b_t62a_Pi {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℝ, qPochhammerInf (exp (-ε) : ℂ) ((exp (-ε) : ℂ) ^ 2) = P ∧ 0 < P ∧ P ≤ 1 := by
  set p := exp (-ε)
  have hp0 : 0 < p := exp_pos _
  have hp1 : p < 1 := n73b_t62d_exp_lt hε
  have hq : ‖p ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]; nlinarith
  have hqc : ‖(p : ℂ) ^ 2‖ < 1 := by rw [norm_pow, Complex.norm_real]; rwa [← norm_pow]
  have hmem := qPochhammerInf_real_mem hp0.le hp1.le (sq_nonneg p)
    (by rwa [Real.norm_of_nonneg (sq_nonneg p)] at hq)
  have hne : qPochhammerInf p (p ^ 2) ≠ 0 := qPochhammerInf_ne_zero _ hq fun i h ↦ by
    have : p * (p ^ 2) ^ i < 1 := by
      have := pow_le_one₀ (n := i) (sq_nonneg p) (by nlinarith : p ^ 2 ≤ 1)
      nlinarith
    linarith
  refine ⟨qPochhammerInf p (p ^ 2), ?_, lt_of_le_of_ne hmem.1 (Ne.symm hne), hmem.2⟩
  have h1 := tendsto_qPochhammer_qPochhammerInf (p : ℂ) hqc
  have h2 := (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_qPochhammer_qPochhammerInf p hq)
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  simp only [Function.comp_apply, qPochhammer]
  push_cast
  rfl

/-- **Theorem 62 (a)** of v71: at `R = −e^{−ε}`, `0 < ε ≤ ε₀`: `s₀(R) > 0`, `W(R) = s₀(R) + θ`
with `0 < θ < 1`, and `c·ε^κ·e^{π²/(20ε)} ≤ s₀(R) ≤ C·ε^{−κ}·e^{π²/(20ε)}`.

Scope: for every `ε₀ ∈ (0, 1/10]` there are `c, C, κ > 0`; `s₀(R)` is `n18_s0 (−R)` (as in
`n73b_lemmaP35`), `W = n18_W`; the values are the real numbers `s`, `θ`. Proof as in the text:
`s₀(−p) = Σ c_M·T_M` with `1 − p^{M−1} ≤ c_M ≤ 1`, the `T_M` are the terms of Lemma P34,
case (i), `b = ½` (`Φ* = π²/20` at `ξ* = log φ`, `n73b_t62d_max1`), `c_{n*} ≥ 1/5`, and
`θ = (p; p²)∞·𝔪(p) ∈ (0, 1)` by Theorem 62 (c), second part.
[formalises: v71 Theorem 62 (a)] -/
theorem n73b_theorem62_a {ε₀ : ℝ} (hε₀ : 0 < ε₀) (h10 : ε₀ ≤ 1 / 10) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ s θ : ℝ, n18_s0 (exp (-ε) : ℂ) = s ∧ n18_W (-(exp (-ε) : ℂ)) = s + θ ∧ 0 < s ∧
        0 < θ ∧ θ < 1 ∧ c * ε ^ κ * exp (π ^ 2 / (20 * ε)) ≤ s ∧
        s ≤ C * ε ^ (-κ) * exp (π ^ 2 / (20 * ε)) := by
  have hξ : (0 : ℝ) ≤ log goldenRatio := (log_pos one_lt_goldenRatio).le
  obtain ⟨c, hc, C, hC, κ, hκ, h⟩ := (MockTheta.N60.n60_lemmaP34 (b := 1 / 2) (α := 2) (m := 0)
    (fun _ hs ↦ n73b_t62d_g1_pos hs) n73b_t62d_g1_anti n73b_t62d_g1_int
    (fun _ hs hs1 ↦ n73b_t62d_g1_log hs hs1) (by norm_num) two_pos le_rfl zero_le_one).2
    _ hξ n73b_t62d_max1.1 ε₀ hε₀
  refine ⟨c / 5, by positivity, C, hC, κ, hκ, fun ε hε hεε ↦ ?_⟩
  obtain ⟨hs, h2, h3, h4⟩ := h ε hε hεε
  rw [n73b_t62d_max1.2, div_div] at h2 h4
  have hT0 : ∀ M, 0 ≤ n73b_t62a_T ε M := fun M ↦ (exp_pos _).le
  have hsum : Summable fun M ↦ n73b_t62a_c ε M * n73b_t62a_T ε M :=
    Summable.of_nonneg_of_le (fun M ↦ mul_nonneg (n73b_t62a_c_nonneg hε M) (hT0 M))
      (fun M ↦ mul_le_of_le_one_left (hT0 M) (n73b_t62a_c_le_one hε M)) hs
  set S := ∑' M, n73b_t62a_c ε M * n73b_t62a_T ε M
  have hS : n18_s0 (exp (-ε) : ℂ) = S := by
    rw [n18_s0, ← tsum_neg, Complex.ofReal_tsum]
    exact tsum_congr fun M ↦ by rw [← n73b_t62a_term hε M]
  have hup : S ≤ C * ε ^ (-κ) * exp (π ^ 2 / (20 * ε)) :=
    (hsum.tsum_le_tsum (fun M ↦ mul_le_of_le_one_left (hT0 M) (n73b_t62a_c_le_one hε M)) hs).trans
      h4
  set n := ⌊log goldenRatio / ε⌋₊
  have hlow : c / 5 * ε ^ κ * exp (π ^ 2 / (20 * ε)) ≤ S := by
    have h5 := n73b_t62a_c_star hε (hεε.trans h10)
    calc c / 5 * ε ^ κ * exp (π ^ 2 / (20 * ε))
        = 1 / 5 * (c * ε ^ κ * exp (π ^ 2 / (20 * ε))) := by ring
      _ ≤ n73b_t62a_c ε n * n73b_t62a_T ε n := mul_le_mul h5 h2 (by positivity)
          (n73b_t62a_c_nonneg hε n)
      _ ≤ S := hsum.le_tsum n fun M _ ↦ mul_nonneg (n73b_t62a_c_nonneg hε M) (hT0 M)
  obtain ⟨P, hP, hP0, hP1⟩ := n73b_t62a_Pi hε
  obtain ⟨m, hm, hm0, hm1⟩ := n73b_frakm_pos_lt_one (exp_pos (-ε)) (n73b_t62d_exp_lt hε)
  refine ⟨S, P * m, hS, ?_, lt_of_lt_of_le (by positivity) hlow, by positivity, ?_, hlow, hup⟩
  · rw [n18_W, neg_neg, neg_sq, hS, hP, hm]; push_cast; ring
  · nlinarith

end MockTheta.N73
