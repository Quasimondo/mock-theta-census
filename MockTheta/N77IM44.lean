module

public import MockTheta.N77IM42
import Mathlib.Tactic

/-!
# v166 Observation M44 (a) at the roots of even order

The radial limit of `σ_r = G(q^r)` at a primitive root of unity `ζ` of order `2M` is the
terminating sum `1 + Σ_{i<2M} (−1)^i ζ^{r+i}(ζ^r; ζ)_i` of Lemma P159 (iii). Proof: by Lemma P162
(c) with `J = M`, `G(q^r) − P^{(M)}(q^r)` is at most `C₁|(−q; q)_M| + C₂t⁻¹e^{−c/t}`, which tends
to `0` because `(−ζ; ζ)_M` contains the factor `1 + ζ^M = 0`; `P^{(M)}(q^r)` is continuous in `q`,
and its value at `ζ` is the terminating sum by Lemma P159 (iii).
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N77

open MockTheta.N55 MockTheta.N57 MockTheta.N74 MockTheta.RK

lemma n77_ii_poch_cont (n : ℕ) : Continuous fun q : ℂ ↦ qPochhammer (-q) q n := by
  unfold qPochhammer
  fun_prop

lemma n77_ii_PJ_cont {ζ : ℂ} (hζ : ζ ≠ 0) (M r : ℕ) :
    ContinuousAt (fun q : ℂ ↦ rk_PJ q M (q ^ r)) ζ := by
  unfold rk_PJ
  have hi : ContinuousAt (fun q : ℂ ↦ (q ^ r)⁻¹) ζ :=
    (continuous_pow r).continuousAt.inv₀ (pow_ne_zero r hζ)
  have hp := fun j ↦ (n77_ii_poch_cont j).continuousAt (x := ζ)
  fun_prop

lemma n77_ii_poch_root {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    qPochhammer (-ζ) ζ M = 0 := by
  have hm : ζ ^ M = -1 := by
    have h1 : (ζ ^ M) ^ 2 = 1 := by rw [← pow_mul, mul_comm, hζ.pow_eq_one]
    rcases sq_eq_one_iff.1 h1 with h | h
    · exact absurd h (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega))
    · exact h
  rw [show M = (M - 1) + 1 by omega, qPochhammer, prod_range_succ]
  refine mul_eq_zero_of_right _ ?_
  rw [show M - 1 = M - 1 from rfl, neg_mul, sub_neg_eq_add, ← pow_succ',
    show M - 1 + 1 = M by omega, hm]
  ring

/-- The terminating sum is the value of `P^{(M)}(ζ^r)`. -/
lemma n77_ii_PJ_root {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (r : ℕ) :
    rk_PJ ζ M (ζ ^ r) =
      1 + ∑ i ∈ range (2 * M), (-1) ^ i * ζ ^ (r + i) * qPochhammer (ζ ^ r) ζ i := by
  have hz0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h := rk_P159_iii hM hζ (r : ℤ)
  simp only [zpow_natCast] at h
  rw [show ∑ i ∈ range (2 * M), (-1) ^ i * ζ ^ (r + i) * qPochhammer (ζ ^ r) ζ i =
    ∑ i ∈ range (2 * M), (-1) ^ i * ζ ^ ((r : ℤ) + (i : ℤ)) * qPochhammer (ζ ^ r) ζ i by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← Nat.cast_add, zpow_natCast]]
  rw [h, rk_PJ]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
    ← zpow_mul, ← zpow_add₀ hz0]
  congr 2
  push_cast; ring

/-- **v166 Observation M44 (a) at the roots of even order.** For a primitive root of unity `ζ`
of order `2M` and `r ≥ 0`, the radial limit of `σ_r(q) = G(q^r)` at `ζ` (`q = ζe^{−t}`, `t → 0+`)
is `1 + Σ_{i<2M} (−1)^i ζ^{r+i}(ζ^r; ζ)_i`. -/
theorem n77_ii_M44a {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (r : ℕ) :
    Tendsto (fun t : ℝ ↦ n55d_G (ζ * cexp (-t)) ((ζ * cexp (-t)) ^ r)) (𝓝[>] 0)
      (𝓝 (1 + ∑ i ∈ range (2 * M), (-1) ^ i * ζ ^ (r + i) * qPochhammer (ζ ^ r) ζ i)) := by
  have hz0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hnorm : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  obtain ⟨C₁, C₂, c, t₀, hc, ht₀, h⟩ := n55d_P162_c hζ hM M (δ := 1 / 2) (by norm_num)
    (by norm_num)
  -- the path `q(t) = ζe^{−t}` tends to `ζ`
  have hq : Tendsto (fun t : ℝ ↦ ζ * cexp (-t)) (𝓝[>] 0) (𝓝 ζ) := by
    have : Continuous fun t : ℝ ↦ ζ * cexp (-(t : ℂ)) := by fun_prop
    have h0 := this.tendsto 0
    simp only [ofReal_zero, neg_zero, Complex.exp_zero, mul_one] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  have hP := ((n77_ii_PJ_cont hz0 M r).tendsto.comp hq)
  rw [n77_ii_PJ_root hζ hM r] at hP
  have hpoch : Tendsto (fun t : ℝ ↦ ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) M‖)
      (𝓝[>] 0) (𝓝 0) := by
    have := ((n77_ii_poch_cont M).tendsto ζ).comp hq
    rw [n77_ii_poch_root hζ hM] at this
    simpa using this.norm
  have hg : Tendsto (fun t : ℝ ↦ C₁ * ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) M‖ +
      C₂ * (t⁻¹ * Real.exp (-c / t))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hpoch.const_mul C₁).add ((n77_ii_inv_exp_tendsto hc).const_mul C₂)
  have htau : Tendsto (fun t : ℝ ↦ n55d_tau (ζ * cexp (-t)) M ((ζ * cexp (-t)) ^ r))
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg _) ?_ hg
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min t₀ (1 / (2 * (r + 1))) by positivity)]
      with t ht
    have ht0 : 0 < t := ht.1
    have htt : t ≤ t₀ := ht.2.le.trans (min_le_left _ _)
    have htr : t ≤ 1 / (2 * (r + 1)) := ht.2.le.trans (min_le_right _ _)
    have hz : ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ ((ζ * cexp (-t)) ^ r) ^ (2 * M) = y := by
      refine ⟨Real.exp (-t) ^ (r * (2 * M)), by positivity, pow_le_one₀ (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (by linarith)), ?_⟩
      rw [← pow_mul, mul_pow, mul_comm r, pow_mul ζ, hζ.pow_eq_one, one_pow, one_mul]
      push_cast
      ring
    have hδ : 1 / 2 ≤ ‖(ζ * cexp (-t)) ^ r‖ := by
      rw [norm_pow, norm_mul, hnorm, one_mul, Complex.norm_exp, neg_re, ofReal_re,
        ← Real.exp_nat_mul]
      have h1 := Real.add_one_le_exp ((r : ℝ) * -t)
      have h2 : (r : ℝ) * t ≤ 1 / 2 := by
        rw [le_div_iff₀ (by positivity)] at htr
        nlinarith
      linarith
    have hb := h t ht0 htt _ hz hδ
    simpa only [mul_assoc] using hb
  have := hP.add htau
  rw [add_zero] at this
  refine this.congr fun t ↦ ?_
  simp only [Function.comp, n55d_tau]
  ring

/-- **v166 Observation M44**, (a) at the roots of even order and (b). (a) For a primitive root of
unity `ζ` of order `2M` and `r ≥ 0`, the radial limit of `σ_r(q) = G(q^r)` at `ζ` is the
terminating sum `1 + Σ_{i<2M} (−1)^i ζ^{r+i}(ζ^r; ζ)_i` of Lemma P159 (iii). (b) At every root of
even order the expansion of Theorem 158 for `d259 = 𝔉_B(1, 0)` holds: with `q = ζe^{−t}`,
`|d259 + 2Σ_{j=1}^{J}(−q; q)_{j−1}Φ(−2j)| ≤ C t^{⌊(J+M)/(2M)⌋ − 2} e^{π²/(15(2M)²t)}`.

Scope: (a) the radial limit is `t → 0+` along `q = ζe^{−t}`, for every `r ∈ ℕ`; (b) is
`n74_a_M44` (the class-B part of `n74_a_T160`). Not formalised: (a) at roots of odd order (the
text checks `e(1/3)`, `e(1/5)` numerically).
[formalises: v166 Observation M44 (a at roots of even order and b)] -/
theorem n77_ii_obsM44 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ r : ℕ, Tendsto (fun t : ℝ ↦ n55d_G (ζ * cexp (-t)) ((ζ * cexp (-t)) ^ r)) (𝓝[>] 0)
      (𝓝 (1 + ∑ i ∈ range (2 * M), (-1) ^ i * ζ ^ (r + i) * qPochhammer (ζ ^ r) ζ i))) ∧
    ∀ J : ℕ, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n74_a_FB ζ t 1 0 + 2 * ∑ j ∈ range J,
          qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j *
          (ζ * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - (1 : ℕ))) *
            n74_a_Phi ζ t ((0 : ℕ) - (j + 1 : ℕ))‖ ≤
        C * t ^ ((J + M) / (2 * M)) / t ^ 2 * Real.exp (n74_a_H M / t) :=
  ⟨n77_ii_M44a hζ hM, n74_a_M44 hζ hM⟩

end MockTheta.N77
