module

public import MockTheta.N74AC33
import Mathlib.Tactic

/-!
# v168 Corollary 35: the two classes divided by `E` at a root of even order

`ζ` a primitive root of unity of even order `N = 2M`, `q = ζe^{−t}`. With `J = 5N`
(`ν(J) = 5`) the errors of Theorem 160 are `o(E)` by Theorem 161 (i); the terms of the expansion
tend to `(−ζ; ζ)_j ζ^{…} λ_{…}` by Theorem 161 (iii), and `(−ζ; ζ)_j = 0` for `j ≥ M`. In
class A the `k₀` first terms are `O(t^{−n−1})`, which is `o(E)`.

* `n74_a_C35B`, `n74_a_C35A`: the limits;
* `n74_a_tlog`: `t·log|𝔉| → π²/(15N²)` where the limit is not `0`;
* `n74_a_Lam_rec`: `Λ_e + Λ_{e+2} = ζ^{1+e/2}Λ_{e+4}`;
* `n74_a_C35`: the corollary.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.N69

variable {M : ℕ} {ζ : ℂ}

section Generic

lemma n74_a_E_lower (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      c * t * Real.exp (n74_a_H M / t) ≤ ‖n74_a_E M ζ t‖ := by
  obtain ⟨⟨c, C, t₀, hc, ht₀, hb⟩, -⟩ := n74_a_T161 hζ hM
  exact ⟨c, t₀, hc, ht₀, fun t ht htt ↦ (hb t ht htt).1⟩

lemma n74_a_H_pos (hM : 0 < M) : 0 < n74_a_H M := by
  unfold n74_a_H
  have : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  positivity

/-- Squeeze: `‖f t‖ ≤ K·t` near `0+` gives `f → 0`. -/
lemma n74_a_tendsto_zero_of_le {f : ℝ → ℂ} {K : ℝ}
    (h : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ‖f t‖ ≤ K * t) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨t₀, ht₀, hb⟩ := h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hK : Tendsto (fun t : ℝ ↦ K * t) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ ↦ K * t) (𝓝 0) (𝓝 (K * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hK
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < t₀ :=
    mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨t₀, ht₀, fun t ht ↦ ht⟩
  filter_upwards [hev] with t ht
  exact hb t ht.1 ht.2.le

/-- `‖f‖ ≤ C·t^a/t^b·e^{π²/(15N²t)}` with `a ≥ b + 2` gives `f/E → 0`. -/
lemma n74_a_div_E_of_bound (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {f : ℝ → ℂ} {C : ℝ}
    {a b : ℕ} (hab : b + 2 ≤ a)
    (hf : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖f t‖ ≤ C * t ^ a / t ^ b * Real.exp (n74_a_H M / t)) :
    Tendsto (fun t ↦ f t / n74_a_E M ζ t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, t₁, hc, ht₁, hE⟩ := n74_a_E_lower hζ hM
  obtain ⟨t₂, ht₂, hb⟩ := hf
  refine n74_a_tendsto_zero_of_le (K := |C| / c) ⟨min (min t₁ t₂) 1, by positivity,
    fun t ht htt ↦ ?_⟩
  simp only [le_min_iff] at htt
  obtain ⟨⟨h1, h2⟩, h3⟩ := htt
  have hEl := hE t ht h1
  have hEp : 0 < ‖n74_a_E M ζ t‖ := lt_of_lt_of_le (by positivity) hEl
  rw [norm_div, div_le_iff₀ hEp]
  have hab' : t ^ a ≤ t ^ b * t ^ 2 := by
    rw [← pow_add]; exact pow_le_pow_of_le_one ht.le h3 (by omega)
  calc ‖f t‖ ≤ C * t ^ a / t ^ b * Real.exp (n74_a_H M / t) := hb t ht h2
    _ ≤ |C| * (t ^ b * t ^ 2) / t ^ b * Real.exp (n74_a_H M / t) := by
        gcongr
        · exact le_abs_self _
    _ = |C| / c * t * (c * t * Real.exp (n74_a_H M / t)) := by field_simp
    _ ≤ |C| / c * t * ‖n74_a_E M ζ t‖ := by gcongr

/-- `‖f‖ ≤ A/t^m` gives `f/E → 0`. -/
lemma n74_a_div_E_of_pow (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {f : ℝ → ℂ} {A : ℝ}
    {m : ℕ} (hf : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ‖f t‖ ≤ A / t ^ m) :
    Tendsto (fun t ↦ f t / n74_a_E M ζ t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨t₂, ht₂, hb⟩ := hf
  have hH := n74_a_H_pos hM
  set K := ((m + 2).factorial / n74_a_H M ^ (m + 2) : ℝ)
  refine n74_a_div_E_of_bound hζ hM (a := m + 2) (b := m) (C := |A| * K) le_rfl
    ⟨t₂, ht₂, fun t ht htt ↦ ?_⟩
  refine (hb t ht htt).trans ?_
  have hexp := n74_a_exp_neg_div_le_pow hH ht (m + 2)
  have hE1 : Real.exp (-n74_a_H M / t) * Real.exp (n74_a_H M / t) = 1 := by
    rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  calc A / t ^ m ≤ |A| / t ^ m * (Real.exp (-n74_a_H M / t) * Real.exp (n74_a_H M / t)) := by
        rw [hE1, mul_one]; gcongr; exact le_abs_self _
    _ ≤ |A| / t ^ m * (K * t ^ (m + 2) * Real.exp (n74_a_H M / t)) := by gcongr
    _ = |A| * K * t ^ (m + 2) / t ^ m * Real.exp (n74_a_H M / t) := by ring

end Generic

section Limits

lemma n74_a_q_tendsto (ζ : ℂ) :
    Tendsto (fun t : ℝ ↦ ζ * cexp (-(t : ℂ))) (𝓝[>] 0) (𝓝 ζ) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have : Continuous (fun t : ℝ ↦ ζ * cexp (-(t : ℂ))) := by fun_prop
  simpa using this.tendsto 0

lemma n74_a_negPoch_tendsto (ζ : ℂ) (j : ℕ) :
    Tendsto (fun t : ℝ ↦ qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j) (𝓝[>] 0)
      (𝓝 (qPochhammer (-ζ) ζ j)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  unfold qPochhammer
  have : Continuous (fun t : ℝ ↦ ∏ i ∈ range j,
      (1 - (-(ζ * cexp (-(t : ℂ)))) * (ζ * cexp (-(t : ℂ))) ^ i)) := by fun_prop
  simpa using this.tendsto 0

lemma n74_a_negPoch_zeta_zero (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {j : ℕ}
    (hj : M ≤ j) : qPochhammer (-ζ) ζ j = 0 := by
  unfold qPochhammer
  refine prod_eq_zero (i := M - 1) (mem_range.2 (by omega)) ?_
  have h := n55d_zeta_M hζ hM
  have : ζ * ζ ^ (M - 1) = ζ ^ M := by rw [← pow_succ']; congr 1; omega
  linear_combination this + h

lemma n74_a_nu_five (hM : 0 < M) : (10 * M + M) / (2 * M) = 5 := by
  rw [show 10 * M + M = 2 * M * 5 + M by ring, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt (by omega)]

/-- **Corollary 35, class B**: `𝔉_B(2r − 1, e)/E → −2Σ_{j=1}^{M}(−ζ; ζ)_{j−1}ζ^{j(1−r)}λ_{e−2j}`. -/
theorem n74_a_C35B (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (r : ℕ) (hr : 1 ≤ r) (k : ℕ) :
    Tendsto (fun t ↦ n74_a_FB ζ t r k / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (-2 * ∑ j ∈ range M, qPochhammer (-ζ) ζ j * ζ ^ (((j + 1 : ℕ) : ℤ) * (1 - r)) *
        n74_a_lam M ζ (k - (j + 1 : ℕ)))) := by
  set J := 10 * M
  obtain ⟨C, t₀, ht₀, hb⟩ := n74_a_T160B hζ hM r hr k J
  rw [n74_a_nu_five hM] at hb
  obtain ⟨-, -, hiii, -⟩ := n74_a_T161 hζ hM
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h1 := n74_a_div_E_of_bound hζ hM (a := 5) (b := 2) (by norm_num) ⟨t₀, ht₀, hb⟩
  have h2 : Tendsto (fun t : ℝ ↦ ∑ j ∈ range J, qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j *
      (ζ * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - r)) *
        (n74_a_Phi ζ t (k - (j + 1 : ℕ)) / n74_a_E M ζ t)) (𝓝[>] 0)
      (𝓝 (∑ j ∈ range J, qPochhammer (-ζ) ζ j * ζ ^ (((j + 1 : ℕ) : ℤ) * (1 - r)) *
        n74_a_lam M ζ (k - (j + 1 : ℕ)))) :=
    tendsto_finsetSum _ fun j _ ↦
      ((n74_a_negPoch_tendsto ζ j).mul ((n74_a_q_tendsto ζ).zpow₀ _ (Or.inl hζ0))).mul (hiii _)
  have hsum : ∑ j ∈ range J, qPochhammer (-ζ) ζ j * ζ ^ (((j + 1 : ℕ) : ℤ) * (1 - r)) *
      n74_a_lam M ζ (k - (j + 1 : ℕ)) = ∑ j ∈ range M, qPochhammer (-ζ) ζ j *
        ζ ^ (((j + 1 : ℕ) : ℤ) * (1 - r)) * n74_a_lam M ζ (k - (j + 1 : ℕ)) := by
    rw [← sum_range_add_sum_Ico _ (show M ≤ J by omega)]
    rw [sum_eq_zero (s := Ico M J) fun j hj ↦ by
      rw [n74_a_negPoch_zeta_zero hζ hM (mem_Ico.1 hj).1]; ring, add_zero]
  have h3 := h1.sub (h2.const_mul 2)
  rw [zero_sub, hsum, ← neg_mul] at h3
  refine h3.congr fun t ↦ ?_
  simp only [add_div, mul_div_assoc, sum_div]
  ring

/-- `|T_n(2k)| ≤ e^{|k|n}2^n/t^n` for `0 < t ≤ 1`. -/
lemma n74_a_norm_T_le (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (k : ℤ) (n : ℕ) :
    ‖n74_a_T ζ t k n‖ ≤ Real.exp (|(k : ℝ)| * n) * 2 ^ n / t ^ n := by
  unfold n74_a_T
  rw [norm_div, n74_a_norm_zpow hζ hM]
  have h2t := n55d_one_sub_exp_ge ht ht1
  have hP : (t / 2) ^ n ≤ ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖ := by
    rw [n55d_negPoch_eq, norm_prod]
    calc (t / 2) ^ n = ∏ _i ∈ range n, (t / 2) := by rw [prod_const, card_range]
      _ ≤ _ := by
        refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
        have h := norm_add_le (1 + (ζ * cexp (-t)) ^ (i + 1)) (-(ζ * cexp (-t)) ^ (i + 1))
        rw [add_neg_cancel_right, norm_one, norm_neg, n74_a_norm_q_pow hζ hM] at h
        have : Real.exp (-(((i + 1 : ℕ) : ℝ) * t)) ≤ Real.exp (-t) :=
          Real.exp_le_exp.2 (by push_cast; nlinarith)
        linarith
  have hnum : Real.exp (-((((n : ℤ) ^ 2 + k * n : ℤ) : ℝ) * t)) ≤ Real.exp (|(k : ℝ)| * n) := by
    rw [Real.exp_le_exp]; push_cast
    have h1 : -((k : ℝ) * n) ≤ |(k : ℝ)| * n := by
      have := neg_abs_le (k : ℝ); nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have h2 : 0 ≤ |(k : ℝ)| * n := by positivity
    nlinarith [sq_nonneg (n : ℝ), abs_nonneg (k : ℝ)]
  calc Real.exp (-((((n : ℤ) ^ 2 + k * n : ℤ) : ℝ) * t)) /
        ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖
      ≤ Real.exp (|(k : ℝ)| * n) / (t / 2) ^ n :=
        div_le_div₀ (by positivity) hnum (by positivity) hP
    _ = _ := by rw [div_pow]; field_simp

/-- `|π_s| = |G(−q^s)| ≤ B/t` for `s ≥ 0`, `0 < t ≤ 1` (Lemma P162 (a)). -/
lemma n74_a_norm_pi_le (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (s : ℕ) :
    ‖n55d_G (ζ * cexp (-t)) (-(ζ * cexp (-t)) ^ s)‖ ≤
      (1 + 2 * (2 ^ (2 * M) * Real.exp (n55d_D (2 * M)))) / t := by
  obtain ⟨y, hy0, hy1, hy⟩ := n74_a_mem_R hζ ht.le s
  refine n55d_P162_G hζ hM ht ht1 hy0 hy1 ?_
  rw [Even.neg_pow (even_two_mul M), hy]

/-- **Corollary 35, class A**:
`𝔉_A(2k₀ − 1, e)/E → 2Σ_{j=1}^{M}(−1)^{j−1}(−ζ; ζ)_{j−1}ζ^{j(1−k₀)}λ_{e+2j}`. -/
theorem n74_a_C35A (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (k₀ : ℤ) (k : ℕ) :
    Tendsto (fun t ↦ n74_a_FA ζ t k₀ k / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (2 * ∑ j ∈ range M, (-1) ^ j * qPochhammer (-ζ) ζ j *
        ζ ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) * n74_a_lam M ζ (k + (j + 1 : ℕ)))) := by
  set J := 10 * M
  obtain ⟨C, t₀, ht₀, hb⟩ := n74_a_T160A hζ hM k₀ k J
  rw [n74_a_nu_five hM] at hb
  obtain ⟨-, -, hiii, -⟩ := n74_a_T161 hζ hM
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  set B := 1 + 2 * (2 ^ (2 * M) * Real.exp (n55d_D (2 * M)))
  -- the error
  have h1 := n74_a_div_E_of_bound hζ hM (a := 5) (b := 3) (by norm_num) ⟨t₀, ht₀, hb⟩
  -- the `k₀` first terms with `π`
  have h2 : Tendsto (fun t : ℝ ↦ ∑ n ∈ range k₀.toNat, (n74_a_T ζ t k n *
      n55d_G (ζ * cexp (-t)) (-(ζ * cexp (-t)) ^ (k₀ - n))) / n74_a_E M ζ t) (𝓝[>] 0) (𝓝 0) := by
    rw [show (0 : ℂ) = ∑ _n ∈ range k₀.toNat, (0 : ℂ) by simp]
    refine tendsto_finsetSum _ fun n hn ↦ ?_
    have hn' := mem_range.1 hn
    refine n74_a_div_E_of_pow hζ hM (A := Real.exp (|((k : ℤ) : ℝ)| * n) * 2 ^ n * B)
      (m := n + 1) ⟨1, one_pos, fun t ht ht1 ↦ ?_⟩
    have hs : k₀ - n = (((k₀ - n).toNat : ℕ) : ℤ) := by omega
    rw [hs, zpow_natCast, norm_mul]
    have hT := n74_a_norm_T_le hζ hM ht ht1 k n
    have hπ := n74_a_norm_pi_le hζ hM ht ht1 (k₀ - n).toNat
    calc _ ≤ (Real.exp (|((k : ℤ) : ℝ)| * n) * 2 ^ n / t ^ n) * (B / t) :=
          mul_le_mul hT hπ (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp
  -- the `k₀` first terms of `Φ`
  have h3 : ∀ k' : ℤ, Tendsto (fun t : ℝ ↦ ∑ n ∈ range k₀.toNat, n74_a_T ζ t k' n / n74_a_E M ζ t)
      (𝓝[>] 0) (𝓝 0) := by
    intro k'
    rw [show (0 : ℂ) = ∑ _n ∈ range k₀.toNat, (0 : ℂ) by simp]
    refine tendsto_finsetSum _ fun n _ ↦ ?_
    exact n74_a_div_E_of_pow hζ hM (A := Real.exp (|(k' : ℝ)| * n) * 2 ^ n) (m := n)
      ⟨1, one_pos, fun t ht ht1 ↦ n74_a_norm_T_le hζ hM ht ht1 k' n⟩
  have h4 : Tendsto (fun t : ℝ ↦ ∑ j ∈ range J, (-1) ^ j *
      qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j *
      (ζ * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) *
        (n74_a_Phi ζ t (k + (j + 1 : ℕ)) / n74_a_E M ζ t -
          ∑ n ∈ range k₀.toNat, n74_a_T ζ t (k + (j + 1 : ℕ)) n / n74_a_E M ζ t)) (𝓝[>] 0)
      (𝓝 (∑ j ∈ range J, (-1) ^ j * qPochhammer (-ζ) ζ j *
        ζ ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) * (n74_a_lam M ζ (k + (j + 1 : ℕ)) - 0))) :=
    tendsto_finsetSum _ fun j _ ↦
      ((tendsto_const_nhds.mul (n74_a_negPoch_tendsto ζ j)).mul
        ((n74_a_q_tendsto ζ).zpow₀ _ (Or.inl hζ0))).mul ((hiii _).sub (h3 _))
  have hsum : ∑ j ∈ range J, (-1) ^ j * qPochhammer (-ζ) ζ j *
      ζ ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) * (n74_a_lam M ζ (k + (j + 1 : ℕ)) - 0) =
      ∑ j ∈ range M, (-1) ^ j * qPochhammer (-ζ) ζ j *
        ζ ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) * n74_a_lam M ζ (k + (j + 1 : ℕ)) := by
    rw [← sum_range_add_sum_Ico _ (show M ≤ J by omega)]
    rw [sum_eq_zero (s := Ico M J) fun j hj ↦ by
      rw [n74_a_negPoch_zeta_zero hζ hM (mem_Ico.1 hj).1]; ring, add_zero]
    simp
  have h5 := (h1.add h2).add (h4.const_mul 2)
  rw [zero_add, zero_add, hsum] at h5
  refine h5.congr' ?_
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 :=
    mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨1, one_pos, fun t ht ↦ ht⟩
  filter_upwards [hev] with t ht
  obtain ⟨C', hC'⟩ := n74_a_bounds hζ hM
  have hPhige : ∀ k' : ℤ, n74_a_Phige ζ t k₀.toNat k' =
      n74_a_Phi ζ t k' - ∑ n ∈ range k₀.toNat, n74_a_T ζ t k' n := by
    intro k'
    rw [n74_a_Phi, ← (n74_a_summable_T hC' hζ hM ht.1 ht.2.le k').sum_add_tsum_nat_add k₀.toNat,
      n74_a_Phige]
    ring
  simp only [hPhige]
  simp only [sub_div, mul_div_assoc, sum_div, mul_sub, sum_sub_distrib, mul_sum]
  ring

end Limits

section TLog

/-- `t·log|E| → π²/(15N²)`. -/
lemma n74_a_tlog_E (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    Tendsto (fun t ↦ t * Real.log ‖n74_a_E M ζ t‖) (𝓝[>] 0) (𝓝 (n74_a_H M)) := by
  obtain ⟨⟨c, C, t₀, hc, ht₀, hb⟩, -⟩ := n74_a_T161 hζ hM
  have hupper : ∀ t, 0 < t → t ≤ t₀ → ‖n74_a_E M ζ t‖ ≤ C / t ^ 2 * Real.exp (n74_a_H M / t) := by
    intro t ht htt
    obtain ⟨hlow, hk⟩ := hb t ht htt
    obtain ⟨hs, hsum, -⟩ := hk 0
    refine (norm_tsum_le_tsum_norm ?_).trans (le_trans ?_ hsum)
    · exact hs.comp_injective (fun a b h ↦ by
        have : 2 * M * a = 2 * M * b := h
        exact Nat.eq_of_mul_eq_mul_left (by omega) this)
    · refine Summable.tsum_le_tsum_of_inj (fun b ↦ 2 * M * b) (fun a b h ↦
        Nat.eq_of_mul_eq_mul_left (by omega) h) (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) ?_ hs
      exact hs.comp_injective (fun a b h ↦ Nat.eq_of_mul_eq_mul_left (by omega) h)
  have hlog : Tendsto (fun t : ℝ ↦ Real.log t * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  -- `C > 0` from the two bounds
  have hC : 0 < C := by
    obtain ⟨hlow, -⟩ := hb t₀ ht₀ le_rfl
    have h1 := hupper t₀ ht₀ le_rfl
    have : 0 < C / t₀ ^ 2 * Real.exp (n74_a_H M / t₀) :=
      lt_of_lt_of_le (by positivity) (hlow.trans h1)
    have h2 : 0 < C / t₀ ^ 2 := pos_of_mul_pos_left this (Real.exp_pos _).le
    have := mul_pos h2 (pow_pos ht₀ 2)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have hlo : Tendsto (fun t ↦ t * Real.log c + Real.log t * t + n74_a_H M) (𝓝[>] 0)
      (𝓝 (n74_a_H M)) := by
    have := ((ht.mul_const (Real.log c)).add hlog).add_const (n74_a_H M)
    simpa using this
  have hhi : Tendsto (fun t ↦ t * Real.log C - 2 * (Real.log t * t) + n74_a_H M) (𝓝[>] 0)
      (𝓝 (n74_a_H M)) := by
    have := ((ht.mul_const (Real.log C)).sub (hlog.const_mul 2)).add_const (n74_a_H M)
    simpa using this
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < t₀ :=
    mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨t₀, ht₀, fun t ht ↦ ht⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with t ht
    have hl := (hb t ht.1 ht.2.le).1
    have h1 : Real.log (c * t * Real.exp (n74_a_H M / t)) ≤ Real.log ‖n74_a_E M ζ t‖ :=
      Real.log_le_log (by have := ht.1; positivity) hl
    rw [Real.log_mul (by have := ht.1; positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hc.ne' ht.1.ne'] at h1
    have := mul_le_mul_of_nonneg_left h1 ht.1.le
    have ht0 : t ≠ 0 := ht.1.ne'
    have e : t * (Real.log c + Real.log t + n74_a_H M / t) =
        t * Real.log c + Real.log t * t + n74_a_H M := by field_simp
    linarith
  · filter_upwards [hev] with t ht
    have hl := (hb t ht.1 ht.2.le).1
    have hpos : 0 < ‖n74_a_E M ζ t‖ := lt_of_lt_of_le (by have := ht.1; positivity) hl
    have h1 : Real.log ‖n74_a_E M ζ t‖ ≤ Real.log (C / t ^ 2 * Real.exp (n74_a_H M / t)) :=
      Real.log_le_log hpos (hupper t ht.1 ht.2.le)
    rw [Real.log_mul (by have := ht.1; positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div hC.ne' (by have := ht.1; positivity), Real.log_pow] at h1
    have := mul_le_mul_of_nonneg_left h1 ht.1.le
    have ht0 : t ≠ 0 := ht.1.ne'
    have e : t * (Real.log C - ((2 : ℕ) : ℝ) * Real.log t + n74_a_H M / t) =
        t * Real.log C - 2 * (Real.log t * t) + n74_a_H M := by field_simp; push_cast; ring
    linarith

/-- If `𝔉/E → L ≠ 0`, then `t·log|𝔉| → π²/(15N²)`. -/
lemma n74_a_tlog (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {F : ℝ → ℂ} {L : ℂ}
    (hL : L ≠ 0) (hF : Tendsto (fun t ↦ F t / n74_a_E M ζ t) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t ↦ t * Real.log ‖F t‖) (𝓝[>] 0) (𝓝 (n74_a_H M)) := by
  have hE := n74_a_tlog_E hζ hM
  have hn : Tendsto (fun t ↦ Real.log ‖F t / n74_a_E M ζ t‖) (𝓝[>] 0) (𝓝 (Real.log ‖L‖)) :=
    hF.norm.log (norm_ne_zero_iff.2 hL)
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have h := (ht.mul hn).add hE
  rw [zero_mul, zero_add] at h
  refine h.congr' ?_
  obtain ⟨c, t₀, hc, ht₀, hEl⟩ := n74_a_E_lower hζ hM
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < t₀ :=
    mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨t₀, ht₀, fun t ht ↦ ht⟩
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t / n74_a_E M ζ t ≠ 0 :=
    hF.eventually_ne hL
  filter_upwards [hev1, hev2] with t ht hne
  have hEp : 0 < ‖n74_a_E M ζ t‖ :=
    lt_of_lt_of_le (by have := ht.1; positivity) (hEl t ht.1 ht.2.le)
  have hE0 : n74_a_E M ζ t ≠ 0 := norm_pos_iff.1 hEp
  have hF0 : ‖F t‖ ≠ 0 := by
    intro h; apply hne; rw [norm_eq_zero.1 h, zero_div]
  rw [norm_div, Real.log_div hF0 hEp.ne']
  ring

/-- `Λ_e + Λ_{e+2} = ζ^{1+e/2}Λ_{e+4}` for even `e = 2k ≥ 0`. -/
lemma n74_a_Lam_rec (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (k : ℕ) :
    n74_a_Lam M ζ k + n74_a_Lam M ζ (k + 1) = ζ ^ (1 + (k : ℤ)) * n74_a_Lam M ζ (k + 2) := by
  obtain ⟨-, hii, -, -⟩ := n74_a_T161 hζ hM
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h1 := (hii k).add (hii (k + 1))
  have h2 := (n74_a_inv_E_tendsto hζ hM).const_mul 2 |>.add
    (((n74_a_q_tendsto ζ).zpow₀ (1 + (k : ℤ)) (Or.inl hζ0)).mul (hii (k + 2)))
  rw [mul_zero, zero_add] at h2
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 :=
    mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨1, one_pos, fun t ht ↦ ht⟩
  filter_upwards [hev] with t ht
  have hP := n74_a_lemmaP156 hζ hM ht.1 ht.2.le k
  push_cast
  rw [← add_div, hP]
  ring

end TLog

/-- **v168 Corollary 35.** `ζ` a primitive root of unity of even order `N = 2M`, `q = ζe^{−t}`,
`t → 0+`, `E = Σ_b T_{Nb}(0)`. For `r ≥ 1`, any integer `k₀` and even `e = 2k ≥ 0`:
`𝔉_B(2r − 1, e)/E → −2Σ_{j=1}^{M}(−ζ; ζ)_{j−1}ζ^{j(1−r)}λ_{e−2j}` and
`𝔉_A(2k₀ − 1, e)/E → 2Σ_{j=1}^{M}(−1)^{j−1}(−ζ; ζ)_{j−1}ζ^{j(1−k₀)}λ_{e+2j}`.
Where the limit is not `0`, `t·log|𝔉| → π²/(15N²)`. Also `Λ_e + Λ_{e+2} = ζ^{1+e/2}Λ_{e+4}` for
`e ≥ 0`.

Scope: `𝔉_B = n74_a_FB`, `𝔉_A = n74_a_FA` as in `n74_a_T160`, `λ_{2k} = n74_a_lam M ζ k`,
`Λ_{2k} = n74_a_Lam M ζ k`; the index `j` of the text is `j + 1` here. Nothing is left out.
[formalises: v168 Corollary 35] -/
theorem n74_a_C35 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ r : ℕ, 1 ≤ r → ∀ k : ℕ,
      Tendsto (fun t ↦ n74_a_FB ζ t r k / n74_a_E M ζ t) (𝓝[>] 0)
        (𝓝 (-2 * ∑ j ∈ range M, qPochhammer (-ζ) ζ j * ζ ^ (((j + 1 : ℕ) : ℤ) * (1 - r)) *
          n74_a_lam M ζ (k - (j + 1 : ℕ)))) ∧
      (-2 * ∑ j ∈ range M, qPochhammer (-ζ) ζ j * ζ ^ (((j + 1 : ℕ) : ℤ) * (1 - r)) *
          n74_a_lam M ζ (k - (j + 1 : ℕ)) ≠ 0 →
        Tendsto (fun t ↦ t * Real.log ‖n74_a_FB ζ t r k‖) (𝓝[>] 0) (𝓝 (n74_a_H M)))) ∧
    (∀ k₀ : ℤ, ∀ k : ℕ,
      Tendsto (fun t ↦ n74_a_FA ζ t k₀ k / n74_a_E M ζ t) (𝓝[>] 0)
        (𝓝 (2 * ∑ j ∈ range M, (-1) ^ j * qPochhammer (-ζ) ζ j *
          ζ ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) * n74_a_lam M ζ (k + (j + 1 : ℕ)))) ∧
      (2 * ∑ j ∈ range M, (-1) ^ j * qPochhammer (-ζ) ζ j *
          ζ ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) * n74_a_lam M ζ (k + (j + 1 : ℕ)) ≠ 0 →
        Tendsto (fun t ↦ t * Real.log ‖n74_a_FA ζ t k₀ k‖) (𝓝[>] 0) (𝓝 (n74_a_H M)))) ∧
    (∀ k : ℕ, n74_a_Lam M ζ k + n74_a_Lam M ζ (k + 1) =
      ζ ^ (1 + (k : ℤ)) * n74_a_Lam M ζ (k + 2)) :=
  ⟨fun r hr k ↦ ⟨n74_a_C35B hζ hM r hr k, fun h ↦ n74_a_tlog hζ hM h (n74_a_C35B hζ hM r hr k)⟩,
    fun k₀ k ↦ ⟨n74_a_C35A hζ hM k₀ k, fun h ↦ n74_a_tlog hζ hM h (n74_a_C35A hζ hM k₀ k)⟩,
    n74_a_Lam_rec hζ hM⟩

end MockTheta.N74
