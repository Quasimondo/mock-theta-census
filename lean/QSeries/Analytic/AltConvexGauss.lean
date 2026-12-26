module

public import QSeries.Analytic.GaussHalfSum
import Mathlib.Tactic

/-!
# Alternating sums of convex sequences, and radial limits of Gaussian-weighted sums

* `alt_sum_convex`: for a nondecreasing sequence `h` with nondecreasing differences,
  `2Σ_{i≤N}(−1)^i h_i = h₀ + (−1)^N h_N + (−1)^N τ` with `0 ≤ τ ≤ h_N − h_{N−1}`;
  `convex_seq_pow` (`X^{E_i}`, `X ≥ 1`, `E` with nondecreasing steps) and `convex_seq_mul`
  (products of nonnegative such sequences) give such sequences.
* `tsum_pow_sq_le`, `tsum_sq_pow_sq_le`: for `0 < ρ < 1`, `Σρ^{n²} ≤ 1 + ½√(π/(1 − ρ))` and
  `Σ(n + 1)²ρ^{n²} ≤ (4/a + 2)(1 + ½√(2π/a))`, `a = 1 − ρ`; hence
  `(1 − ρ)Σρ^{n²} → 0` and `(1 − ρ)²Σ(n + 1)²ρ^{n²} → 0` as `ρ → 1⁻`.
* `tendsto_tsum_sq_diff_mul`: if `|φ_ρ(r) − c| ≤ C(r + 1)(1 − ρ)`, then
  `Σ_r (ρ^{r²} − ρ^{(r+1)²})φ_ρ(r) → c` as `ρ → 1⁻` (the weights telescope to `1`);
  `tendsto_tsum_gauss_err`: sums of terms at most `C((1 − ρ)²(r + 1)² + (1 − ρ))ρ^{r²}` tend to `0`.
-/

@[expose] public section

open Filter Topology Finset Real

noncomputable section

namespace QSeries.Analytic

/-! ## Alternating sums of convex sequences -/

/-- **Alternating sums of a convex nondecreasing sequence**: `2Σ_{i≤N}(−1)^i h_i − h₀ −
(−1)^N h_N = (−1)^N τ` with `0 ≤ τ ≤ h_N − h_{N−1}` (`τ = 0` for `N = 0`). -/
theorem alt_sum_convex (h : ℕ → ℝ) (hmono : ∀ i, h i ≤ h (i + 1))
    (hconv : ∀ i, h (i + 1) - h i ≤ h (i + 2) - h (i + 1)) (N : ℕ) :
    ∃ τ, 0 ≤ τ ∧ τ ≤ h N - h (N - 1) ∧
      2 * ∑ i ∈ range (N + 1), (-1) ^ i * h i - h 0 - (-1) ^ N * h N = (-1) ^ N * τ := by
  induction N with
  | zero => exact ⟨0, le_rfl, by simp, by simp; ring⟩
  | succ N ih =>
    obtain ⟨τ, h0, h1, he⟩ := ih
    have hstep : h N - h (N - 1) ≤ h (N + 1) - h N := by
      rcases N with _ | N
      · simp only [Nat.zero_sub, sub_self, zero_add]; linarith [hmono 0]
      · simpa using hconv N
    refine ⟨h (N + 1) - h N - τ, by linarith, ?_, ?_⟩
    · simp only [Nat.add_sub_cancel]; linarith
    · rw [sum_range_succ, pow_succ]
      linear_combination he

/-- The absolute form of `alt_sum_convex`. -/
theorem abs_alt_sum_convex_le (h : ℕ → ℝ) (hmono : ∀ i, h i ≤ h (i + 1))
    (hconv : ∀ i, h (i + 1) - h i ≤ h (i + 2) - h (i + 1)) (N : ℕ) :
    |2 * ∑ i ∈ range (N + 1), (-1) ^ i * h i - h 0 - (-1) ^ N * h N| ≤ h N - h (N - 1) := by
  obtain ⟨τ, h0, h1, he⟩ := alt_sum_convex h hmono hconv N
  rw [he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h0]
  exact h1

/-- `X^{E_i}` with `X ≥ 1` and steps `E_{i+1} − E_i = d_i` nondecreasing is nondecreasing with
nondecreasing differences. -/
theorem convex_seq_pow {X : ℝ} (hX : 1 ≤ X) (E d : ℕ → ℕ) (hE : ∀ i, E (i + 1) = E i + d i)
    (hd : Monotone d) :
    (∀ i, X ^ E i ≤ X ^ E (i + 1)) ∧
      ∀ i, X ^ E (i + 1) - X ^ E i ≤ X ^ E (i + 2) - X ^ E (i + 1) := by
  have hmono : ∀ i, X ^ E i ≤ X ^ E (i + 1) := fun i ↦
    pow_le_pow_right₀ hX (by rw [hE i]; omega)
  refine ⟨hmono, fun i ↦ ?_⟩
  have e1 : X ^ E (i + 1) - X ^ E i = X ^ E i * (X ^ d i - 1) := by
    rw [hE i, pow_add]; ring
  have e2 : X ^ E (i + 2) - X ^ E (i + 1) = X ^ E (i + 1) * (X ^ d (i + 1) - 1) := by
    rw [hE (i + 1), pow_add]; ring
  rw [e1, e2]
  have h1 : 0 ≤ X ^ d i - 1 := by linarith [one_le_pow₀ (n := d i) hX]
  have h2 : X ^ d i - 1 ≤ X ^ d (i + 1) - 1 := by
    linarith [pow_le_pow_right₀ hX (hd (Nat.le_succ i))]
  exact mul_le_mul (hmono i) h2 h1 (by positivity)

/-- Products of nonnegative nondecreasing sequences with nondecreasing differences. -/
theorem convex_seq_mul (f g : ℕ → ℝ) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i)
    (hfm : ∀ i, f i ≤ f (i + 1)) (hgm : ∀ i, g i ≤ g (i + 1))
    (hfc : ∀ i, f (i + 1) - f i ≤ f (i + 2) - f (i + 1))
    (hgc : ∀ i, g (i + 1) - g i ≤ g (i + 2) - g (i + 1)) :
    (∀ i, f i * g i ≤ f (i + 1) * g (i + 1)) ∧
      ∀ i, f (i + 1) * g (i + 1) - f i * g i ≤ f (i + 2) * g (i + 2) - f (i + 1) * g (i + 1) := by
  refine ⟨fun i ↦ mul_le_mul (hfm i) (hgm i) (hg0 i) (hf0 _), fun i ↦ ?_⟩
  have e1 : f (i + 1) * g (i + 1) - f i * g i =
      f (i + 1) * (g (i + 1) - g i) + g i * (f (i + 1) - f i) := by ring
  have e2 : f (i + 2) * g (i + 2) - f (i + 1) * g (i + 1) =
      f (i + 2) * (g (i + 2) - g (i + 1)) + g (i + 1) * (f (i + 2) - f (i + 1)) := by ring
  rw [e1, e2]
  have a1 : f (i + 1) * (g (i + 1) - g i) ≤ f (i + 2) * (g (i + 2) - g (i + 1)) :=
    mul_le_mul (hfm (i + 1)) (hgc i) (by linarith [hgm i]) (hf0 _)
  have a2 : g i * (f (i + 1) - f i) ≤ g (i + 1) * (f (i + 2) - f (i + 1)) :=
    mul_le_mul (hgm i) (hfc i) (by linarith [hfm i]) (hg0 _)
  linarith

/-! ## Gaussian sums -/

/-- `ρ^m ≤ e^{−(1−ρ)m}` for `0 ≤ ρ`. -/
lemma pow_le_exp_neg {ρ : ℝ} (h0 : 0 ≤ ρ) (m : ℕ) : ρ ^ m ≤ Real.exp (-(1 - ρ) * m) := by
  have h : ρ ≤ Real.exp (-(1 - ρ)) := by linarith [Real.add_one_le_exp (-(1 - ρ))]
  calc ρ ^ m ≤ Real.exp (-(1 - ρ)) ^ m := pow_le_pow_left₀ h0 h m
    _ = Real.exp (-(1 - ρ) * m) := by rw [← Real.exp_nat_mul]; ring_nf

/-- `1 − ρ^m ≤ m(1 − ρ)` for `0 ≤ ρ`. -/
lemma one_sub_pow_le {ρ : ℝ} (h0 : 0 ≤ ρ) (m : ℕ) : 1 - ρ ^ m ≤ m * (1 - ρ) := by
  have := one_add_mul_le_pow (a := ρ - 1) (by linarith) m
  simp only [add_sub_cancel] at this
  linarith

/-- `Σρ^{n²} ≤ 1 + ½√(π/(1 − ρ))` for `0 < ρ < 1`. -/
theorem tsum_pow_sq_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Summable (fun n : ℕ ↦ ρ ^ (n ^ 2)) ∧
      ∑' n : ℕ, ρ ^ (n ^ 2) ≤ 1 + √(π / (1 - ρ)) / 2 := by
  obtain ⟨hs, hb⟩ := tsum_exp_neg_mul_sq_le_sharp (a := 1 - ρ) (by linarith)
  have hle : ∀ n : ℕ, ρ ^ (n ^ 2) ≤ Real.exp (-(1 - ρ) * n ^ 2) := fun n ↦ by
    have := pow_le_exp_neg h0.le (n ^ 2); push_cast at this; exact this
  have hs' : Summable (fun n : ℕ ↦ ρ ^ (n ^ 2)) :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity) hle hs
  exact ⟨hs', (hs'.tsum_le_tsum hle hs).trans hb⟩

/-- `Σ(n + 1)²ρ^{n²} ≤ (4/a + 2)(1 + ½√(π/(a/2)))`, `a = 1 − ρ`, for `0 < ρ < 1`. -/
theorem tsum_sq_pow_sq_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ρ ^ (n ^ 2)) ∧
      ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * ρ ^ (n ^ 2) ≤
        (4 / (1 - ρ) + 2) * (1 + √(π / ((1 - ρ) / 2)) / 2) := by
  set a := 1 - ρ with ha
  have ha0 : 0 < a := by linarith
  obtain ⟨hs, hb⟩ := tsum_exp_neg_mul_sq_le_sharp (a := a / 2) (by linarith)
  have hle : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * ρ ^ (n ^ 2) ≤
      (4 / a + 2) * Real.exp (-(a / 2) * n ^ 2) := fun n ↦ by
    have hp : ρ ^ (n ^ 2) ≤ Real.exp (-a * n ^ 2) := by
      have := pow_le_exp_neg h0.le (n ^ 2); push_cast at this; exact this
    have hx : (a / 2) * (n : ℝ) ^ 2 ≤ Real.exp ((a / 2) * n ^ 2) := by
      linarith [Real.add_one_le_exp ((a / 2) * (n : ℝ) ^ 2)]
    have hsplit : Real.exp (-a * n ^ 2) =
        Real.exp (-(a / 2) * n ^ 2) * Real.exp (-(a / 2) * n ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    have hn2 : (n : ℝ) ^ 2 * Real.exp (-(a / 2) * n ^ 2) ≤ 2 / a := by
      have he : Real.exp ((a / 2) * n ^ 2) * Real.exp (-(a / 2) * n ^ 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have hpos := Real.exp_pos (-(a / 2) * (n : ℝ) ^ 2)
      rw [le_div_iff₀ ha0]
      nlinarith
    have hE := Real.exp_pos (-(a / 2) * (n : ℝ) ^ 2)
    have hE1 : Real.exp (-(a / 2) * (n : ℝ) ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    calc ((n : ℝ) + 1) ^ 2 * ρ ^ (n ^ 2) ≤ (2 * n ^ 2 + 2) * Real.exp (-a * n ^ 2) := by
          apply mul_le_mul _ hp (by positivity) (by positivity)
          nlinarith [sq_nonneg ((n : ℝ) - 1)]
      _ = 2 * ((n : ℝ) ^ 2 * Real.exp (-(a / 2) * n ^ 2)) * Real.exp (-(a / 2) * n ^ 2) +
          2 * Real.exp (-(a / 2) * n ^ 2) * Real.exp (-(a / 2) * n ^ 2) := by
          rw [hsplit]; ring
      _ ≤ 2 * (2 / a) * Real.exp (-(a / 2) * n ^ 2) + 2 * 1 * Real.exp (-(a / 2) * n ^ 2) := by
          gcongr
      _ = (4 / a + 2) * Real.exp (-(a / 2) * n ^ 2) := by ring
  have hs2 := hs.mul_left (4 / a + 2)
  have hs' : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ρ ^ (n ^ 2)) :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity) hle hs2
  refine ⟨hs', (hs'.tsum_le_tsum hle hs2).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

lemma eventually_Ioo_one : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), 0 < ρ ∧ ρ < 1 := by
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ h using h

lemma tendsto_one_sub_nhdsLT : Tendsto (fun ρ : ℝ ↦ 1 - ρ) (𝓝[<] 1) (𝓝 0) := by
  have h : Tendsto (fun ρ : ℝ ↦ 1 - ρ) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
  rw [sub_self] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- `(1 − ρ)Σρ^{n²} → 0` as `ρ → 1⁻`. -/
theorem tendsto_one_sub_mul_tsum_pow_sq :
    Tendsto (fun ρ : ℝ ↦ (1 - ρ) * ∑' n : ℕ, ρ ^ (n ^ 2)) (𝓝[<] 1) (𝓝 0) := by
  have hg : Tendsto (fun a : ℝ ↦ a + √(π * a) / 2) (𝓝 0) (𝓝 (0 + √(π * 0) / 2)) := by
    have : Continuous fun a : ℝ ↦ a + √(π * a) / 2 := by fun_prop
    exact this.tendsto 0
  simp only [mul_zero, Real.sqrt_zero, zero_div, add_zero] at hg
  refine squeeze_zero' ?_ ?_ (hg.comp tendsto_one_sub_nhdsLT)
  · filter_upwards [eventually_Ioo_one] with ρ ⟨h0, h1⟩
    exact mul_nonneg (by linarith) (tsum_nonneg fun n ↦ by positivity)
  · filter_upwards [eventually_Ioo_one] with ρ ⟨h0, h1⟩
    have ha : 0 < 1 - ρ := by linarith
    have hb := (tsum_pow_sq_le h0 h1).2
    have hsq : (1 - ρ) * √(π / (1 - ρ)) = √(π * (1 - ρ)) := by
      rw [← Real.sqrt_sq ha.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
      congr 1; field_simp
    calc (1 - ρ) * ∑' n : ℕ, ρ ^ (n ^ 2) ≤ (1 - ρ) * (1 + √(π / (1 - ρ)) / 2) :=
          mul_le_mul_of_nonneg_left hb ha.le
      _ = (1 - ρ) + (1 - ρ) * √(π / (1 - ρ)) / 2 := by ring
      _ = _ := by rw [hsq]; rfl

/-- `(1 − ρ)²Σ(n + 1)²ρ^{n²} → 0` as `ρ → 1⁻`. -/
theorem tendsto_sq_mul_tsum_sq_pow_sq :
    Tendsto (fun ρ : ℝ ↦ (1 - ρ) ^ 2 * ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * ρ ^ (n ^ 2)) (𝓝[<] 1)
      (𝓝 0) := by
  have hg : Tendsto (fun a : ℝ ↦ (4 * a + 2 * a ^ 2) + (2 + a) * √(2 * π * a)) (𝓝 0)
      (𝓝 ((4 * 0 + 2 * 0 ^ 2) + (2 + 0) * √(2 * π * 0))) := by
    have : Continuous fun a : ℝ ↦ (4 * a + 2 * a ^ 2) + (2 + a) * √(2 * π * a) := by fun_prop
    exact this.tendsto 0
  simp only [mul_zero, Real.sqrt_zero, zero_pow two_ne_zero, add_zero] at hg
  refine squeeze_zero' ?_ ?_ (hg.comp tendsto_one_sub_nhdsLT)
  · filter_upwards [eventually_Ioo_one] with ρ ⟨h0, h1⟩
    exact mul_nonneg (by positivity) (tsum_nonneg fun n ↦ by positivity)
  · filter_upwards [eventually_Ioo_one] with ρ ⟨h0, h1⟩
    have ha : 0 < 1 - ρ := by linarith
    have hb := (tsum_sq_pow_sq_le h0 h1).2
    set a := 1 - ρ
    have hsq : a * √(π / (a / 2)) = √(2 * π * a) := by
      rw [← Real.sqrt_sq ha.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
      congr 1; field_simp
    calc a ^ 2 * ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * ρ ^ (n ^ 2) ≤
          a ^ 2 * ((4 / a + 2) * (1 + √(π / (a / 2)) / 2)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (4 * a + 2 * a ^ 2) + (2 + a) * (a * √(π / (a / 2))) := by
          field_simp; ring
      _ = _ := by rw [hsq]; rfl

/-! ## Telescoping weights -/

/-- The telescoping weights `ρ^{r²} − ρ^{(r+1)²}` sum to `1`. -/
theorem hasSum_sq_diff {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    HasSum (fun r : ℕ ↦ ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) 1 := by
  have hnn : ∀ r : ℕ, 0 ≤ ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2) := fun r ↦
    sub_nonneg.2 (pow_le_pow_of_le_one h0.le h1.le (Nat.pow_le_pow_left (Nat.le_succ r) 2))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have he : ∀ n, ∑ i ∈ range n, (ρ ^ (i ^ 2) - ρ ^ ((i + 1) ^ 2)) = 1 - ρ ^ (n ^ 2) := by
    intro n
    rw [sum_range_sub' (fun i ↦ ρ ^ (i ^ 2)) n]; simp
  simp only [he]
  have hp : Tendsto (fun n : ℕ ↦ ρ ^ (n ^ 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp (tendsto_pow_atTop two_ne_zero)
  simpa using tendsto_const_nhds.sub hp

/-- `ρ^{r²} − ρ^{(r+1)²} ≤ 2(r + 1)(1 − ρ)ρ^{r²}`. -/
lemma sq_diff_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (r : ℕ) :
    0 ≤ ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2) ∧
      ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2) ≤ 2 * ((r : ℝ) + 1) * (1 - ρ) * ρ ^ (r ^ 2) := by
  have he : ρ ^ ((r + 1) ^ 2) = ρ ^ (r ^ 2) * ρ ^ (2 * r + 1) := by
    rw [← pow_add]; congr 1; ring
  have hb := one_sub_pow_le h0.le (2 * r + 1)
  have hc : ρ ^ (2 * r + 1) ≤ 1 := pow_le_one₀ h0.le h1.le
  have hp : 0 < ρ ^ (r ^ 2) := by positivity
  rw [he]
  push_cast at hb
  constructor
  · nlinarith
  · nlinarith

/-- **Telescoping weights**: if `|φ_ρ(r) − c| ≤ C(r + 1)(1 − ρ)` for `0 < ρ < 1`, then
`Σ_r (ρ^{r²} − ρ^{(r+1)²})φ_ρ(r) → c` as `ρ → 1⁻`. -/
theorem tendsto_tsum_sq_diff_mul (φ : ℝ → ℕ → ℝ) (c C : ℝ)
    (hφ : ∀ ρ, 0 < ρ → ρ < 1 → ∀ r : ℕ, |φ ρ r - c| ≤ C * ((r : ℝ) + 1) * (1 - ρ)) :
    Tendsto (fun ρ ↦ ∑' r : ℕ, (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * φ ρ r) (𝓝[<] 1) (𝓝 c) := by
  have hC : 0 ≤ C := by
    have := hφ (1 / 2) (by norm_num) (by norm_num) 0
    have h2 := (abs_nonneg _).trans this
    norm_num at h2; linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := (tendsto_sq_mul_tsum_sq_pow_sq).const_mul (2 * C)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_Ioo_one] with ρ ⟨h0, h1⟩
  obtain ⟨hs2, -⟩ := tsum_sq_pow_sq_le h0 h1
  have hd := hasSum_sq_diff h0 h1
  have hbd : ∀ r : ℕ, ‖(ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * (φ ρ r - c)‖ ≤
      2 * C * (1 - ρ) ^ 2 * (((r : ℝ) + 1) ^ 2 * ρ ^ (r ^ 2)) := fun r ↦ by
    obtain ⟨d0, d1⟩ := sq_diff_le h0 h1 r
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg d0]
    calc (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * |φ ρ r - c| ≤
          (2 * ((r : ℝ) + 1) * (1 - ρ) * ρ ^ (r ^ 2)) * (C * ((r : ℝ) + 1) * (1 - ρ)) :=
          mul_le_mul d1 (hφ ρ h0 h1 r) (abs_nonneg _) (by have := h1; positivity)
      _ = _ := by ring
  have hsum : Summable fun r : ℕ ↦ (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * (φ ρ r - c) :=
    Summable.of_norm_bounded ((hs2.mul_left (2 * C * (1 - ρ) ^ 2))) hbd
  have hsplit : ∑' r : ℕ, (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * φ ρ r - c =
      ∑' r : ℕ, (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * (φ ρ r - c) := by
    have hs1 : Summable fun r : ℕ ↦ (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * φ ρ r := by
      have := hsum.add (hd.summable.mul_right c)
      refine this.congr fun r ↦ ?_; ring
    rw [show ∑' r : ℕ, (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * (φ ρ r - c) =
        ∑' r : ℕ, ((ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * φ ρ r -
          (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * c) from tsum_congr fun r ↦ by ring,
      hs1.tsum_sub (hd.summable.mul_right c), tsum_mul_right, hd.tsum_eq, one_mul]
  rw [hsplit]
  calc ‖∑' r : ℕ, (ρ ^ (r ^ 2) - ρ ^ ((r + 1) ^ 2)) * (φ ρ r - c)‖ ≤
        ∑' r : ℕ, 2 * C * (1 - ρ) ^ 2 * (((r : ℝ) + 1) ^ 2 * ρ ^ (r ^ 2)) :=
        tsum_of_norm_bounded (hs2.mul_left _).hasSum hbd
    _ = 2 * C * ((1 - ρ) ^ 2 * ∑' r : ℕ, ((r : ℝ) + 1) ^ 2 * ρ ^ (r ^ 2)) := by
        rw [tsum_mul_left]; ring

/-- **Gaussian error terms**: if `|e_ρ(r)| ≤ C((1 − ρ)²(r + 1)² + (1 − ρ))ρ^{r²}` for
`0 < ρ < 1`, then `e_ρ` is summable there and `Σ_r e_ρ(r) → 0` as `ρ → 1⁻`. -/
theorem tendsto_tsum_gauss_err (e : ℝ → ℕ → ℝ) (C : ℝ)
    (he : ∀ ρ, 0 < ρ → ρ < 1 → ∀ r : ℕ,
      |e ρ r| ≤ C * ((1 - ρ) ^ 2 * ((r : ℝ) + 1) ^ 2 + (1 - ρ)) * ρ ^ (r ^ 2)) :
    (∀ ρ, 0 < ρ → ρ < 1 → Summable (e ρ)) ∧
      Tendsto (fun ρ ↦ ∑' r : ℕ, e ρ r) (𝓝[<] 1) (𝓝 0) := by
  have hb : ∀ ρ, 0 < ρ → ρ < 1 → Summable (fun r : ℕ ↦
      C * ((1 - ρ) ^ 2 * (((r : ℝ) + 1) ^ 2 * ρ ^ (r ^ 2)) + (1 - ρ) * ρ ^ (r ^ 2))) ∧
      ∀ r : ℕ, ‖e ρ r‖ ≤
        C * ((1 - ρ) ^ 2 * (((r : ℝ) + 1) ^ 2 * ρ ^ (r ^ 2)) + (1 - ρ) * ρ ^ (r ^ 2)) := by
    intro ρ h0 h1
    refine ⟨(((tsum_sq_pow_sq_le h0 h1).1.mul_left _).add
      ((tsum_pow_sq_le h0 h1).1.mul_left _)).mul_left C, fun r ↦ ?_⟩
    rw [Real.norm_eq_abs]
    refine (he ρ h0 h1 r).trans (le_of_eq ?_); ring
  refine ⟨fun ρ h0 h1 ↦ Summable.of_norm_bounded (hb ρ h0 h1).1 (hb ρ h0 h1).2, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim := ((tendsto_sq_mul_tsum_sq_pow_sq).add
    (tendsto_one_sub_mul_tsum_pow_sq)).const_mul C
  rw [add_zero, mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_Ioo_one] with ρ ⟨h0, h1⟩
  obtain ⟨hs, hbd⟩ := hb ρ h0 h1
  refine (tsum_of_norm_bounded hs.hasSum hbd).trans (le_of_eq ?_)
  rw [tsum_mul_left, (((tsum_sq_pow_sq_le h0 h1).1.mul_left _)).tsum_add
    ((tsum_pow_sq_le h0 h1).1.mul_left _), tsum_mul_left, tsum_mul_left]

end QSeries.Analytic
