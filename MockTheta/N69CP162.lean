module

public import MockTheta.N55DP162
public import MockTheta.N57CP162d
import Mathlib.Tactic

/-!
# v168 Lemma P162, whole, with the text's constant `C₀ = 2^N e^{2K/N}`

`ζ` a primitive root of unity of even order `N = 2M`, `q = ζe^{−t}`, `𝓡 = {z : z^N ∈ [0, 1]}`.
The earlier files prove (a), (b) with the weaker constant `2^N e^{2^N N²}` (`N55DP195`), (c)
(`N55DP162`) and (d) (`N57CP162d`). Here the block comparison of `N55DEven` is sharpened to
`|Π_{l<N}(1 + w(ρζ)^l) − (1 − (−w)^N)| ≤ E(1 − ρ)|w|` with `E = 2^{N−1}N(N − 1)` (from
`|1 − ρ^l| ≤ l(1 − ρ)`), which gives `|(z; q)_n| ≤ 2^N exp(E(1 − ρ)/(1 − ρ^N))`, and for
`Nt ≤ 1` this is at most `2^N e^{2^N (N − 1)} ≤ C₀ = 2^N e^{2K/N}`, `K = 2^{N−1}N²`.

* `n69_c_poch_R_le_C0`: `|(z; q)_n| ≤ C₀` for `z ∈ 𝓡`, `Nt ≤ 1`;
* `n69_c_lemmaP162`: the whole lemma.
-/

@[expose] public section

open Finset Complex QSeries.Analytic

noncomputable section

namespace MockTheta.N69

open MockTheta.N55 MockTheta.N57

/-- `K = 2^{N−1}N²` of v168 Lemma P162. -/
def n69_c_K (N : ℕ) : ℝ := 2 ^ (N - 1) * (N : ℝ) ^ 2

/-- `C₀ = 2^N e^{2K/N}` of v168 Lemma P162. -/
def n69_c_C0 (N : ℕ) : ℝ := 2 ^ N * Real.exp (2 * n69_c_K N / N)

/-- The sharpened block constant `E = 2^N·N(N − 1)/2`. -/
def n69_c_E (N : ℕ) : ℝ := 2 ^ N * ((N : ℝ) * (N - 1) / 2)

lemma n69_c_two_K_div {N : ℕ} (hN : 0 < N) : 2 * n69_c_K N / N = 2 ^ N * N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hN
  simp only [n69_c_K, zero_add, Nat.add_sub_cancel]
  field_simp
  rw [pow_succ]; ring

lemma n69_c_E_nonneg {N : ℕ} (hN : 0 < N) : 0 ≤ n69_c_E N := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold n69_c_E
  have : 0 ≤ (N : ℝ) * (N - 1) := mul_nonneg (by linarith) (by linarith)
  positivity

lemma n69_c_sum_range_cast (N : ℕ) : ∑ j ∈ range N, (j : ℝ) = (N : ℝ) * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The sharpened block comparison: `|Π_{l<N}(1 + w(ρζ)^l) − (1 − (−w)^N)| ≤ E(1 − ρ)|w|`. -/
lemma n69_c_block_sub {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hN0 : 0 < N)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖∏ l ∈ range N, (1 + w * ((ρ : ℂ) * ζ) ^ l) - (1 - (-w) ^ N)‖ ≤
      n69_c_E N * (1 - ρ) * ‖w‖ := by
  rw [← n55d_prod_roots hζ hN0 w]
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hN0.ne'
  have hρj : ∀ j : ℕ, ρ ^ j ≤ 1 := fun j ↦ pow_le_one₀ h0 h1
  refine (norm_prod_sub_prod_le_two_pow _ _ N ?_ ?_).trans ?_
  · intro j _
    calc ‖1 + w * ((ρ : ℂ) * ζ) ^ j‖ ≤ 1 + ‖w‖ * ρ ^ j := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_mul, n55d_norm_rho_zeta_pow hζ hN0 h0]
      _ ≤ 2 := by nlinarith [hρj j, norm_nonneg w, pow_nonneg h0 j]
  · intro j _
    calc ‖1 + w * ζ ^ j‖ ≤ 1 + ‖w‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_mul, norm_pow, hζ1, one_pow, mul_one]
      _ ≤ 2 := by linarith
  · have hterm : ∀ j ∈ range N, ‖(1 + w * ((ρ : ℂ) * ζ) ^ j) - (1 + w * ζ ^ j)‖ ≤
        ‖w‖ * ((j : ℝ) * (1 - ρ)) := by
      intro j _
      have e : (1 + w * ((ρ : ℂ) * ζ) ^ j) - (1 + w * ζ ^ j) =
          w * ζ ^ j * ((ρ ^ j - 1 : ℝ) : ℂ) := by
        push_cast; ring
      rw [e, norm_mul, norm_mul, norm_pow, hζ1, one_pow, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (by linarith [hρj j])]
      have := one_sub_pow_le_mul h0 j
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      linarith
    calc (2 : ℝ) ^ N * ∑ j ∈ range N, ‖(1 + w * ((ρ : ℂ) * ζ) ^ j) - (1 + w * ζ ^ j)‖
        ≤ 2 ^ N * ∑ j ∈ range N, ‖w‖ * ((j : ℝ) * (1 - ρ)) := by
          gcongr with j hj; exact hterm j hj
      _ = n69_c_E N * (1 - ρ) * ‖w‖ := by
          rw [← mul_sum, ← sum_mul, n69_c_sum_range_cast, n69_c_E]; ring

/-- A block of `(z; q)_n` for `z ∈ 𝓡`: `≤ 1 − yρ^{bN²} + E(1 − ρ)ρ^{bN}`, `y = z^N`. -/
lemma n69_c_block_R {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hN0 : 0 < N)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {z : ℂ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : z ^ N = y) (b : ℕ) :
    ‖∏ l ∈ range N, (1 - z * ((ρ : ℂ) * ζ) ^ (b * N + l))‖ ≤
      (1 - y * ρ ^ (b * N * N)) + n69_c_E N * (1 - ρ) * ρ ^ (b * N) := by
  have hz1 := n55d_norm_le_one_of_pow hN0 hy0 hy1 hz
  set w : ℂ := -z * ((ρ ^ (b * N) : ℝ) : ℂ) with hw
  have hwn : ‖w‖ = ‖z‖ * ρ ^ (b * N) := by
    rw [hw, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg h0 _)]
  have hρb : ρ ^ (b * N) ≤ 1 := pow_le_one₀ h0 h1
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hwn]; nlinarith [norm_nonneg z, pow_nonneg h0 (b * N)]
  have hprod : ∏ l ∈ range N, (1 - z * ((ρ : ℂ) * ζ) ^ (b * N + l)) =
      ∏ l ∈ range N, (1 + w * ((ρ : ℂ) * ζ) ^ l) := by
    refine prod_congr rfl fun l _ ↦ ?_
    rw [pow_add, mul_pow, mul_comm b N, pow_mul ζ, hζ.pow_eq_one, one_pow, mul_one, hw]
    push_cast; ring
  have hwN : (-w) ^ N = ((y * ρ ^ (b * N * N) : ℝ) : ℂ) := by
    rw [hw, neg_mul, neg_neg, mul_pow, hz, ← Complex.ofReal_pow, ← pow_mul]
    push_cast; ring
  have hyρ : y * ρ ^ (b * N * N) ≤ 1 := by
    have : ρ ^ (b * N * N) ≤ 1 := pow_le_one₀ h0 h1
    nlinarith [pow_nonneg h0 (b * N * N)]
  rw [hprod]
  have hsub := n69_c_block_sub hζ hN0 h0 h1 hw1
  have h1w : ‖(1 : ℂ) - (-w) ^ N‖ = 1 - y * ρ ^ (b * N * N) := by
    rw [hwN, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hE := n69_c_E_nonneg hN0
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  calc ‖∏ l ∈ range N, (1 + w * ((ρ : ℂ) * ζ) ^ l)‖
      ≤ ‖(1 : ℂ) - (-w) ^ N‖ + ‖∏ l ∈ range N, (1 + w * ((ρ : ℂ) * ζ) ^ l) - (1 - (-w) ^ N)‖ := by
        have := norm_add_le ((1 : ℂ) - (-w) ^ N)
          (∏ l ∈ range N, (1 + w * ((ρ : ℂ) * ζ) ^ l) - (1 - (-w) ^ N))
        rwa [add_sub_cancel] at this
    _ ≤ (1 - y * ρ ^ (b * N * N)) + n69_c_E N * (1 - ρ) * ‖w‖ := by rw [h1w]; linarith
    _ ≤ _ := by
        gcongr
        rw [hwn]; nlinarith [norm_nonneg z, pow_nonneg h0 (b * N)]

lemma n69_c_geom_le {N : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hN0 : 0 < N) (B : ℕ) :
    ∑ b ∈ range B, (1 - ρ) * ρ ^ (b * N) ≤ (1 - ρ) / (1 - ρ ^ N) := by
  have hx0 : 0 ≤ ρ ^ N := pow_nonneg h0 N
  have hx1 : ρ ^ N < 1 := pow_lt_one₀ h0 h1 hN0.ne'
  have hgeo : ∑ b ∈ range B, (ρ ^ N) ^ b ≤ 1 / (1 - ρ ^ N) := by
    rw [le_div_iff₀ (by linarith), mul_comm, mul_neg_geom_sum]
    linarith [pow_nonneg hx0 B]
  calc ∑ b ∈ range B, (1 - ρ) * ρ ^ (b * N) = (1 - ρ) * ∑ b ∈ range B, (ρ ^ N) ^ b := by
        rw [mul_sum]; refine sum_congr rfl fun b _ ↦ ?_; rw [← pow_mul, mul_comm b N]
    _ ≤ (1 - ρ) * (1 / (1 - ρ ^ N)) := mul_le_mul_of_nonneg_left hgeo (by linarith)
    _ = _ := by ring

/-- `|(z; q)_n| ≤ 2^N exp(E(1 − ρ)/(1 − ρ^N))` for `z ∈ 𝓡`, `q = ρζ`, `0 ≤ ρ < 1`. -/
lemma n69_c_poch_R_le {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hN0 : 0 < N)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {z : ℂ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : z ^ N = y) (n : ℕ) :
    ‖qPochhammer z ((ρ : ℂ) * ζ) n‖ ≤
      2 ^ N * Real.exp (n69_c_E N * ((1 - ρ) / (1 - ρ ^ N))) := by
  have hz1 := n55d_norm_le_one_of_pow hN0 hy0 hy1 hz
  have hE := n69_c_E_nonneg hN0
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  have hn : n = n / N * N + n % N := (Nat.div_add_mod' n N).symm
  have hsplit : qPochhammer z ((ρ : ℂ) * ζ) n =
      (∏ b ∈ range (n / N), ∏ l ∈ range N, (1 - z * ((ρ : ℂ) * ζ) ^ (b * N + l))) *
      ∏ k ∈ range (n % N), (1 - z * ((ρ : ℂ) * ζ) ^ (n / N * N + k)) := by
    unfold qPochhammer
    conv_lhs => rw [hn]
    rw [prod_range_add, prod_range_mul_blocks]
  have hfac : ∀ k : ℕ, ‖1 - z * ((ρ : ℂ) * ζ) ^ k‖ ≤ 2 := fun k ↦ by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, n55d_norm_rho_zeta_pow hζ hN0 h0]
    nlinarith [pow_le_one₀ h0 h1.le (n := k), pow_nonneg h0 k, norm_nonneg z]
  have htail : ‖∏ k ∈ range (n % N), (1 - z * ((ρ : ℂ) * ζ) ^ (n / N * N + k))‖ ≤ 2 ^ N := by
    rw [norm_prod]
    calc ∏ k ∈ range (n % N), ‖1 - z * ((ρ : ℂ) * ζ) ^ (n / N * N + k)‖
        ≤ ∏ _k ∈ range (n % N), (2 : ℝ) := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun k _ ↦ hfac _
      _ = 2 ^ (n % N) := by rw [prod_const, card_range]
      _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) (Nat.mod_lt n hN0).le
  set e : ℕ → ℝ := fun b ↦ n69_c_E N * (1 - ρ) * ρ ^ (b * N) with he
  have hblocks : ‖∏ b ∈ range (n / N), ∏ l ∈ range N, (1 - z * ((ρ : ℂ) * ζ) ^ (b * N + l))‖ ≤
      Real.exp (n69_c_E N * ((1 - ρ) / (1 - ρ ^ N))) := by
    rw [norm_prod]
    refine (n55d_prod_le_half_pow _ e 0 (fun _ ↦ norm_nonneg _) (fun b ↦ ?_)
      (fun b ↦ by positivity) (fun b hb ↦ absurd hb (by omega)) _).trans ?_
    · refine (n69_c_block_R hζ hN0 h0 h1.le hy0 hy1 hz b).trans ?_
      have : 0 ≤ y * ρ ^ (b * N * N) := mul_nonneg hy0 (pow_nonneg h0 _)
      simp only [he]; linarith
    · simp only [Nat.min_zero, pow_zero, one_mul]
      gcongr
      calc ∑ b ∈ range (n / N), e b = n69_c_E N * ∑ b ∈ range (n / N), (1 - ρ) * ρ ^ (b * N) := by
            rw [mul_sum]; refine sum_congr rfl fun b _ ↦ ?_; simp only [he]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (n69_c_geom_le h0 h1 hN0 _) hE
  rw [hsplit, norm_mul]
  calc _ ≤ Real.exp (n69_c_E N * ((1 - ρ) / (1 - ρ ^ N))) * 2 ^ N :=
        mul_le_mul hblocks htail (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- For `ρ = e^{−t}`, `0 < Nt ≤ 1`: `E(1 − ρ)/(1 − ρ^N) ≤ 2K/N`. -/
lemma n69_c_exponent_le {N : ℕ} (hN0 : 0 < N) {t : ℝ} (ht : 0 < t) (hNt : N * t ≤ 1) :
    n69_c_E N * ((1 - Real.exp (-t)) / (1 - Real.exp (-t) ^ N)) ≤ 2 * n69_c_K N / N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hNt0 : 0 < N * t := by positivity
  have hden : (N * t) / 2 ≤ 1 - Real.exp (-t) ^ N := by
    rw [← Real.exp_nat_mul, show (N : ℝ) * -t = -(N * t) by ring]
    exact n55d_one_sub_exp_ge hNt0 hNt
  have hnum : 1 - Real.exp (-t) ≤ t := n55d_one_sub_exp_le
  have hnum0 : 0 ≤ 1 - Real.exp (-t) := by
    linarith [Real.exp_le_one_iff.2 (show -t ≤ 0 by linarith)]
  have hq : (1 - Real.exp (-t)) / (1 - Real.exp (-t) ^ N) ≤ 2 / N := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  rw [n69_c_two_K_div hN0]
  calc n69_c_E N * ((1 - Real.exp (-t)) / (1 - Real.exp (-t) ^ N))
      ≤ n69_c_E N * (2 / N) := mul_le_mul_of_nonneg_left hq (n69_c_E_nonneg hN0)
    _ = 2 ^ N * (N - 1) := by
        unfold n69_c_E; field_simp
    _ ≤ 2 ^ N * N := by gcongr; linarith

/-- **v168 Lemma P162 (a)**, first claim with the text's constant: `|(z; q)_i| ≤ C₀ =
2^N e^{2K/N}` for `z ∈ 𝓡`, `q = ζe^{−t}`, `0 < Nt ≤ 1`. -/
theorem n69_c_poch_R_le_C0 {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hN0 : 0 < N) {t : ℝ}
    (ht : 0 < t) (hNt : N * t ≤ 1) {z : ℂ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : z ^ N = y) (i : ℕ) :
    ‖qPochhammer z (ζ * cexp (-t)) i‖ ≤ n69_c_C0 N := by
  rw [n55d_q_eq]
  refine (n69_c_poch_R_le hζ hN0 (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (by linarith)) hy0 hy1 hz i).trans ?_
  unfold n69_c_C0
  gcongr
  exact n69_c_exponent_le hN0 ht hNt

lemma n69_c_C0_nonneg (N : ℕ) : 0 ≤ n69_c_C0 N := by unfold n69_c_C0; positivity

/-- `|G(z)| ≤ (1 + 2C₀)/t` for `z ∈ 𝓡`, `0 < Nt ≤ 1`, with the text's `C₀`. -/
theorem n69_c_P162_G {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ}
    (ht : 0 < t) (hNt : (2 * M : ℕ) * t ≤ 1) {z : ℂ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : z ^ (2 * M) = y) :
    ‖n55d_G (ζ * cexp (-t)) z‖ ≤ (1 + 2 * n69_c_C0 (2 * M)) / t := by
  have hN0 : 0 < 2 * M := by omega
  have hNr : (1 : ℝ) ≤ (2 * M : ℕ) := by exact_mod_cast hN0
  have ht1 : t ≤ 1 := by nlinarith
  set C₀ := n69_c_C0 (2 * M) with hC₀
  set ρ := Real.exp (-t) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hpoch : ∀ i : ℕ, ‖qPochhammer z ((ρ : ℂ) * ζ) i‖ ≤ C₀ := fun i ↦ by
    have := n69_c_poch_R_le_C0 hζ hN0 ht hNt hy0 hy1 hz i
    rwa [n55d_q_eq] at this
  rw [n55d_q_eq]
  set q : ℂ := (ρ : ℂ) * ζ with hq
  have hqn : ‖q‖ = ρ := by rw [hq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0,
    hζ.norm'_eq_one hN0.ne', mul_one]
  have hq1 : ‖q‖ < 1 := by rw [hqn]; exact hρ1
  have hz1 := n55d_norm_le_one_of_pow hN0 hy0 hy1 hz
  have hgeo := summable_geometric_of_lt_one hρ0 hρ1
  have hH : ‖n55d_H q z‖ ≤ C₀ / (1 - ρ) := by
    refine (norm_tsum_le_tsum_norm (n55d_summable_H hq1 z).norm).trans ?_
    calc ∑' i : ℕ, ‖(-q) ^ i * qPochhammer z q i‖ ≤ ∑' i : ℕ, C₀ * ρ ^ i := by
          refine (n55d_summable_H hq1 z).norm.tsum_le_tsum (fun i ↦ ?_) (hgeo.mul_left _)
          rw [norm_mul, norm_pow, norm_neg, hqn, mul_comm]
          exact mul_le_mul_of_nonneg_right (hpoch i) (pow_nonneg hρ0 _)
      _ = C₀ / (1 - ρ) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
  have hρt := n55d_one_sub_exp_ge ht ht1
  rw [← hρ] at hρt
  have hC₀0 : 0 ≤ C₀ := n69_c_C0_nonneg _
  rw [n55d_G_eq hq1]
  calc ‖1 + z * n55d_H q z‖ ≤ 1 + 1 * (C₀ / (1 - ρ)) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul]
        gcongr
    _ ≤ 1 / t + C₀ / (t / 2) := by
        have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
        have : C₀ / (1 - ρ) ≤ C₀ / (t / 2) := div_le_div_of_nonneg_left hC₀0 (by positivity) hρt
        linarith
    _ = _ := by field_simp

/-- `|(−q)_j| ≤ C₀|(−q)_J|` for `j ≥ J`, `0 < Nt ≤ 1`, with the text's `C₀`. -/
theorem n69_c_negPoch_le_C0 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {t : ℝ} (ht : 0 < t) (hNt : (2 * M : ℕ) * t ≤ 1) {J j : ℕ} (hJj : J ≤ j) :
    ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j‖ ≤
      n69_c_C0 (2 * M) * ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) J‖ := by
  have hN0 : 0 < 2 * M := by omega
  have hρ0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hJj
  have h := n69_c_poch_R_le_C0 hζ hN0 ht hNt (z := -(((Real.exp (-t) : ℝ) : ℂ) * ζ) ^ (J + 1))
    (pow_nonneg hρ0 ((J + 1) * (2 * M))) (pow_le_one₀ hρ0 hρ1) (n55d_tail_pow hζ _ J) k
  rw [n55d_q_eq] at h ⊢
  rw [n55d_negPoch_add, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- **v168 Lemma P162**, at `q = ζe^{−t}`, `ζ` a primitive root of unity of even order `N = 2M`,
`K = 2^{N−1}N²`, `C₀ = 2^N e^{2K/N}`, `𝓡 = {z : z^N ∈ [0, 1]}`, `ν(J) = ⌊(J + M)/N⌋`.
(a) For `0 < Nt ≤ 1`: `|(z; q)_i| ≤ C₀` for `z ∈ 𝓡`, `i ≥ 0`, and `|G(z)| ≤ (1 + 2C₀)/t`.
(b) `|(−q)_J| ≤ 2^J (Jt)^{ν(J)}`, and `|(−q)_j| ≤ C₀|(−q)_J|` for `j ≥ J` and `0 < Nt ≤ 1`.
(c) For `J ≥ 0`, `0 < δ ≤ 1` there are `C₁, C₂, c, t₀ > 0` with
`|τ^{(J)}(z)| ≤ C₁|(−q)_J| + C₂t^{−1}e^{−c/t}` for `0 < t ≤ t₀`, `z ∈ 𝓡`, `|z| ≥ δ`.
(d) There is `C_N` with `|log|(−q)_n| − (1/(Nt))∫₀^{nt} log(1 − e^{−Ns}) ds| ≤ C_N + log(1/t)`,
so `e^{−C_N}t e^{h_N(nt)/t} ≤ |T_n(0)| ≤ (e^{C_N}/t)e^{h_N(nt)/t}`, `|T_n(e)| ≤ |T_n(0)|`
(`e ≥ 0` even), for all `n` and `0 < t ≤ 1`; `h_N″ ≤ −2`, `h_N′(u_N) = 0`,
`h_N(u_N) = π²/(15N²)`, `h_N(u) ≤ π²/(6N²) − u²`.

Scope: `G = n55d_G`, `τ^{(J)} = n55d_tau`, `T_n(2k) = n57c_T ζ t k n`, `h_N = n57c_h N`,
`u_N = n57c_uN N` as in `n55d_lemmaP162_abc` and `n57c_lemmaP162d`. Hypotheses that differ:
the first bound of (b) for every `t > 0`; (d) for `0 < t ≤ 1` (the text: `t ≤ ½`), with
`|T_n(e)| ≤ |T_n(0)|` for even `e ≥ 0` only (where `q^{en/2}` is a power of `q`); `h_N″ ≤ −2`
on `u > 0`, and in addition `h_N(u) ≤ π²/(15N²) − (u − u_N)²` for `u ≥ 0`.
Nothing of the statement is left out (the constant `C₀` is the text's).
[formalises: v168 Lemma P162] -/
theorem n69_c_lemmaP162 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ((∀ t : ℝ, 0 < t → (2 * M : ℕ) * t ≤ 1 → ∀ z : ℂ,
      (∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ z ^ (2 * M) = y) → ∀ i : ℕ,
      ‖qPochhammer z (ζ * cexp (-t)) i‖ ≤ n69_c_C0 (2 * M)) ∧
    (∀ t : ℝ, 0 < t → (2 * M : ℕ) * t ≤ 1 → ∀ z : ℂ,
      (∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ z ^ (2 * M) = y) →
      ‖n55d_G (ζ * cexp (-t)) z‖ ≤ (1 + 2 * n69_c_C0 (2 * M)) / t)) ∧
    ((∀ t : ℝ, 0 < t → ∀ J : ℕ, ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) J‖ ≤
      2 ^ J * ((J : ℝ) * t) ^ ((J + M) / (2 * M))) ∧
    (∀ t : ℝ, 0 < t → (2 * M : ℕ) * t ≤ 1 → ∀ J j : ℕ, J ≤ j →
      ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j‖ ≤
        n69_c_C0 (2 * M) * ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) J‖)) ∧
    (∀ (J : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 → ∃ C₁ C₂ c t₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < c ∧ 0 < t₀ ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ z : ℂ,
      (∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ z ^ (2 * M) = y) → δ ≤ ‖z‖ →
      ‖n55d_tau (ζ * cexp (-t)) J z‖ ≤
        C₁ * ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) J‖ +
          C₂ * t⁻¹ * Real.exp (-c / t)) ∧
    ((∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      |Real.log ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖ -
        1 / (2 * M * t) * ∫ s in (0 : ℝ)..n * t, Real.log (1 - Real.exp (-(2 * M * s)))| ≤
        C + Real.log (1 / t) ∧
      Real.exp (-C) * t * Real.exp (n57c_h (2 * M) (n * t) / t) ≤ ‖n57c_T ζ t 0 n‖ ∧
      ‖n57c_T ζ t 0 n‖ ≤ Real.exp C / t * Real.exp (n57c_h (2 * M) (n * t) / t) ∧
      ∀ k : ℕ, ‖n57c_T ζ t k n‖ ≤ ‖n57c_T ζ t 0 n‖) ∧
    (∀ u : ℝ, 0 < u → HasDerivAt (n57c_h (2 * M)) (n57c_h1 (2 * M) u) u ∧
      HasDerivAt (n57c_h1 (2 * M)) (n57c_h2 (2 * M) u) u ∧ n57c_h2 (2 * M) u ≤ -2) ∧
    n57c_h1 (2 * M) (n57c_uN (2 * M)) = 0 ∧
    n57c_h (2 * M) (n57c_uN (2 * M)) = Real.pi ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) ∧
    (∀ u : ℝ, 0 ≤ u → n57c_h (2 * M) u ≤
      Real.pi ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) - (u - n57c_uN (2 * M)) ^ 2) ∧
    (∀ u : ℝ, n57c_h (2 * M) u ≤ Real.pi ^ 2 / (6 * ((2 * M : ℕ) : ℝ) ^ 2) - u ^ 2)) := by
  have hN0 : 0 < 2 * M := by omega
  obtain ⟨-, ⟨hb1, -⟩, -⟩ := n55d_lemmaP162_abc hζ hM
  refine ⟨⟨fun t ht hNt z ⟨y, hy0, hy1, hz⟩ i ↦ n69_c_poch_R_le_C0 hζ hN0 ht hNt hy0 hy1 hz i,
    fun t ht hNt z ⟨y, hy0, hy1, hz⟩ ↦ n69_c_P162_G hζ hM ht hNt hy0 hy1 hz⟩,
    ⟨hb1, fun t ht hNt J j hJj ↦ n69_c_negPoch_le_C0 hζ hM ht hNt hJj⟩,
    fun J δ hδ0 hδ1 ↦ ?_, n57c_lemmaP162d hζ hM⟩
  obtain ⟨C₁, C₂, c, t₀, hc, ht₀, h⟩ := n55d_P162_c hζ hM J hδ0 hδ1
  refine ⟨max C₁ 1, max C₂ 1, c, t₀, by positivity, by positivity, hc, ht₀,
    fun t ht htt₀ z hz hδz ↦ (h t ht htt₀ z hz hδz).trans ?_⟩
  gcongr
  · exact le_max_left _ _
  · exact le_max_left _ _

end MockTheta.N69
