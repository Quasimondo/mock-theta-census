module

public import QSeries.Analytic.RadialBlocks
public import QSeries.Analytic.OddRootRadial
public import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# q-Pochhammer symbols at `q = ρζ`, `ζ` a primitive root of unity of order `N`

Block estimates for `(z; q)_n` with `z ∈ 𝓡 = {z : z^N ∈ [0, 1]}`: a block of `N` consecutive
factors is within `D·(1 − ρ)·ρ^{bN}` (`D = 2^N N²`, `ρ = e^{−t}`) of `1 − z^N ρ^{bN²}`
(`Π_{l<N}(1 + wζ^l) = 1 − (−w)^N`), so `|(z; q)_n| ≤ 2^N e^D` for all `n`, and the blocks that are
`≤ ½` give a factor `2^{−min(⌊n/N⌋, L)}`.

* `n55d_poch_R_le`: the block bound for `z ∈ 𝓡`.
* `n55d_negPoch_le_nu`: `|(−q; q)_g| ≤ 2^g (g(1 − ρ))^{ν(g)}`, `ν(g) = ⌊(g + M)/N⌋`, for even
  order `N = 2M`.

These give v168 Lemma P162, v180 Lemma P174 (b and c), v191 Lemma P195 (the last two without
the integral bound P174 (a) used in the texts) and v97 Lemma P76, v98 Lemma P78.
-/

@[expose] public section

open Finset Complex QSeries.Analytic

noncomputable section

namespace MockTheta.N55

/-- The constant `D = 2^N N²` of the block comparison. -/
def n55d_D (N : ℕ) : ℝ := 2 ^ N * (N : ℝ) ^ 2

lemma n55d_D_nonneg (N : ℕ) : 0 ≤ n55d_D N := by unfold n55d_D; positivity

lemma n55d_zeta_M {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ζ ^ M = -1 := by
  have h1 : ζ ^ M * ζ ^ M = 1 := by rw [← pow_add, ← two_mul, hζ.pow_eq_one]
  have h2 : ζ ^ M ≠ 1 := by
    intro h
    have := Nat.le_of_dvd hM ((hζ.pow_eq_one_iff_dvd M).1 h)
    omega
  exact (mul_self_eq_one_iff.1 h1).resolve_left h2

/-- `Π_{l<N}(1 + wζ^l) = 1 − (−w)^N` for `ζ` a primitive `N`-th root of unity. -/
lemma n55d_prod_roots {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hN0 : 0 < N) (w : ℂ) :
    ∏ l ∈ range N, (1 + w * ζ ^ l) = 1 - (-w) ^ N := by
  classical
  have hinj : Set.InjOn (fun l : ℕ ↦ ζ ^ l) (range N) := fun i hi j hj hij ↦
    hζ.pow_inj (mem_range.1 hi) (mem_range.1 hj) hij
  have hset : Polynomial.nthRootsFinset N (1 : ℂ) = (range N).image (fun l : ℕ ↦ ζ ^ l) := by
    refine (eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_).symm
    · obtain ⟨l, -, rfl⟩ := mem_image.1 hy
      rw [Polynomial.mem_nthRootsFinset hN0, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one,
        one_pow]
    · rw [hζ.card_nthRootsFinset, card_image_of_injOn hinj, card_range]
  have h := hζ.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) (-w) hN0
  rw [hset, prod_image hinj, one_pow] at h
  rw [h]
  exact prod_congr rfl fun l _ ↦ by ring

lemma n55d_norm_rho_zeta_pow {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hN0 : 0 < N)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (k : ℕ) : ‖((ρ : ℂ) * ζ) ^ k‖ = ρ ^ k := by
  rw [norm_pow, norm_mul, hζ.norm'_eq_one hN0.ne', mul_one, Complex.norm_real,
    Real.norm_of_nonneg h0]

/-- The block comparison: `|Π_{l<N}(1 + w(ρζ)^l) − (1 − (−w)^N)| ≤ D(1 − ρ)|w|`, `|w| ≤ 1`. -/
lemma n55d_block_sub {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hN0 : 0 < N)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖∏ l ∈ range N, (1 + w * ((ρ : ℂ) * ζ) ^ l) - (1 - (-w) ^ N)‖ ≤
      n55d_D N * (1 - ρ) * ‖w‖ := by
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
        ‖w‖ * (N * (1 - ρ)) := by
      intro j hj
      have hjN : (j : ℝ) ≤ N := by exact_mod_cast (mem_range.1 hj).le
      have e : (1 + w * ((ρ : ℂ) * ζ) ^ j) - (1 + w * ζ ^ j) =
          w * ζ ^ j * ((ρ ^ j - 1 : ℝ) : ℂ) := by
        push_cast; ring
      rw [e, norm_mul, norm_mul, norm_pow, hζ1, one_pow, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (by linarith [hρj j])]
      have := one_sub_pow_le_mul h0 j
      have h1ρ : 0 ≤ 1 - ρ := by linarith
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      nlinarith
    calc (2 : ℝ) ^ N * ∑ j ∈ range N, ‖(1 + w * ((ρ : ℂ) * ζ) ^ j) - (1 + w * ζ ^ j)‖
        ≤ 2 ^ N * ∑ _j ∈ range N, ‖w‖ * (N * (1 - ρ)) := by gcongr with j hj; exact hterm j hj
      _ = n55d_D N * (1 - ρ) * ‖w‖ := by
          rw [sum_const, card_range, nsmul_eq_mul, n55d_D]; ring

lemma n55d_norm_le_one_of_pow {N : ℕ} (hN0 : 0 < N) {z : ℂ} {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hz : z ^ N = y) : ‖z‖ ≤ 1 := by
  have h : ‖z‖ ^ N ≤ 1 := by
    rw [← norm_pow, hz, Complex.norm_real, Real.norm_of_nonneg hy0]; exact hy1
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hN0.ne').1 h

/-- A block of `(z; q)_n` for `z ∈ 𝓡`: `≤ 1 − yρ^{bN²} + D(1 − ρ)ρ^{bN}`, `y = z^N`. -/
lemma n55d_block_R {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hN0 : 0 < N)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {z : ℂ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : z ^ N = y) (b : ℕ) :
    ‖∏ l ∈ range N, (1 - z * ((ρ : ℂ) * ζ) ^ (b * N + l))‖ ≤
      (1 - y * ρ ^ (b * N * N)) + n55d_D N * (1 - ρ) * ρ ^ (b * N) := by
  have hz1 := n55d_norm_le_one_of_pow hN0 hy0 hy1 hz
  set w : ℂ := -z * ((ρ ^ (b * N) : ℝ) : ℂ) with hw
  have hρb : ρ ^ (b * N) ≤ 1 := pow_le_one₀ h0 h1
  have hwn : ‖w‖ = ‖z‖ * ρ ^ (b * N) := by
    rw [hw, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg h0 _)]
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
  have hsub := n55d_block_sub hζ hN0 h0 h1 hw1
  have h1w : ‖(1 : ℂ) - (-w) ^ N‖ = 1 - y * ρ ^ (b * N * N) := by
    rw [hwN, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hD := n55d_D_nonneg N
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  calc ‖∏ l ∈ range N, (1 + w * ((ρ : ℂ) * ζ) ^ l)‖
      ≤ ‖(1 : ℂ) - (-w) ^ N‖ + ‖∏ l ∈ range N, (1 + w * ((ρ : ℂ) * ζ) ^ l) - (1 - (-w) ^ N)‖ := by
        have := norm_add_le ((1 : ℂ) - (-w) ^ N)
          (∏ l ∈ range N, (1 + w * ((ρ : ℂ) * ζ) ^ l) - (1 - (-w) ^ N))
        rwa [add_sub_cancel] at this
    _ ≤ (1 - y * ρ ^ (b * N * N)) + n55d_D N * (1 - ρ) * ‖w‖ := by rw [h1w]; linarith
    _ ≤ _ := by
        gcongr
        rw [hwn]; nlinarith [norm_nonneg z, pow_nonneg h0 (b * N)]

/-- `Π_{b<B} β_b ≤ 2^{−min(B, L)}·exp(Σ e_b)` if `β_b ≤ 1 + e_b` and `β_b ≤ ½` for `b < L`. -/
lemma n55d_prod_le_half_pow (β e : ℕ → ℝ) (L : ℕ) (hβ0 : ∀ b, 0 ≤ β b)
    (he : ∀ b, β b ≤ 1 + e b) (he0 : ∀ b, 0 ≤ e b) (hL : ∀ b < L, β b ≤ 1 / 2) (B : ℕ) :
    ∏ b ∈ range B, β b ≤ (1 / 2) ^ (min B L) * Real.exp (∑ b ∈ range B, e b) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [prod_range_succ, sum_range_succ, Real.exp_add]
    have hP : 0 ≤ ∏ b ∈ range B, β b := prod_nonneg fun b _ ↦ hβ0 b
    have hexp : 1 + e B ≤ Real.exp (e B) := by linarith [Real.add_one_le_exp (e B)]
    by_cases hB : B < L
    · rw [show min (B + 1) L = min B L + 1 by omega, pow_succ]
      have : β B ≤ 1 / 2 * Real.exp (e B) := by
        have := hL B hB
        have : 1 ≤ Real.exp (e B) := Real.one_le_exp (he0 B)
        linarith
      calc (∏ b ∈ range B, β b) * β B
          ≤ ((1 / 2) ^ (min B L) * Real.exp (∑ b ∈ range B, e b)) *
            (1 / 2 * Real.exp (e B)) := mul_le_mul ih this (hβ0 B) (by positivity)
        _ = _ := by ring
    · rw [show min (B + 1) L = min B L by omega]
      calc (∏ b ∈ range B, β b) * β B
          ≤ ((1 / 2) ^ (min B L) * Real.exp (∑ b ∈ range B, e b)) * Real.exp (e B) :=
            mul_le_mul ih ((he B).trans hexp) (hβ0 B) (by positivity)
        _ = _ := by ring

lemma n55d_geom_le {N : ℕ} (hN0 : 0 < N) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (B : ℕ) :
    ∑ b ∈ range B, (1 - ρ) * ρ ^ (b * N) ≤ 1 := by
  calc ∑ b ∈ range B, (1 - ρ) * ρ ^ (b * N) ≤ ∑ b ∈ range B, (1 - ρ) * ρ ^ b := by
        refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact pow_le_pow_of_le_one h0 h1 (Nat.le_mul_of_pos_right b hN0)
    _ = 1 - ρ ^ B := by rw [← mul_sum, mul_neg_geom_sum]
    _ ≤ 1 := by linarith [pow_nonneg h0 B]

/-- **The block bound** for `z ∈ 𝓡`, `q = ρζ`: `|(z; q)_n| ≤ 2^N e^D 2^{−min(⌊n/N⌋, L)}` whenever
the block bounds `1 − yρ^{bN²} + D(1 − ρ)ρ^{bN}` are `≤ ½` for `b < L`. -/
lemma n55d_poch_R_le {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hN0 : 0 < N)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {z : ℂ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : z ^ N = y) (L : ℕ)
    (hL : ∀ b < L, (1 - y * ρ ^ (b * N * N)) + n55d_D N * (1 - ρ) * ρ ^ (b * N) ≤ 1 / 2)
    (n : ℕ) :
    ‖qPochhammer z ((ρ : ℂ) * ζ) n‖ ≤ 2 ^ N * Real.exp (n55d_D N) * (1 / 2) ^ (min (n / N) L) := by
  have hz1 := n55d_norm_le_one_of_pow hN0 hy0 hy1 hz
  have hD := n55d_D_nonneg N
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
    nlinarith [pow_le_one₀ h0 h1 (n := k), pow_nonneg h0 k, norm_nonneg z]
  have htail : ‖∏ k ∈ range (n % N), (1 - z * ((ρ : ℂ) * ζ) ^ (n / N * N + k))‖ ≤ 2 ^ N := by
    rw [norm_prod]
    calc ∏ k ∈ range (n % N), ‖1 - z * ((ρ : ℂ) * ζ) ^ (n / N * N + k)‖
        ≤ ∏ _k ∈ range (n % N), (2 : ℝ) := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun k _ ↦ hfac _
      _ = 2 ^ (n % N) := by rw [prod_const, card_range]
      _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) (Nat.mod_lt n hN0).le
  set e : ℕ → ℝ := fun b ↦ n55d_D N * (1 - ρ) * ρ ^ (b * N) with he
  have hblocks : ‖∏ b ∈ range (n / N), ∏ l ∈ range N, (1 - z * ((ρ : ℂ) * ζ) ^ (b * N + l))‖ ≤
      (1 / 2) ^ (min (n / N) L) * Real.exp (n55d_D N) := by
    rw [norm_prod]
    refine (n55d_prod_le_half_pow _ e L (fun _ ↦ norm_nonneg _) (fun b ↦ ?_)
      (fun b ↦ by positivity) (fun b hb ↦ ?_) _).trans ?_
    · refine (n55d_block_R hζ hN0 h0 h1 hy0 hy1 hz b).trans ?_
      have : 0 ≤ y * ρ ^ (b * N * N) := mul_nonneg hy0 (pow_nonneg h0 _)
      simp only [he]; linarith
    · exact (n55d_block_R hζ hN0 h0 h1 hy0 hy1 hz b).trans (hL b hb)
    · gcongr
      calc ∑ b ∈ range (n / N), e b = n55d_D N * ∑ b ∈ range (n / N), (1 - ρ) * ρ ^ (b * N) := by
            rw [mul_sum]; refine sum_congr rfl fun b _ ↦ ?_; simp only [he]; ring
        _ ≤ n55d_D N * 1 := mul_le_mul_of_nonneg_left (n55d_geom_le hN0 h0 h1 _) hD
        _ = _ := mul_one _
  rw [hsplit, norm_mul]
  calc _ ≤ ((1 / 2) ^ (min (n / N) L) * Real.exp (n55d_D N)) * 2 ^ N :=
        mul_le_mul hblocks htail (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- `|(z; q)_n| ≤ 2^N e^D` for `z ∈ 𝓡`, all `n`. -/
lemma n55d_poch_R_le_C0 {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hN0 : 0 < N)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {z : ℂ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : z ^ N = y) (n : ℕ) :
    ‖qPochhammer z ((ρ : ℂ) * ζ) n‖ ≤ 2 ^ N * Real.exp (n55d_D N) := by
  have := n55d_poch_R_le hζ hN0 h0 h1 hy0 hy1 hz 0 (fun b hb ↦ absurd hb (by omega)) n
  simpa using this

/-! ## The factors `1 + q^i` with `i ≡ M mod N` -/

lemma n55d_negPoch_eq (q : ℂ) (g : ℕ) :
    qPochhammer (-q) q g = ∏ i ∈ range g, (1 + q ^ (i + 1)) := by
  unfold qPochhammer
  refine prod_congr rfl fun i _ ↦ ?_
  rw [pow_succ]; ring

/-- `|(−q; q)_g| ≤ 2^g (g(1 − ρ))^{ν(g)}`, `ν(g) = ⌊(g + M)/(2M)⌋`, at `q = ρζ`. -/
lemma n55d_negPoch_le_nu {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (g : ℕ) :
    ‖qPochhammer (-((ρ : ℂ) * ζ)) ((ρ : ℂ) * ζ) g‖ ≤
      2 ^ g * ((g : ℝ) * (1 - ρ)) ^ ((g + M) / (2 * M)) := by
  have hN0 : 0 < 2 * M := by omega
  have hζM := n55d_zeta_M hζ hM
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  rw [n55d_negPoch_eq]
  induction g with
  | zero =>
    rw [Nat.div_eq_of_lt (by omega)]; simp
  | succ g ih =>
    rw [prod_range_succ, norm_mul]
    have hgg : (g : ℝ) * (1 - ρ) ≤ ((g + 1 : ℕ) : ℝ) * (1 - ρ) := by
      gcongr; linarith
    have hgn : 0 ≤ (g : ℝ) * (1 - ρ) := by positivity
    by_cases hd : 2 * M ∣ g + 1 + M
    · have hν : (g + 1 + M) / (2 * M) = (g + M) / (2 * M) + 1 := by
        rw [show g + 1 + M = (g + M) + 1 by ring, Nat.succ_div_of_dvd (by
          rw [show g + M + 1 = g + 1 + M by ring]; exact hd)]
      rw [hν]
      have hz : ζ ^ (g + 1) = -1 := by
        have h2 : ζ ^ (g + 1 + M) = 1 := (hζ.pow_eq_one_iff_dvd _).2 hd
        rw [pow_add, hζM] at h2
        linear_combination -h2
      have hfac : ‖1 + ((ρ : ℂ) * ζ) ^ (g + 1)‖ ≤ ((g + 1 : ℕ) : ℝ) * (1 - ρ) := by
        rw [mul_pow, hz, show (1 : ℂ) + (ρ : ℂ) ^ (g + 1) * -1 = ((1 - ρ ^ (g + 1) : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by
            linarith [pow_le_one₀ h0 h1 (n := g + 1)])]
        exact one_sub_pow_le_mul h0 _
      calc ‖∏ i ∈ range g, (1 + ((ρ : ℂ) * ζ) ^ (i + 1))‖ * ‖1 + ((ρ : ℂ) * ζ) ^ (g + 1)‖
          ≤ (2 ^ g * ((g : ℝ) * (1 - ρ)) ^ ((g + M) / (2 * M))) *
            (((g + 1 : ℕ) : ℝ) * (1 - ρ)) := mul_le_mul ih hfac (norm_nonneg _) (by positivity)
        _ ≤ (2 ^ g * (((g + 1 : ℕ) : ℝ) * (1 - ρ)) ^ ((g + M) / (2 * M))) *
            (((g + 1 : ℕ) : ℝ) * (1 - ρ)) := by gcongr
        _ ≤ _ := by
            rw [pow_succ 2 g, pow_succ _ ((g + M) / (2 * M))]
            have : 0 ≤ 2 ^ g * (((g + 1 : ℕ) : ℝ) * (1 - ρ)) ^ ((g + M) / (2 * M)) *
              (((g + 1 : ℕ) : ℝ) * (1 - ρ)) := by positivity
            nlinarith
    · have hν : (g + 1 + M) / (2 * M) = (g + M) / (2 * M) := by
        rw [show g + 1 + M = (g + M) + 1 by ring, Nat.succ_div_of_not_dvd (by
          rw [show g + M + 1 = g + 1 + M by ring]; exact hd)]
      rw [hν]
      have hfac : ‖1 + ((ρ : ℂ) * ζ) ^ (g + 1)‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, n55d_norm_rho_zeta_pow hζ hN0 h0]
        linarith [pow_le_one₀ h0 h1 (n := g + 1)]
      calc ‖∏ i ∈ range g, (1 + ((ρ : ℂ) * ζ) ^ (i + 1))‖ * ‖1 + ((ρ : ℂ) * ζ) ^ (g + 1)‖
          ≤ (2 ^ g * ((g : ℝ) * (1 - ρ)) ^ ((g + M) / (2 * M))) * 2 :=
            mul_le_mul ih hfac (norm_nonneg _) (by positivity)
        _ ≤ (2 ^ g * (((g + 1 : ℕ) : ℝ) * (1 - ρ)) ^ ((g + M) / (2 * M))) * 2 := by gcongr
        _ = _ := by ring

/-- `(−ζ; ζ)_g = 0` exactly for `g ≥ M`. -/
lemma n55d_negPoch_zeta_eq_zero_iff {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M))
    (hM : 0 < M) (g : ℕ) : qPochhammer (-ζ) ζ g = 0 ↔ M ≤ g := by
  rw [n55d_negPoch_eq, prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    have h1 : ζ ^ (i + 1) = -1 := by linear_combination h
    have h2 : ζ ^ (2 * (i + 1)) = 1 := by rw [pow_mul', h1]; norm_num
    obtain ⟨k, hk⟩ := (hζ.pow_eq_one_iff_dvd _).1 h2
    have hi' := mem_range.1 hi
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · omega
    · nlinarith
  · intro hg
    refine ⟨M - 1, mem_range.2 (by omega), ?_⟩
    rw [Nat.sub_add_cancel hM, n55d_zeta_M hζ hM]; ring

end MockTheta.N55
