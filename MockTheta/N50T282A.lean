module

public import MockTheta.N47R
import Mathlib.Tactic

/-!
# v254 Theorem 282, the series part: the block multiplier and the two limits

Notation of v254 §1–§2: `X ≥ 1` odd, `ζ = e^{2πi/X}` (`n47_q0 X`),
`term_n(q, z) = q^{n(n+1)/2}zⁿ(−q; q)_n` (`n50_t282_term`, the terms of `F(z; q) = n21_F q z`),
`S_X(z) = Σ_{n<X} zⁿζ^{n(n+1)/2}(−ζ; ζ)_n` (`n50_t282_S`), and
`𝒲(T; p) = Σ (−T)^k p^{k²+k}(p; p²)_k` (`n21_W`).

* `n50_t282_block` (the block multiplier of §1): `term_{n+X}(ζ, z) = 2z^X·term_n(ζ, z)`;
* `n50_t282_hasSum`: for `|2z^X| < 1`, `Σ_n term_n(ζ, z) = S_X(z)/(1 − 2z^X)`;
* `n50_t282_radial` (the left side in the proof of Theorem 282): for `|2z^X| < 1`,
  `F(z; ρζ) → S_X(z)/(1 − 2z^X)` as `ρ → 1⁻`, by dominated convergence with a block bound;
* `n50_t282_dual_tendsto` (the dual series in the proof): if `p → −1` with `|p| ≤ 1` and
  `T → −w` with `|2w| < 1`, then `𝒲(T; p) → 1/(1 − 2w)`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N50

open MockTheta.N21 MockTheta.N47

/-- `term_n(q, z) = q^{n(n+1)/2}zⁿ(−q; q)_n`, the `n`-th term of `F(z; q)`. -/
def n50_t282_term (q z : ℂ) (n : ℕ) : ℂ := q ^ (n * (n + 1) / 2) * z ^ n * (-q; q)_n

/-- `S_X(z) = Σ_{n<X} zⁿζ^{n(n+1)/2}(−ζ; ζ)_n`, `ζ = e^{2πi/X}`. -/
def n50_t282_S (X : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ range X, z ^ n * n47_q0 X ^ (n * (n + 1) / 2) * (-n47_q0 X; n47_q0 X)_n

lemma n50_t282_F_eq (q z : ℂ) : n21_F q z = ∑' n, n50_t282_term q z n := rfl

lemma n50_t282_S_eq (X : ℕ) (z : ℂ) :
    n50_t282_S X z = ∑ n ∈ range X, n50_t282_term (n47_q0 X) z n :=
  sum_congr rfl fun n _ ↦ by unfold n50_t282_term; ring

lemma n50_t282_prim {X : ℕ} (hX : Odd X) : IsPrimitiveRoot (n47_q0 X) X := by
  have := Complex.isPrimitiveRoot_exp X hX.pos.ne'
  simpa [n47_q0] using this

/-- `Π_{j<X}(1 + cζ^{j+1}) = 1 + c^X` for a primitive `X`-th root of unity `ζ`, `X` odd. -/
theorem n50_t282_prod_odd {X : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ X) (hX : Odd X) (c : ℂ) :
    ∏ j ∈ range X, (1 + c * ζ ^ (j + 1)) = 1 + c ^ X := by
  have hX0 : 0 < X := hX.pos
  have h := hζ.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) (-c) hX0
  rw [one_pow, hX.neg_pow, sub_neg_eq_add] at h
  rw [h]
  have hz : ζ ≠ 0 := hζ.ne_zero hX0.ne'
  have hinj : Set.InjOn (fun j : ℕ ↦ ζ ^ (j + 1)) (range X) := by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    have : ζ ^ i = ζ ^ j := by
      simp only [pow_succ] at hij
      exact mul_right_cancel₀ hz hij
    exact hζ.pow_inj hi hj this
  have himg : (range X).image (fun j : ℕ ↦ ζ ^ (j + 1)) =
      Polynomial.nthRootsFinset X (1 : ℂ) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro μ hμ
      obtain ⟨j, -, rfl⟩ := mem_image.1 hμ
      rw [Polynomial.mem_nthRootsFinset hX0, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one,
        one_pow]
    · rw [card_image_of_injOn hinj, card_range, hζ.card_nthRootsFinset]
  rw [← himg, prod_image hinj]
  refine prod_congr rfl fun j _ ↦ ?_
  ring

lemma n50_t282_tri {X : ℕ} (hX : Odd X) (n : ℕ) :
    (n + X) * (n + X + 1) / 2 = n * (n + 1) / 2 + X * (n + (X + 1) / 2) := by
  obtain ⟨m, rfl⟩ := hX
  have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [h1, show (n + (2 * m + 1)) * (n + (2 * m + 1) + 1) =
    n * (n + 1) + 2 * ((2 * m + 1) * (n + (m + 1))) by ring, Nat.add_mul_div_left _ _ two_pos]

/-- **The block multiplier** (v254 §1): for odd `X` and `ζ = e^{2πi/X}`,
`term_{n+X}(ζ, z) = 2z^X·term_n(ζ, z)`. -/
theorem n50_t282_block {X : ℕ} (hX : Odd X) (z : ℂ) (n : ℕ) :
    n50_t282_term (n47_q0 X) z (n + X) = 2 * z ^ X * n50_t282_term (n47_q0 X) z n := by
  have hζ := n50_t282_prim hX
  set ζ := n47_q0 X
  have h1 : ζ ^ ((n + X) * (n + X + 1) / 2) = ζ ^ (n * (n + 1) / 2) := by
    rw [n50_t282_tri hX, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have h2 : (-ζ; ζ)_(n + X) = (-ζ; ζ)_n * 2 := by
    rw [n47_poch_neg, n47_poch_neg, prod_range_add]
    congr 1
    have := n50_t282_prod_odd hζ hX (ζ ^ n)
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow] at this
    rw [show (2 : ℂ) = 1 + 1 by norm_num, ← this]
    refine prod_congr rfl fun j _ ↦ ?_
    ring
  unfold n50_t282_term
  rw [h1, h2, pow_add]
  ring

theorem n50_t282_term_blocks {X : ℕ} (hX : Odd X) (z : ℂ) (k r : ℕ) :
    n50_t282_term (n47_q0 X) z (k * X + r) = (2 * z ^ X) ^ k * n50_t282_term (n47_q0 X) z r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * X + r = k * X + r + X by ring, n50_t282_block hX, ih, pow_succ]
    ring

/-- For `|2z^X| < 1`: `Σ_n term_n(ζ, z) = S_X(z)/(1 − 2z^X)`. -/
theorem n50_t282_hasSum {X : ℕ} (hX : Odd X) {z : ℂ} (hz : ‖2 * z ^ X‖ < 1) :
    HasSum (n50_t282_term (n47_q0 X) z) (n50_t282_S X z / (1 - 2 * z ^ X)) := by
  have : NeZero X := ⟨hX.pos.ne'⟩
  rw [← (Nat.divModEquiv X).symm.hasSum_iff]
  have hg := hasSum_geometric_of_norm_lt_one hz
  have hf := hasSum_fintype (fun r : Fin X ↦ n50_t282_term (n47_q0 X) z r)
  have hs : Summable fun p : ℕ × Fin X ↦
      (2 * z ^ X) ^ p.1 * n50_t282_term (n47_q0 X) z p.2 := by
    refine summable_mul_of_summable_norm (f := fun k : ℕ ↦ (2 * z ^ X) ^ k)
      (g := fun r : Fin X ↦ n50_t282_term (n47_q0 X) z r) ?_ (Summable.of_finite)
    simp only [norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg _) hz
  have h := hg.mul hf hs
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ n50_t282_term (n47_q0 X) z r), ← n50_t282_S_eq] at h
  convert h using 1
  · funext p
    simp only [Function.comp_apply, Nat.divModEquiv_symm_apply]
    exact n50_t282_term_blocks hX z p.1 p.2
  · rw [div_eq_inv_mul]

/-! ### The block bound and the radial limit -/

/-- The block bound at odd `X`: for `q = ρζ`, `0 < ρ ≤ 1`,
`‖Π_{j<X}(1 + q^{mX+j+1})‖ ≤ 2 + X²·2^X·(1 − ρ)`. -/
theorem n50_t282_block_le {X : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ X) (hX : Odd X)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (m : ℕ) :
    ‖∏ j ∈ range X, (1 + ((ρ : ℂ) * ζ) ^ (m * X + j + 1))‖ ≤
      2 + (X : ℝ) ^ 2 * 2 ^ X * (1 - ρ) := by
  have hX0 : 0 < X := hX.pos
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hX0.ne'
  set c : ℝ := ρ ^ ((m + 1) * X)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := pow_le_one₀ hρ0.le hρ1
  have hfac : ∀ j, ((ρ : ℂ) * ζ) ^ (m * X + j + 1) =
      ((ρ ^ (m * X + j + 1) : ℝ) : ℂ) * ζ ^ (j + 1) := by
    intro j
    rw [mul_pow, show m * X + j + 1 = X * m + (j + 1) by ring, pow_add ζ, pow_mul,
      hζ.pow_eq_one, one_pow, one_mul]
    push_cast; ring
  have hcomp : ∏ j ∈ range X, (1 + ((c : ℝ) : ℂ) * ζ ^ (j + 1)) = ((1 + c ^ X : ℝ) : ℂ) := by
    rw [n50_t282_prod_odd hζ hX]; push_cast; ring
  have hdiff : ∀ j < X, ‖(1 + ((ρ ^ (m * X + j + 1) : ℝ) : ℂ) * ζ ^ (j + 1)) -
      (1 + ((c : ℝ) : ℂ) * ζ ^ (j + 1))‖ ≤ X * (1 - ρ) := by
    intro j hj
    have e : (1 + ((ρ ^ (m * X + j + 1) : ℝ) : ℂ) * ζ ^ (j + 1)) -
        (1 + ((c : ℝ) : ℂ) * ζ ^ (j + 1)) =
          ((ρ ^ (m * X + j + 1) - c : ℝ) : ℂ) * ζ ^ (j + 1) := by
      push_cast; ring
    rw [e, norm_mul, norm_pow, hζ1, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hsplit : c = ρ ^ (m * X + j + 1) * ρ ^ (X - (j + 1)) := by
      rw [← pow_add]; change ρ ^ ((m + 1) * X) = _; congr 1
      have : j + 1 ≤ X := hj
      rw [add_mul, one_mul]
      omega
    have hA0 : 0 ≤ ρ ^ (m * X + j + 1) := by positivity
    have hA1 : ρ ^ (m * X + j + 1) ≤ 1 := pow_le_one₀ hρ0.le hρ1
    have hB1 : ρ ^ (X - (j + 1)) ≤ 1 := pow_le_one₀ hρ0.le hρ1
    have hbern := QSeries.Analytic.one_sub_pow_le_mul hρ0.le (X - (j + 1))
    have hcast : ((X - (j + 1) : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.sub_le _ _
    rw [abs_of_nonneg (by rw [hsplit]; nlinarith)]
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_right hcast (by linarith : (0 : ℝ) ≤ 1 - ρ)]
  have hnorm2 : ∀ (r : ℝ), 0 ≤ r → r ≤ 1 → ∀ j, ‖1 + (r : ℂ) * ζ ^ (j + 1)‖ ≤ 2 := by
    intro r h0 h1 j
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_pow, hζ1, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h0]
    linarith
  have hD := QSeries.Analytic.norm_prod_sub_prod_le_two_pow
    (fun j ↦ 1 + ((ρ ^ (m * X + j + 1) : ℝ) : ℂ) * ζ ^ (j + 1))
    (fun j ↦ 1 + ((c : ℝ) : ℂ) * ζ ^ (j + 1)) X
    (fun j _ ↦ hnorm2 _ (by positivity) (pow_le_one₀ hρ0.le hρ1) j)
    (fun j _ ↦ hnorm2 _ hc0 hc1 j)
  have hsum : ∑ j ∈ range X, ‖(1 + ((ρ ^ (m * X + j + 1) : ℝ) : ℂ) * ζ ^ (j + 1)) -
      (1 + ((c : ℝ) : ℂ) * ζ ^ (j + 1))‖ ≤ X * (X * (1 - ρ)) := by
    calc _ ≤ ∑ _j ∈ range X, (X : ℝ) * (1 - ρ) :=
          sum_le_sum fun j hj ↦ hdiff j (by simpa using hj)
      _ = _ := by simp
  simp only [hcomp] at hD
  have e : ∏ j ∈ range X, (1 + ((ρ : ℂ) * ζ) ^ (m * X + j + 1)) =
      ((1 + c ^ X : ℝ) : ℂ) + (∏ j ∈ range X, (1 + ((ρ ^ (m * X + j + 1) : ℝ) : ℂ) *
        ζ ^ (j + 1)) - ((1 + c ^ X : ℝ) : ℂ)) := by
    simp only [hfac]; ring
  rw [e]
  have hcX : c ^ X ≤ 1 := pow_le_one₀ hc0 hc1
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : 2 ^ X * (X * (X * (1 - ρ))) = (X : ℝ) ^ 2 * 2 ^ X * (1 - ρ) := by ring
  have := hD.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  linarith

lemma n50_t282_norm_poch_le {q : ℂ} (hq : ‖q‖ ≤ 1) (N : ℕ) (f : ℕ → ℕ) :
    ‖∏ j ∈ range N, (1 + q ^ (f j))‖ ≤ 2 ^ N := by
  rw [norm_prod]
  calc ∏ j ∈ range N, ‖1 + q ^ (f j)‖ ≤ ∏ _j ∈ range N, (2 : ℝ) := by
        refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_pow]
        linarith [pow_le_one₀ (norm_nonneg q) hq (n := f j)]
    _ = 2 ^ N := by simp

/-- The term bound: for `q = ρζ`, `0 < ρ ≤ 1`, `n = kX + r`, `r < X`,
`‖term_n(q, z)‖ ≤ ((2 + X²2^X(1 − ρ))·|z|^X)^k·(2|z|)^r`. -/
theorem n50_t282_term_le {X : ℕ} (hX : Odd X) (z : ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (k r : ℕ) :
    ‖n50_t282_term ((ρ : ℂ) * n47_q0 X) z (k * X + r)‖ ≤
      ((2 + (X : ℝ) ^ 2 * 2 ^ X * (1 - ρ)) * ‖z‖ ^ X) ^ k * (2 * ‖z‖) ^ r := by
  have hζ := n50_t282_prim hX
  have hζ1 : ‖n47_q0 X‖ = 1 := hζ.norm'_eq_one hX.pos.ne'
  set q : ℂ := (ρ : ℂ) * n47_q0 X
  have hq : ‖q‖ ≤ 1 := by
    simp only [q, norm_mul, hζ1, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    exact hρ1
  set B : ℝ := 2 + (X : ℝ) ^ 2 * 2 ^ X * (1 - ρ)
  have hB0 : 0 ≤ B := by
    have : 0 ≤ 1 - ρ := by linarith
    positivity
  unfold n50_t282_term
  rw [n47_poch_neg, prod_range_add, QSeries.Analytic.prod_range_mul_blocks, norm_mul, norm_mul,
    norm_mul, norm_pow, norm_pow]
  have h1 : ‖q‖ ^ ((k * X + r) * (k * X + r + 1) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
  have h2 : ‖∏ m ∈ range k, ∏ j ∈ range X, (1 + q ^ (m * X + j + 1))‖ ≤ B ^ k := by
    rw [norm_prod]
    calc ∏ m ∈ range k, ‖∏ j ∈ range X, (1 + q ^ (m * X + j + 1))‖ ≤ ∏ _m ∈ range k, B :=
          prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦ n50_t282_block_le hζ hX hρ0 hρ1 m
      _ = B ^ k := by simp
  have h3 : ‖∏ j ∈ range r, (1 + q ^ (k * X + j + 1))‖ ≤ 2 ^ r :=
    n50_t282_norm_poch_le hq r _
  have hz : ‖z‖ ^ (k * X + r) = (‖z‖ ^ X) ^ k * ‖z‖ ^ r := by
    rw [pow_add, mul_comm k X, pow_mul]
  rw [hz]
  calc ‖q‖ ^ ((k * X + r) * (k * X + r + 1) / 2) * ((‖z‖ ^ X) ^ k * ‖z‖ ^ r) *
        (‖∏ m ∈ range k, ∏ j ∈ range X, (1 + q ^ (m * X + j + 1))‖ *
          ‖∏ j ∈ range r, (1 + q ^ (k * X + j + 1))‖) ≤
        1 * ((‖z‖ ^ X) ^ k * ‖z‖ ^ r) * (B ^ k * 2 ^ r) := by gcongr
    _ = (B * ‖z‖ ^ X) ^ k * (2 * ‖z‖) ^ r := by rw [mul_pow, mul_pow]; ring

lemma n50_t282_summable_div {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {X : ℕ} [NeZero X] :
    Summable fun n : ℕ ↦ s ^ (n / X) := by
  rw [← (Nat.divModEquiv X).symm.summable_iff]
  have h : Summable fun p : ℕ × Fin X ↦ s ^ p.1 * (fun _ : Fin X ↦ (1 : ℝ)) p.2 :=
    Summable.mul_of_nonneg (summable_geometric_of_lt_one hs0 hs1) Summable.of_finite
      (fun _ ↦ by positivity) (fun _ ↦ zero_le_one)
  refine h.congr fun p ↦ ?_
  simp only [Function.comp_apply, Nat.divModEquiv_symm_apply, mul_one]
  congr 1
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pos_of_neZero X),
    Nat.div_eq_of_lt p.2.is_lt, Nat.zero_add]

/-- **The left side** in the proof of v254 Theorem 282: for odd `X` and `|2z^X| < 1`,
`F(z; ρζ) → S_X(z)/(1 − 2z^X)` as `ρ → 1⁻`. -/
theorem n50_t282_radial {X : ℕ} (hX : Odd X) {z : ℂ} (hz : ‖2 * z ^ X‖ < 1) :
    Tendsto (fun ρ : ℝ ↦ n21_F ((ρ : ℂ) * n47_q0 X) z) (𝓝[<] 1)
      (𝓝 (n50_t282_S X z / (1 - 2 * z ^ X))) := by
  have : NeZero X := ⟨hX.pos.ne'⟩
  rw [← (n50_t282_hasSum hX hz).tsum_eq]
  simp only [n50_t282_F_eq]
  set R : ℝ := ‖2 * z ^ X‖
  set s : ℝ := (1 + R) / 2
  have hR0 : 0 ≤ R := norm_nonneg _
  have hRs : R < s := by simp only [s]; linarith
  have hs1 : s < 1 := by simp only [s]; linarith
  have hs0 : 0 ≤ s := by linarith
  have hRe : R = 2 * ‖z‖ ^ X := by simp [R, norm_pow]
  set M : ℝ := (1 + 2 * ‖z‖) ^ X
  refine tendsto_tsum_of_dominated_convergence (bound := fun n ↦ M * s ^ (n / X))
    ((n50_t282_summable_div hs0 hs1).mul_left M) (fun n ↦ ?_) ?_
  · have hc : Continuous fun q : ℂ ↦ n50_t282_term q z n := by
      unfold n50_t282_term
      simp only [n47_poch_neg]
      fun_prop
    have h1 : Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) * n47_q0 X) (𝓝[<] 1) (𝓝 (n47_q0 X)) := by
      have : Continuous fun ρ : ℝ ↦ (ρ : ℂ) * n47_q0 X := by fun_prop
      have h := this.tendsto 1
      simp only [ofReal_one, one_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact (hc.tendsto _).comp h1
  · have hcont : Tendsto (fun ρ : ℝ ↦ (2 + (X : ℝ) ^ 2 * 2 ^ X * (1 - ρ)) * ‖z‖ ^ X)
        (𝓝[<] 1) (𝓝 R) := by
      have : Continuous fun ρ : ℝ ↦ (2 + (X : ℝ) ^ 2 * 2 ^ X * (1 - ρ)) * ‖z‖ ^ X := by
        fun_prop
      have h := this.tendsto 1
      simp only [sub_self, mul_zero, add_zero] at h
      rw [hRe]
      exact h.mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ ρ : ℝ in 𝓝[<] 1, 0 < ρ :=
      nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    filter_upwards [hcont.eventually_le_const hRs, hpos, self_mem_nhdsWithin] with ρ hρs hρ0 hρ1
    intro n
    have hρ1' : ρ ≤ 1 := le_of_lt hρ1
    have hn := Nat.div_add_mod' n X
    conv_lhs => rw [← hn]
    refine (n50_t282_term_le hX z hρ0 hρ1' _ _).trans ?_
    have hB0 : 0 ≤ (2 + (X : ℝ) ^ 2 * 2 ^ X * (1 - ρ)) * ‖z‖ ^ X := by
      have : 0 ≤ 1 - ρ := by linarith
      positivity
    have hr : (2 * ‖z‖) ^ (n % X) ≤ M := by
      calc (2 * ‖z‖) ^ (n % X) ≤ (1 + 2 * ‖z‖) ^ (n % X) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ M := pow_le_pow_right₀ (by linarith [norm_nonneg z])
            (Nat.mod_lt n (Nat.pos_of_neZero X)).le
    calc _ ≤ s ^ (n / X) * M := by
          gcongr
      _ = M * s ^ (n / X) := by ring

/-! ### The dual series at `p → −1` -/

/-- **The dual series** in the proof of v254 Theorem 282: if `p → −1` with `|p| ≤ 1` eventually
and `T → −w` with `|2w| < 1`, then `𝒲(T; p) → Σ_k (2w)^k = 1/(1 − 2w)`. -/
theorem n50_t282_dual_tendsto {α : Type*} {l : Filter α} {p T : α → ℂ} {w : ℂ}
    (hp : Tendsto p l (𝓝 (-1))) (hp1 : ∀ᶠ a in l, ‖p a‖ ≤ 1) (hT : Tendsto T l (𝓝 (-w)))
    (hw : ‖2 * w‖ < 1) :
    Tendsto (fun a ↦ n21_W (p a) (T a)) l (𝓝 (1 / (1 - 2 * w))) := by
  set s : ℝ := (1 + ‖2 * w‖) / 2
  have hs1 : s < 1 := by simp only [s]; linarith
  have hs : ‖2 * w‖ < s := by simp only [s]; linarith
  have hs0 : 0 ≤ s := by linarith [norm_nonneg (2 * w)]
  have hgeo : ∑' k : ℕ, (2 * w) ^ k = 1 / (1 - 2 * w) := by
    rw [tsum_geometric_of_norm_lt_one hw, one_div]
  rw [← hgeo]
  simp only [n21_W]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ s ^ k)
    (summable_geometric_of_lt_one hs0 hs1) (fun k ↦ ?_) ?_
  · have hc : Continuous fun pT : ℂ × ℂ ↦
        (-pT.2) ^ k * pT.1 ^ (k ^ 2 + k) * ∏ i ∈ range k, (1 - pT.1 ^ (2 * i + 1)) := by
      fun_prop
    have h := (hc.tendsto (-1, -w)).comp (hp.prodMk_nhds hT)
    have hv : (-(-w)) ^ k * (-1 : ℂ) ^ (k ^ 2 + k) *
        ∏ i ∈ range k, (1 - (-1 : ℂ) ^ (2 * i + 1)) = (2 * w) ^ k := by
      have he : Even (k ^ 2 + k) := by
        rw [sq]; exact Nat.even_mul_succ_self k
      rw [he.neg_one_pow, neg_neg]
      have : ∀ i : ℕ, (1 : ℂ) - (-1) ^ (2 * i + 1) = 2 := fun i ↦ by
        rw [pow_succ, pow_mul]; norm_num
      simp only [this, prod_const, card_range]
      ring
    simp only [Function.comp_def, hv] at h
    refine h.congr fun a ↦ ?_
    rw [n47_poch_odd]
  · have hT2 : Tendsto (fun a ↦ ‖2 * T a‖) l (𝓝 ‖2 * w‖) := by
      have := ((tendsto_const_nhds (x := (2 : ℂ))).mul hT).norm
      rwa [mul_neg, norm_neg] at this
    filter_upwards [hp1, hT2.eventually_le_const hs] with a ha hTa
    intro k
    rw [n47_poch_odd, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg]
    have h1 : ‖p a‖ ^ (k ^ 2 + k) ≤ 1 := pow_le_one₀ (norm_nonneg _) ha
    have h2 : ‖∏ i ∈ range k, (1 - p a ^ (2 * i + 1))‖ ≤ 2 ^ k := by
      rw [norm_prod]
      calc ∏ i ∈ range k, ‖1 - p a ^ (2 * i + 1)‖ ≤ ∏ _i ∈ range k, (2 : ℝ) := by
            refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
            refine (norm_sub_le _ _).trans ?_
            rw [norm_one, norm_pow]
            linarith [pow_le_one₀ (norm_nonneg (p a)) ha (n := 2 * i + 1)]
        _ = 2 ^ k := by simp
    have hT2a : 2 * ‖T a‖ ≤ s := by
      rw [norm_mul] at hTa; simpa using hTa
    calc ‖T a‖ ^ k * ‖p a‖ ^ (k ^ 2 + k) * ‖∏ i ∈ range k, (1 - p a ^ (2 * i + 1))‖ ≤
          ‖T a‖ ^ k * 1 * 2 ^ k := by gcongr
      _ = (2 * ‖T a‖) ^ k := by ring
      _ ≤ s ^ k := pow_le_pow_left₀ (by positivity) hT2a k

end MockTheta.N50
