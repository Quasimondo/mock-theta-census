module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Radial limits of `Σ c_n(q)·q^{n(n+1)/2}(−q; q)_n` at an even root of unity

Let `ζ` be a primitive `X`-th root of unity, `X` even, and `q = ρζ`, `0 < ρ < 1`. The products
`(−q; q)_n = Π_{k<n}(1 + q^{k+1})` vanish at `q = ζ` for `n ≥ X/2`, and a block of `X`
consecutive factors is nearly `1 − c^X` (`c = ρ^{(m+1)X}`), because
`Π_{j<X}(1 + cζ^{j+1}) = 1 − c^X` (`prod_one_add_mul_pow_succ`). This gives:

* `norm_block_le`: with `δ = 1 − ρ`, `C = X²(2^X + 1)`, the block
  `B_m = Π_{j<X}(1 + q^{mX+j+1})` has `‖B_m‖ ≤ (m + 1)Cδ` and `‖B_m‖ ≤ 1 + Cδ`;
* `norm_radial_term_le`: `‖q^{n(n+1)/2}(−q; q)_n‖ ≤ K·sⁿ` for all `0 < ρ < 1` and `n`, with
  constants `K`, `s < 1` depending only on `X`;
* `tendsto_radial_sum`: **the radial limit**. If `‖c_n(q)‖ ≤ 1` for `‖q‖ ≤ 1` and each `c_n` is
  continuous at `ζ`, then as `ρ → 1⁻`,
  `Σ_n c_n(ρζ)(ρζ)^{n(n+1)/2}(−ρζ; ρζ)_n → Σ_{n<X/2} c_n(ζ)ζ^{n(n+1)/2}(−ζ; ζ)_n`.

The proof is Lemma R1 of addendum v20 of the mock theta census, with the estimates of the
text turned into a dominating geometric sequence for Tannery's theorem.
-/

@[expose] public section

open Finset Filter Topology

noncomputable section

namespace QSeries.Analytic

/-! ### The product over a full set of roots of unity -/

/-- `Π_{j<X}(1 + cζ^{j+1}) = 1 − c^X` for a primitive `X`-th root of unity `ζ`, `X` even. -/
theorem prod_one_add_mul_pow_succ {X : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ X) (hX : Even X)
    (hX0 : 0 < X) (c : ℂ) : ∏ j ∈ range X, (1 + c * ζ ^ (j + 1)) = 1 - c ^ X := by
  have h := hζ.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) (-c) hX0
  rw [one_pow, hX.neg_pow] at h
  rw [h]
  have hz : ζ ≠ 0 := hζ.ne_zero hX0.ne'
  have hinj : Set.InjOn (fun j : ℕ ↦ ζ ^ (j + 1)) (range X) := by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    have : ζ ^ i = ζ ^ j := by
      simp only [pow_succ] at hij
      exact mul_right_cancel₀ hz hij
    exact hζ.pow_inj hi hj this
  have himg : (range X).image (fun j : ℕ ↦ ζ ^ (j + 1)) = Polynomial.nthRootsFinset X (1 : ℂ) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro μ hμ
      obtain ⟨j, -, rfl⟩ := mem_image.1 hμ
      rw [Polynomial.mem_nthRootsFinset hX0, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [card_image_of_injOn hinj, card_range, hζ.card_nthRootsFinset]
  rw [← himg, prod_image hinj]
  refine prod_congr rfl fun j _ ↦ ?_
  ring

/-! ### Products of factors of size at most 2 -/

/-- `‖Π aⱼ − Π bⱼ‖ ≤ 2^N Σ‖aⱼ − bⱼ‖` if all `‖aⱼ‖, ‖bⱼ‖ ≤ 2`. -/
theorem norm_prod_sub_prod_le_two_pow (a b : ℕ → ℂ) (N : ℕ)
    (ha : ∀ j < N, ‖a j‖ ≤ 2) (hb : ∀ j < N, ‖b j‖ ≤ 2) :
    ‖∏ j ∈ range N, a j - ∏ j ∈ range N, b j‖ ≤ 2 ^ N * ∑ j ∈ range N, ‖a j - b j‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ih := ih (fun j hj ↦ ha j (by omega)) (fun j hj ↦ hb j (by omega))
    have hPa : ‖∏ j ∈ range N, a j‖ ≤ 2 ^ N := by
      rw [norm_prod]
      calc ∏ j ∈ range N, ‖a j‖ ≤ ∏ _j ∈ range N, (2 : ℝ) :=
            prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ha j (by simp at hj; omega)
        _ = 2 ^ N := by simp
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have e : (∏ j ∈ range N, a j) * a N - (∏ j ∈ range N, b j) * b N =
        (∏ j ∈ range N, a j) * (a N - b N) + (∏ j ∈ range N, a j - ∏ j ∈ range N, b j) * b N := by
      ring
    rw [e]
    have hS : 0 ≤ ∑ j ∈ range N, ‖a j - b j‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
    calc _ ≤ ‖∏ j ∈ range N, a j‖ * ‖a N - b N‖ +
          ‖∏ j ∈ range N, a j - ∏ j ∈ range N, b j‖ * ‖b N‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ 2 ^ N * ‖a N - b N‖ + (2 ^ N * ∑ j ∈ range N, ‖a j - b j‖) * 2 := by
          gcongr
          · exact hb N (by omega)
      _ ≤ 2 ^ (N + 1) * (∑ j ∈ range N, ‖a j - b j‖ + ‖a N - b N‖) := by
          rw [pow_succ]; nlinarith [norm_nonneg (a N - b N), pow_pos (two_pos (α := ℝ)) N]

/-! ### Elementary real inequalities -/

/-- Bernoulli: `1 − ρⁿ ≤ n(1 − ρ)` for `0 ≤ ρ`. -/
theorem one_sub_pow_le_mul {ρ : ℝ} (h0 : 0 ≤ ρ) (n : ℕ) :
    1 - ρ ^ n ≤ n * (1 - ρ) := by
  have := one_add_mul_le_pow (a := -(1 - ρ)) (by linarith) n
  have e : 1 + -(1 - ρ) = ρ := by ring
  rw [e] at this
  linarith

/-- `ρⁿ ≤ e^{−(1−ρ)n}` for `0 ≤ ρ`. -/
theorem pow_le_exp_neg_mul {ρ : ℝ} (h0 : 0 ≤ ρ) (n : ℕ) :
    ρ ^ n ≤ Real.exp (-((1 - ρ) * n)) := by
  have h : ρ ≤ Real.exp (-(1 - ρ)) := by
    have := Real.add_one_le_exp (-(1 - ρ)); linarith
  calc ρ ^ n ≤ Real.exp (-(1 - ρ)) ^ n := pow_le_pow_left₀ h0 h n
    _ = Real.exp (-((1 - ρ) * n)) := by rw [← Real.exp_nat_mul]; ring_nf

/-! ### The blocks -/

/-- The constant `C = X²(2^X + 1)` of the block estimate. -/
def blockConst (X : ℕ) : ℝ := (X : ℝ) ^ 2 * (2 ^ X + 1)

theorem blockConst_pos {X : ℕ} (hX0 : 0 < X) : 0 < blockConst X := by
  unfold blockConst; have : (0 : ℝ) < X := by exact_mod_cast hX0
  positivity

/-- **The block estimate.** For `q = ρζ`, `0 < ρ < 1`, `δ = 1 − ρ`, the block
`B_m = Π_{j<X}(1 + q^{mX+j+1})` satisfies `‖B_m‖ ≤ (m + 1)Cδ` and `‖B_m‖ ≤ 1 + Cδ`. -/
theorem norm_block_le {X : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ X) (hX : Even X) (hX0 : 0 < X)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ‖∏ j ∈ range X, (1 + ((ρ : ℂ) * ζ) ^ (m * X + j + 1))‖ ≤
        (m + 1) * blockConst X * (1 - ρ) ∧
      ‖∏ j ∈ range X, (1 + ((ρ : ℂ) * ζ) ^ (m * X + j + 1))‖ ≤ 1 + blockConst X * (1 - ρ) := by
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hX0.ne'
  set c : ℝ := ρ ^ ((m + 1) * X)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX0
  -- the factors
  have hfac : ∀ j, ((ρ : ℂ) * ζ) ^ (m * X + j + 1) =
      ((ρ ^ (m * X + j + 1) : ℝ) : ℂ) * ζ ^ (j + 1) := by
    intro j
    rw [mul_pow, show m * X + j + 1 = X * m + (j + 1) by ring, pow_add ζ, pow_mul, hζ.pow_eq_one,
      one_pow, one_mul]
    push_cast; ring
  have hcomp : ∏ j ∈ range X, (1 + ((c : ℝ) : ℂ) * ζ ^ (j + 1)) = ((1 - c ^ X : ℝ) : ℂ) := by
    rw [prod_one_add_mul_pow_succ hζ hX hX0]; push_cast; ring
  have hdiff : ∀ j < X, ‖(1 + ((ρ ^ (m * X + j + 1) : ℝ) : ℂ) * ζ ^ (j + 1)) -
      (1 + ((c : ℝ) : ℂ) * ζ ^ (j + 1))‖ ≤ X * (1 - ρ) := by
    intro j hj
    have e : (1 + ((ρ ^ (m * X + j + 1) : ℝ) : ℂ) * ζ ^ (j + 1)) -
        (1 + ((c : ℝ) : ℂ) * ζ ^ (j + 1)) = ((ρ ^ (m * X + j + 1) - c : ℝ) : ℂ) * ζ ^ (j + 1) := by
      push_cast; ring
    rw [e, norm_mul, norm_pow, hζ1, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hsplit : c = ρ ^ (m * X + j + 1) * ρ ^ (X - (j + 1)) := by
      rw [← pow_add]; change ρ ^ ((m + 1) * X) = _; congr 1
      have : j + 1 ≤ X := hj
      rw [add_mul, one_mul]
      omega
    have hA0 : 0 ≤ ρ ^ (m * X + j + 1) := by positivity
    have hA1 : ρ ^ (m * X + j + 1) ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have hB1 : ρ ^ (X - (j + 1)) ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have hbern := one_sub_pow_le_mul hρ0.le (X - (j + 1))
    have hcast : ((X - (j + 1) : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.sub_le _ _
    rw [abs_of_nonneg (by rw [hsplit]; nlinarith)]
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_right hcast (by linarith : (0 : ℝ) ≤ 1 - ρ)]
  have hnorm2 : ∀ (r : ℝ), 0 ≤ r → r ≤ 1 → ∀ j, ‖1 + (r : ℂ) * ζ ^ (j + 1)‖ ≤ 2 := by
    intro r h0 _ j
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_pow, hζ1, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h0]
    linarith
  have hD := norm_prod_sub_prod_le_two_pow
    (fun j ↦ 1 + ((ρ ^ (m * X + j + 1) : ℝ) : ℂ) * ζ ^ (j + 1))
    (fun j ↦ 1 + ((c : ℝ) : ℂ) * ζ ^ (j + 1)) X
    (fun j _ ↦ hnorm2 _ (by positivity) (pow_le_one₀ hρ0.le hρ1.le) j)
    (fun j _ ↦ hnorm2 _ hc0 hc1 j)
  have hsum : ∑ j ∈ range X, ‖(1 + ((ρ ^ (m * X + j + 1) : ℝ) : ℂ) * ζ ^ (j + 1)) -
      (1 + ((c : ℝ) : ℂ) * ζ ^ (j + 1))‖ ≤ X * (X * (1 - ρ)) := by
    calc _ ≤ ∑ _j ∈ range X, (X : ℝ) * (1 - ρ) := sum_le_sum fun j hj ↦ hdiff j (by simpa using hj)
      _ = _ := by simp
  simp only [hcomp] at hD
  have hP : ‖∏ j ∈ range X, (1 + ((ρ : ℂ) * ζ) ^ (m * X + j + 1))‖ ≤
      (1 - c ^ X) + 2 ^ X * (X * (X * (1 - ρ))) := by
    have e : ∏ j ∈ range X, (1 + ((ρ : ℂ) * ζ) ^ (m * X + j + 1)) =
        ((1 - c ^ X : ℝ) : ℂ) + (∏ j ∈ range X, (1 + ((ρ ^ (m * X + j + 1) : ℝ) : ℂ) *
          ζ ^ (j + 1)) - ((1 - c ^ X : ℝ) : ℂ)) := by
      simp only [hfac]; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hD.trans ?_))
    · rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [pow_le_one₀ hc0 hc1 (n := X)])]
    · exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hcX : 1 - c ^ X ≤ (m + 1) * X ^ 2 * (1 - ρ) := by
    have := one_sub_pow_le_mul hρ0.le ((m + 1) * X * X)
    rw [show c ^ X = ρ ^ ((m + 1) * X * X) by rw [← pow_mul]]
    push_cast at this; nlinarith
  have hcX1 : 1 - c ^ X ≤ 1 := by have := pow_nonneg hc0 X; linarith
  have hδ : 0 < 1 - ρ := by linarith
  unfold blockConst
  constructor
  · refine hP.trans ?_
    have hm : (1 : ℝ) ≤ m + 1 := by have := m.cast_nonneg (α := ℝ); linarith
    have h2 : (0 : ℝ) ≤ 2 ^ X * (X ^ 2 * (1 - ρ)) := by positivity
    nlinarith
  · refine hP.trans ?_
    nlinarith

/-- A product over `range (B·X)` as a product of `B` blocks of `X` factors. -/
theorem prod_range_mul_blocks (f : ℕ → ℂ) (B X : ℕ) :
    ∏ k ∈ range (B * X), f k = ∏ m ∈ range B, ∏ j ∈ range X, f (m * X + j) := by
  induction B with
  | zero => simp
  | succ B ih => rw [prod_range_succ, ← ih, add_mul, one_mul, prod_range_add]

/-- `ρ^{n(n+1)/2} ≤ e^{−(1−ρ)·(BX)²/2}` for `BX ≤ n`. -/
theorem pow_tri_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {n N : ℕ} (hN : N ≤ n) :
    ρ ^ (n * (n + 1) / 2) ≤ Real.exp (-((1 - ρ) * ((N : ℝ) ^ 2 / 2))) := by
  refine (pow_le_exp_neg_mul h0 _).trans (Real.exp_le_exp.2 ?_)
  have hdvd : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  have hc : ((n * (n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) * (n + 1) / 2 := by
    rw [Nat.cast_div hdvd (by norm_num)]; push_cast; ring
  rw [hc]
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have : (N : ℝ) ^ 2 / 2 ≤ (n : ℝ) * (n + 1) / 2 := by nlinarith
  nlinarith

/-- The rate `λ = 1/(8(2^X + 1))` of the geometric bound. -/
def radialRate (X : ℕ) : ℝ := 1 / (8 * (2 ^ X + 1))

theorem radialRate_pos (X : ℕ) : 0 < radialRate X := by unfold radialRate; positivity

theorem radialRate_le (X : ℕ) : radialRate X ≤ 1 / 8 := by
  unfold radialRate
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (1 : ℝ) ≤ 2 ^ X := one_le_pow₀ (by norm_num)
  nlinarith

/-- The exponent estimate in the regime `2BCδ > 1`. -/
theorem radial_exponent_le {δ B X2 C lam : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hB : 0 ≤ B)
    (hX2 : 1 ≤ X2) (hC : 0 < C) (hl : lam ≤ 1 / 8) (hlC : lam * C = X2 / 8)
    (h1 : 1 < 2 * B * C * δ) :
    -(δ * (B ^ 2 * X2 / 2)) + C * δ * B ≤ -(lam * B) + (4 * C ^ 2 + C) := by
  have hu0 : 0 ≤ δ * B := mul_nonneg hδ0 hB
  have huC : 1 / 2 ≤ δ * B * C := by linarith [show 2 * B * C * δ = 2 * (δ * B * C) by ring]
  have e : -(δ * (B ^ 2 * X2 / 2)) + C * δ * B = -((δ * B) * (B * X2) / 2) + C * (δ * B) := by
    ring
  rw [e]
  set u := δ * B
  set V := B * X2
  have hV0 : 0 ≤ V := mul_nonneg hB (by linarith)
  rcases le_or_gt (4 * C) V with h2 | h2
  · have h3 : C * u ≤ u * V / 4 := by
      have := mul_le_mul_of_nonneg_left h2 hu0; linarith
    have h5 : lam * B * C = V / 8 := by
      rw [mul_right_comm, hlC]; ring
    have h6 : lam * B * C ≤ u * V / 4 * C := by
      rw [h5]
      have := mul_le_mul_of_nonneg_right huC hV0
      nlinarith
    have h7 : lam * B ≤ u * V / 4 := le_of_mul_le_mul_right h6 hC
    have h8 : 0 ≤ 4 * C ^ 2 + C := by positivity
    linarith
  · have hBV : B ≤ V := by
      have := mul_le_mul_of_nonneg_left hX2 hB; simp only [V]; linarith
    have hB4 : B < 4 * C := by linarith
    have huB : u ≤ B := by
      have := mul_le_mul_of_nonneg_right hδ1 hB; simp only [u]; linarith
    have h8 : C * u ≤ 4 * C ^ 2 := by
      have := mul_le_mul_of_nonneg_left (huB.trans hB4.le) hC.le; nlinarith
    have h9 : lam * B ≤ C := by
      have := mul_le_mul hl hB4.le hB (by norm_num) |>.trans_eq (by ring : 1 / 8 * (4 * C) = C / 2)
      linarith
    have h10 : 0 ≤ u * V / 2 := by positivity
    linarith

/-- The block-count bound: `‖q^{n(n+1)/2}(−q; q)_n‖ ≤ 2^X e^{A} e^{−λB}`, `B = ⌊n/X⌋`,
`A = 4C² + C`. -/
theorem norm_radial_term_le_blocks {X : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ X) (hX : Even X)
    (hX0 : 0 < X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ‖((ρ : ℂ) * ζ) ^ (n * (n + 1) / 2) * ∏ k ∈ range n, (1 + ((ρ : ℂ) * ζ) ^ (k + 1))‖ ≤
      2 ^ X * Real.exp (4 * blockConst X ^ 2 + blockConst X) *
        Real.exp (-(radialRate X * (n / X : ℕ))) := by
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hX0.ne'
  set C := blockConst X with hCdef
  set lam := radialRate X with hlam
  have hC : 0 < C := blockConst_pos hX0
  have hl0 : 0 < lam := radialRate_pos X
  have hl8 : lam ≤ 1 / 8 := radialRate_le X
  set δ := 1 - ρ with hδdef
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  set B := n / X
  set r := n % X
  have hn : n = B * X + r := by have := Nat.div_add_mod n X; simp only [B, r]; linarith
  have hr : r < X := Nat.mod_lt _ hX0
  set q : ℂ := (ρ : ℂ) * ζ
  have hq : ‖q‖ = ρ := by
    simp only [q, norm_mul, hζ1, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have hf2 : ∀ k, ‖1 + q ^ (k + 1)‖ ≤ 2 := by
    intro k
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow, hq]
    have := pow_le_one₀ hρ0.le hρ1.le (n := k + 1); linarith
  -- split the product
  have hsplit : ∏ k ∈ range n, (1 + q ^ (k + 1)) =
      (∏ m ∈ range B, ∏ j ∈ range X, (1 + q ^ (m * X + j + 1))) *
        ∏ i ∈ range r, (1 + q ^ (B * X + i + 1)) := by
    rw [hn, prod_range_add, prod_range_mul_blocks (fun k ↦ 1 + q ^ (k + 1))]
  have hrest : ‖∏ i ∈ range r, (1 + q ^ (B * X + i + 1))‖ ≤ 2 ^ X := by
    rw [norm_prod]
    calc ∏ i ∈ range r, ‖1 + q ^ (B * X + i + 1)‖ ≤ ∏ _i ∈ range r, (2 : ℝ) :=
          prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hf2 _
      _ = 2 ^ r := by simp
      _ ≤ 2 ^ X := pow_le_pow_right₀ (by norm_num) hr.le
  set Pd := ∏ m ∈ range B, ‖∏ j ∈ range X, (1 + q ^ (m * X + j + 1))‖
  have hPd0 : 0 ≤ Pd := prod_nonneg fun _ _ ↦ norm_nonneg _
  have hpow : ‖q ^ (n * (n + 1) / 2)‖ ≤ Real.exp (-(δ * (((B * X : ℕ) : ℝ) ^ 2 / 2))) := by
    rw [norm_pow, hq]; exact pow_tri_le hρ0.le hρ1.le (by omega)
  have hmain : ‖q ^ (n * (n + 1) / 2) * ∏ k ∈ range n, (1 + q ^ (k + 1))‖ ≤
      Real.exp (-(δ * (((B * X : ℕ) : ℝ) ^ 2 / 2))) * Pd * 2 ^ X := by
    rw [norm_mul, hsplit, norm_mul, norm_prod, ← mul_assoc]
    gcongr
  have hA0 : 0 ≤ 4 * C ^ 2 + C := by positivity
  have hBX : (((B * X : ℕ) : ℝ)) = (B : ℝ) * X := by push_cast; ring
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX0
  have hlamC : lam * C = (X : ℝ) ^ 2 / 8 := by
    simp only [hlam, hCdef, radialRate, blockConst]; field_simp
  have hB0 : (0 : ℝ) ≤ B := B.cast_nonneg
  refine hmain.trans ?_
  rcases le_or_gt (2 * B * C * δ) 1 with h1 | h1
  · -- every block is at most 1/2
    have hPd : Pd ≤ (1 / 2) ^ B := by
      calc Pd ≤ ∏ _m ∈ range B, (1 / 2 : ℝ) := by
            refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m hm ↦ ?_
            refine (norm_block_le hζ hX hX0 hρ0 hρ1 m).1.trans ?_
            have : (m : ℝ) + 1 ≤ B := by
              have := mem_range.1 hm; exact_mod_cast this
            nlinarith
        _ = (1 / 2) ^ B := by simp
    have hhalf : (1 / 2 : ℝ) ^ B ≤ Real.exp (-(lam * B)) := by
      rw [show -(lam * (B : ℝ)) = B * (-lam) by ring, Real.exp_nat_mul]
      refine pow_le_pow_left₀ (by norm_num) ?_ B
      have := Real.add_one_le_exp (-lam); linarith
    have he1 : Real.exp (-(δ * (((B * X : ℕ) : ℝ) ^ 2 / 2))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := sq_nonneg (((B * X : ℕ) : ℝ)); nlinarith)
    have hA1 : 1 ≤ Real.exp (4 * C ^ 2 + C) := Real.one_le_exp hA0
    calc Real.exp (-(δ * (((B * X : ℕ) : ℝ) ^ 2 / 2))) * Pd * 2 ^ X ≤ 1 * (1 / 2) ^ B * 2 ^ X := by
          gcongr
      _ ≤ 1 * Real.exp (-(lam * B)) * 2 ^ X := by gcongr
      _ ≤ _ := by
          rw [one_mul, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          nlinarith [pow_pos (two_pos (α := ℝ)) X]
  · -- many blocks
    have hPd : Pd ≤ Real.exp (C * δ * B) := by
      calc Pd ≤ ∏ _m ∈ range B, Real.exp (C * δ) := by
            refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦ ?_
            refine (norm_block_le hζ hX hX0 hρ0 hρ1 m).2.trans ?_
            have := Real.add_one_le_exp (C * δ); linarith
        _ = Real.exp (C * δ * B) := by
            rw [prod_const, card_range, ← Real.exp_nat_mul]; ring_nf
    have hf : -(δ * (((B * X : ℕ) : ℝ) ^ 2 / 2)) + C * δ * B ≤ -(lam * B) + (4 * C ^ 2 + C) := by
      have e : (((B * X : ℕ) : ℝ) ^ 2 / 2) = (B : ℝ) ^ 2 * (X : ℝ) ^ 2 / 2 := by rw [hBX]; ring
      rw [e]
      exact radial_exponent_le hδ0.le hδ1 hB0 (by nlinarith) hC hl8 (by rw [hlamC]) h1
    calc Real.exp (-(δ * (((B * X : ℕ) : ℝ) ^ 2 / 2))) * Pd * 2 ^ X ≤
          Real.exp (-(δ * (((B * X : ℕ) : ℝ) ^ 2 / 2))) * Real.exp (C * δ * B) * 2 ^ X := by
          gcongr
      _ = 2 ^ X * Real.exp (-(δ * (((B * X : ℕ) : ℝ) ^ 2 / 2)) + C * δ * B) := by
          rw [Real.exp_add]; ring
      _ ≤ 2 ^ X * Real.exp (-(lam * B) + (4 * C ^ 2 + C)) := by gcongr
      _ = _ := by rw [Real.exp_add]; ring

/-- **The dominating geometric bound**: there are `K ≥ 0` and `0 ≤ s < 1`, depending only on
`X`, with `‖q^{n(n+1)/2}(−q; q)_n‖ ≤ K·sⁿ` for `q = ρζ`, all `0 < ρ < 1` and all `n`. -/
theorem norm_radial_term_le {X : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ X) (hX : Even X)
    (hX0 : 0 < X) : ∃ K s : ℝ, 0 ≤ K ∧ 0 ≤ s ∧ s < 1 ∧ ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ n : ℕ,
      ‖((ρ : ℂ) * ζ) ^ (n * (n + 1) / 2) * ∏ k ∈ range n, (1 + ((ρ : ℂ) * ζ) ^ (k + 1))‖ ≤
        K * s ^ n := by
  set lam := radialRate X
  have hl0 : 0 < lam := radialRate_pos X
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX0
  refine ⟨2 ^ X * Real.exp (4 * blockConst X ^ 2 + blockConst X) * Real.exp lam,
    Real.exp (-(lam / X)), by positivity, (Real.exp_pos _).le,
    Real.exp_lt_one_iff.2 (by have : 0 < lam / X := by positivity
                              linarith), fun ρ hρ0 hρ1 n ↦ ?_⟩
  refine (norm_radial_term_le_blocks hζ hX hX0 hρ0 hρ1 n).trans ?_
  rw [mul_assoc (2 ^ X * _), ← Real.exp_nat_mul, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hdm : (n : ℝ) < ((n / X : ℕ) + 1) * X := by
    have := Nat.lt_div_mul_add (a := n) hX0
    have h' : n < (n / X + 1) * X := by rw [add_mul, one_mul]; exact this
    exact_mod_cast h'
  have : (n : ℝ) / X < (n / X : ℕ) + 1 := by rw [div_lt_iff₀ hXr]; exact hdm
  have e : (n : ℝ) * -(lam / X) = -(lam * ((n : ℝ) / X)) := by ring
  rw [e]
  nlinarith

/-! ### The radial limit -/

/-- `(−ζ; ζ)_n = Π_{k<n}(1 + ζ^{k+1}) = 0` for `n ≥ X/2`, `ζ` a primitive `X`-th root of unity,
`X ≥ 2` even. -/
theorem prod_one_add_root_eq_zero {X : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ X) (hX : Even X)
    (hX0 : 0 < X) {n : ℕ} (hn : X / 2 ≤ n) : ∏ k ∈ range n, (1 + ζ ^ (k + 1)) = 0 := by
  obtain ⟨M, rfl⟩ := hX
  have hM : 0 < M := by omega
  have hM2 : (M + M) / 2 = M := by omega
  rw [hM2] at hn
  have h2 : IsPrimitiveRoot (ζ ^ M) 2 := by
    have := hζ.pow_of_dvd (p := M) hM.ne' ⟨2, by ring⟩
    rwa [show (M + M) / M = 2 by rw [← two_mul, Nat.mul_div_cancel _ hM]] at this
  refine prod_eq_zero (i := M - 1) (mem_range.2 (by omega)) ?_
  rw [show M - 1 + 1 = M by omega, h2.eq_neg_one_of_two_right]
  ring

/-- **The radial limit** (Lemma R1 of v20, generic form). Let `ζ` be a primitive `X`-th root
of unity, `X ≥ 2` even, and let `c_n : ℂ → ℂ` satisfy `‖c_n(q)‖ ≤ 1` for `‖q‖ ≤ 1`, each `c_n`
continuous at `ζ`. As `ρ → 1⁻`,
`Σ_n c_n(ρζ)(ρζ)^{n(n+1)/2}(−ρζ; ρζ)_n → Σ_{n<X/2} c_n(ζ)ζ^{n(n+1)/2}(−ζ; ζ)_n`. -/
theorem tendsto_radial_sum {X : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ X) (hX : Even X)
    (hX0 : 0 < X) (c : ℕ → ℂ → ℂ) (hc : ∀ n q, ‖q‖ ≤ 1 → ‖c n q‖ ≤ 1)
    (hcc : ∀ n, ContinuousAt (c n) ζ) :
    Tendsto (fun ρ : ℝ ↦ ∑' n, c n ((ρ : ℂ) * ζ) * ((ρ : ℂ) * ζ) ^ (n * (n + 1) / 2) *
        ∏ k ∈ range n, (1 + ((ρ : ℂ) * ζ) ^ (k + 1))) (𝓝[<] 1)
      (𝓝 (∑ n ∈ range (X / 2), c n ζ * ζ ^ (n * (n + 1) / 2) *
        ∏ k ∈ range n, (1 + ζ ^ (k + 1)))) := by
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hX0.ne'
  obtain ⟨K, s, hK, hs0, hs1, hb⟩ := norm_radial_term_le hζ hX hX0
  have hsum : ∑' n, c n ζ * ζ ^ (n * (n + 1) / 2) * ∏ k ∈ range n, (1 + ζ ^ (k + 1)) =
      ∑ n ∈ range (X / 2), c n ζ * ζ ^ (n * (n + 1) / 2) * ∏ k ∈ range n, (1 + ζ ^ (k + 1)) := by
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [prod_one_add_root_eq_zero hζ hX hX0 (by simpa using hn), mul_zero]
  rw [← hsum]
  refine tendsto_tsum_of_dominated_convergence (bound := fun n ↦ K * s ^ n)
    ((summable_geometric_of_lt_one hs0 hs1).mul_left K) (fun n ↦ ?_) ?_
  · have hcont : ContinuousAt (fun ρ : ℝ ↦ c n ((ρ : ℂ) * ζ) * ((ρ : ℂ) * ζ) ^ (n * (n + 1) / 2) *
        ∏ k ∈ range n, (1 + ((ρ : ℂ) * ζ) ^ (k + 1))) 1 := by
      have h1 : ContinuousAt (fun ρ : ℝ ↦ c n ((ρ : ℂ) * ζ)) 1 := by
        refine ContinuousAt.comp (g := c n) ?_ (by fun_prop)
        simpa using hcc n
      exact (h1.mul (by fun_prop)).mul (continuous_finsetProd _ fun k _ ↦ by fun_prop).continuousAt
    have := hcont.tendsto
    simp only [Complex.ofReal_one, one_mul] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  · have hev : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), 0 < ρ ∧ ρ < 1 := by
      have h1 : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ < 1 := self_mem_nhdsWithin
      have h2 : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), 0 < ρ :=
        nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
      exact h2.and h1
    filter_upwards [hev] with ρ ⟨hρ0, hρ1⟩ n
    have hq : ‖(ρ : ℂ) * ζ‖ ≤ 1 := by
      rw [norm_mul, hζ1, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le]; exact hρ1.le
    rw [mul_assoc, norm_mul]
    calc _ ≤ 1 * (K * s ^ n) := by
          gcongr
          · exact hc n _ hq
          · exact hb ρ hρ0 hρ1 n
      _ = K * s ^ n := one_mul _

end QSeries.Analytic
