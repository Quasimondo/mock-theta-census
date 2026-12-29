module

public import MockTheta.N77AL3Pair
public import MockTheta.N19HeckeBailey
import Mathlib.Tactic

/-!
# Theorem 345 of v294: `(q²; q²)_∞L(q)` as a double sum over a cone

Notation of v294 §0 and `MockTheta.N77AL3Pair`: `|q| < 1`, `Sₙ = Σ_{j=0}^{2n} q^{j(j+1)/2}`,
`L(q) = Σ_{k≥0} q^{2k²+2k}/((q²; q²)ₖ(1 − q^{2k+1}))` (`n77_al3_L`, as in v292) and
`D(q) = Σ_{n≥0} (−1)ⁿq^{3n²+2n}(1 + q^{2n+1})Sₙ` (`n77_al3_D`).

* `n77_al3_theorem345_i`: (i) `(q²; q²)_∞·L(q) = D(q)`, from Lemma P420 and the weak Bailey lemma
  over `ℂ` (`N19.n19_hk_weak_bailey`);
* `n77_al3_theorem345_ii`: (ii) `D(q) = ½Σ_{(n,j)∈ℤ²} sg(12n + 1 − 6j)(−1)ⁿq^{3n²+2n+j(j+1)/2}`,
  which is the sum of the text over `N = 6n + 2`, `J = 2j + 1`
  (`sg(2N − 3J) = sg(12n + 1 − 6j)`, `(N − 2)/6 = n`, `(2N² + 3J² − 11)/24 = 3n² + 2n + T_j`);
* `n77_al3_theorem345`: both.
-/

@[expose] public section

open Finset QSeries.Analytic MockTheta.N19
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- `L(q) = Σ_{k≥0} q^{2k²+2k}/((q²; q²)ₖ(1 − q^{2k+1}))` (v292). -/
def n77_al3_L (q : ℂ) : ℂ :=
  ∑' k : ℕ, q ^ (2 * k ^ 2 + 2 * k) / ((q ^ 2; q ^ 2)_k * (1 - q ^ (2 * k + 1)))

/-- `D(q) = Σ_{n≥0} (−1)ⁿq^{3n²+2n}(1 + q^{2n+1})Sₙ`. -/
def n77_al3_D (q : ℂ) : ℂ :=
  ∑' n : ℕ, (-1) ^ n * q ^ (3 * n ^ 2 + 2 * n) * (1 + q ^ (2 * n + 1)) * n77_al3_S q n

lemma n77_al3_norm_S {q : ℂ} (hq : ‖q‖ ≤ 1) (n : ℕ) : ‖n77_al3_S q n‖ ≤ 2 * n + 1 := by
  unfold n77_al3_S
  calc ‖∑ j ∈ range (2 * n + 1), q ^ (j * (j + 1) / 2)‖
      ≤ ∑ j ∈ range (2 * n + 1), ‖q ^ (j * (j + 1) / 2)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range (2 * n + 1), (1 : ℝ) := by
        gcongr with j
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq
    _ = 2 * n + 1 := by simp

lemma n77_al3_summable_lin_geom {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) :
    Summable fun r : ℕ ↦ ((2 * r + 1 : ℝ)) * x ^ r := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hx0])
  have h0 := summable_geometric_of_lt_one hx0 hx
  convert (h1.mul_left 2).add h0 using 1
  funext r; simp; ring

/-- **Theorem 345 (i)** (v294): `(q²; q²)_∞·L(q) = Σ_{n≥0} (−1)ⁿq^{3n²+2n}(1 + q^{2n+1})Sₙ`.

Scope: `q ∈ ℂ`, `|q| < 1`; proved from Lemma P420 (`n77_al3_lemmaP420_b`) and the weak Bailey lemma
over `ℂ` (`N19.n19_hk_weak_bailey`); the expansion `1 + q − q⁵ − …` is not stated.
[formalises: v294 Theorem 345 (i)] -/
theorem n77_al3_theorem345_i {q : ℂ} (hq : ‖q‖ < 1) :
    (q ^ 2; q ^ 2)_∞ * n77_al3_L q = n77_al3_D q := by
  set ρ := ‖q‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg q
  have hq2 : ‖q ^ 2‖ < 1 := n77_al3_sq_lt hq
  have hn2 : ‖q ^ 2‖ = ρ ^ 2 := norm_pow q 2
  have hρ2 : ρ ^ 2 < 1 := by rw [← hn2]; exact hq2
  have h1q2 : 1 - q ^ 2 ≠ 0 := n77_al3_one_sub_pow_ne hq (by norm_num)
  have hden : 1 - ρ ^ 2 ≤ ‖1 - q ^ 2‖ := by
    have := norm_sub_norm_le (1 : ℂ) (q ^ 2); rw [norm_one, hn2] at this; exact this
  have hdpos : 0 < 1 - ρ ^ 2 := by linarith
  -- summability of the α side
  have hα : Summable fun r ↦ ‖(q ^ 2) ^ r * (q ^ 2) ^ r ^ 2 * n77_al3_alpha q r‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      ((n77_al3_summable_lin_geom (sq_nonneg ρ) hρ2).mul_left (2 / (1 - ρ ^ 2)))
    have hS := n77_al3_norm_S hq.le r
    have hp1 : ‖q ^ (r ^ 2)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ hρ0 hq.le
    have hp2 : ‖(q ^ 2) ^ (r ^ 2)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq2.le
    have hp3 : ‖1 + q ^ (2 * r + 1)‖ ≤ 2 := by
      calc ‖1 + q ^ (2 * r + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (2 * r + 1)‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by
          rw [norm_one, norm_pow]; gcongr; exact pow_le_one₀ hρ0 hq.le
        _ = 2 := by norm_num
    have hα1 : ‖n77_al3_alpha q r‖ ≤ 2 * (2 * r + 1) / (1 - ρ ^ 2) := by
      unfold n77_al3_alpha
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine div_le_div₀ (by positivity) ?_ hdpos hden
      calc ‖q ^ r ^ 2‖ * ‖1 + q ^ (2 * r + 1)‖ * ‖n77_al3_S q r‖ ≤ 1 * 2 * (2 * r + 1) := by
            gcongr
        _ = 2 * (2 * r + 1) := by ring
    rw [norm_mul, norm_mul, norm_pow, hn2]
    calc (ρ ^ 2) ^ r * ‖(q ^ 2) ^ r ^ 2‖ * ‖n77_al3_alpha q r‖
        ≤ (ρ ^ 2) ^ r * 1 * (2 * (2 * r + 1) / (1 - ρ ^ 2)) := by gcongr
      _ = 2 / (1 - ρ ^ 2) * ((2 * r + 1) * (ρ ^ 2) ^ r) := by ring
  -- summability of the β side
  set c : ℝ := qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖ with hc
  have hc0 : 0 < c := qPochhammerInf_norm_pos hq2
  have hcle : ∀ k, c ≤ ‖(q ^ 2; q ^ 2)_k‖ := qPochhammerInf_norm_le_norm_qPochhammer hq2
  have hβ : Summable fun j ↦ ‖(q ^ 2) ^ j * (q ^ 2) ^ j ^ 2 * n77_al3_beta q j‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (sq_nonneg ρ) hρ2).mul_left (1 / (c * (1 - ρ))))
    have hp2 : ‖(q ^ 2) ^ (j ^ 2)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq2.le
    have hd1 : 1 - ρ ≤ ‖1 - q ^ (2 * j + 1)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (q ^ (2 * j + 1))
      rw [norm_one, norm_pow] at this
      have : ρ ^ (2 * j + 1) ≤ ρ := pow_le_of_le_one hρ0 hq.le (by omega)
      linarith
    have hβ1 : ‖n77_al3_beta q j‖ ≤ 1 / (c * (1 - ρ)) := by
      unfold n77_al3_beta
      rw [norm_div, norm_one, norm_mul]
      exact one_div_le_one_div_of_le (mul_pos hc0 (by linarith)) (mul_le_mul (hcle j) hd1
        (by linarith) (norm_nonneg _))
    rw [norm_mul, norm_mul, norm_pow, hn2]
    calc (ρ ^ 2) ^ j * ‖(q ^ 2) ^ j ^ 2‖ * ‖n77_al3_beta q j‖
        ≤ (ρ ^ 2) ^ j * 1 * (1 / (c * (1 - ρ))) := by gcongr
      _ = 1 / (c * (1 - ρ)) * (ρ ^ 2) ^ j := by ring
  have hwb := n19_hk_weak_bailey hq2 hq2.le (n77_al3_alpha q) (n77_al3_beta q)
    (n77_al3_lemmaP420_b hq) hα hβ
  have hL : n77_al3_L q = ∑' j, (q ^ 2) ^ j * (q ^ 2) ^ j ^ 2 * n77_al3_beta q j := by
    unfold n77_al3_L
    refine tsum_congr fun j ↦ ?_
    rw [n77_al3_beta]
    ring
  have hD : n77_al3_D q =
      (1 - q ^ 2) * ∑' r, (q ^ 2) ^ r * (q ^ 2) ^ r ^ 2 * n77_al3_alpha q r := by
    rw [← tsum_mul_left]
    unfold n77_al3_D
    refine tsum_congr fun r ↦ ?_
    rw [n77_al3_alpha]
    field_simp
    ring
  rw [hL, hD, ← hwb, qPochhammerInf_eq_one_sub_mul (q ^ 2) hq2]
  ring

/-! ### The lattice form -/

/-- `P(n) = 3n² + 2n` (as a natural number). -/
def n77_al3_P (n : ℤ) : ℕ := (3 * n ^ 2 + 2 * n).toNat

/-- `T(j) = j(j + 1)/2` (as a natural number). -/
def n77_al3_T (j : ℤ) : ℕ := (j * (j + 1) / 2).toNat

/-- `sg(12n + 1 − 6j)` (never `0`). -/
def n77_al3_sg (n j : ℤ) : ℤ := if 0 < 12 * n + 1 - 6 * j then 1 else -1

/-- The terms `(−1)ⁿq^{3n²+2n}q^{j(j+1)/2}` on `ℤ²`. -/
def n77_al3_g (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  (-1 : ℂ) ^ p.1 * q ^ (n77_al3_P p.1) * q ^ (n77_al3_T p.2)

/-- The cone coefficients: `1` on `n ≥ 0, 0 ≤ j ≤ 2n`, `−1` on `n < 0, 0 ≤ j ≤ −2n − 2`. -/
def n77_al3_cc (n j : ℤ) : ℤ :=
  if 0 ≤ n ∧ 0 ≤ j ∧ j ≤ 2 * n then 1 else if n < 0 ∧ 0 ≤ j ∧ j ≤ -2 * n - 2 then -1 else 0

lemma n77_al3_sg_cc (n j : ℤ) :
    n77_al3_sg n j + n77_al3_sg n (-1 - j) = 2 * (n77_al3_cc n j + n77_al3_cc n (-1 - j)) := by
  unfold n77_al3_sg n77_al3_cc
  split_ifs <;> omega

lemma n77_al3_P_nat (m : ℕ) : n77_al3_P m = 3 * m ^ 2 + 2 * m := by
  unfold n77_al3_P
  rw [show (3 * (m : ℤ) ^ 2 + 2 * m) = ((3 * m ^ 2 + 2 * m : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast]

lemma n77_al3_P_neg (m : ℕ) : n77_al3_P (-((m : ℤ) + 1)) = 3 * m ^ 2 + 2 * m + (2 * m + 1) := by
  unfold n77_al3_P
  rw [show (3 * (-((m : ℤ) + 1)) ^ 2 + 2 * -((m : ℤ) + 1)) =
    ((3 * m ^ 2 + 2 * m + (2 * m + 1) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]

lemma n77_al3_T_nat (m : ℕ) : n77_al3_T m = m * (m + 1) / 2 := by
  unfold n77_al3_T
  rw [show (m : ℤ) * ((m : ℤ) + 1) / 2 = ((m * (m + 1) / 2 : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast]

lemma n77_al3_T_refl (j : ℤ) : n77_al3_T (-1 - j) = n77_al3_T j := by
  unfold n77_al3_T
  rw [show (-1 - j) * (-1 - j + 1) = j * (j + 1) by ring]

lemma n77_al3_T_neg (m : ℕ) : n77_al3_T (-((m : ℤ) + 1)) = m * (m + 1) / 2 := by
  rw [show -((m : ℤ) + 1) = -1 - (m : ℤ) by ring, n77_al3_T_refl, n77_al3_T_nat]

lemma n77_al3_g_refl (q : ℂ) (n j : ℤ) : n77_al3_g q (n, -1 - j) = n77_al3_g q (n, j) := by
  simp only [n77_al3_g, n77_al3_T_refl]

lemma n77_al3_neg_one_zpow_neg (m : ℕ) : (-1 : ℂ) ^ (-((m : ℤ) + 1)) = -(-1) ^ m := by
  rw [zpow_neg, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    pow_succ]
  rcases neg_one_pow_eq_or ℂ m with h | h <;> simp [h]

/-- `Σ_{n∈ℤ} ρ^{f(n)}` converges when `f(m) ≥ m` and `f(−m−1) ≥ m`. -/
lemma n77_al3_summable_int {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (f : ℤ → ℕ)
    (h1 : ∀ m : ℕ, m ≤ f m) (h2 : ∀ m : ℕ, m ≤ f (-((m : ℤ) + 1))) :
    Summable fun n : ℤ ↦ ρ ^ f n := by
  have hg := summable_geometric_of_lt_one hρ0 hρ
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun m ↦ pow_le_pow_of_le_one hρ0 hρ.le (h1 m)) hg
  · exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun m ↦ pow_le_pow_of_le_one hρ0 hρ.le (h2 m)) hg

lemma n77_al3_le_T (m : ℕ) : m ≤ m * (m + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · nlinarith

lemma n77_al3_summable_g {q : ℂ} (hq : ‖q‖ < 1) : Summable fun p ↦ ‖n77_al3_g q p‖ := by
  have hρ0 := norm_nonneg q
  have hP := n77_al3_summable_int hρ0 hq n77_al3_P (fun m ↦ by rw [n77_al3_P_nat]; nlinarith)
    (fun m ↦ by rw [n77_al3_P_neg]; nlinarith)
  have hT1 : ∀ m : ℕ, m ≤ n77_al3_T m := fun m ↦ by
    rw [n77_al3_T_nat]; exact n77_al3_le_T m
  have hT2 : ∀ m : ℕ, m ≤ n77_al3_T (-((m : ℤ) + 1)) := fun m ↦ by
    rw [n77_al3_T_neg]; exact n77_al3_le_T m
  have hT := n77_al3_summable_int hρ0 hq n77_al3_T hT1 hT2
  convert hP.mul_of_nonneg hT (fun _ ↦ by positivity) (fun _ ↦ by positivity) using 1
  funext p
  simp [n77_al3_g, norm_pow, norm_zpow]

lemma n77_al3_summable_mul {q : ℂ} (hq : ‖q‖ < 1) (w : ℤ × ℤ → ℤ) (hw : ∀ p, |w p| ≤ 2) :
    Summable fun p ↦ (w p : ℂ) * n77_al3_g q p := by
  refine Summable.of_norm_bounded ((n77_al3_summable_g hq).mul_left 2) fun p ↦ ?_
  rw [norm_mul]
  gcongr
  rw [Complex.norm_intCast]
  exact_mod_cast hw p

/-- `Σ_{j∈ℤ, 0≤j≤2m} f(j) = Σ_{j<2m+1} f(j)`. -/
lemma n77_al3_tsum_window (f : ℤ → ℂ) (m : ℕ) :
    ∑' j : ℤ, (if 0 ≤ j ∧ j ≤ 2 * (m : ℤ) then f j else 0) =
      ∑ j ∈ range (2 * m + 1), f j := by
  rw [tsum_eq_sum (s := (range (2 * m + 1)).map Nat.castEmbedding)]
  · rw [sum_map]
    refine sum_congr rfl fun j hj ↦ ?_
    simp only [mem_range] at hj
    simp only [Nat.castEmbedding_apply]
    rw [ite_eq_left ⟨by positivity, by omega⟩]
  · intro b hb
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    apply hb
    simp only [mem_map, mem_range, Nat.castEmbedding_apply]
    exact ⟨b.toNat, by omega, by omega⟩

/-- `D(q) = Σ_{ℤ²} c(n, j)·g(n, j)` with the cone coefficients. -/
lemma n77_al3_D_cone {q : ℂ} (hq : ‖q‖ < 1) :
    n77_al3_D q = ∑' p : ℤ × ℤ, (n77_al3_cc p.1 p.2 : ℂ) * n77_al3_g q p := by
  have hs := n77_al3_summable_mul hq (fun p ↦ n77_al3_cc p.1 p.2)
    (fun p ↦ by unfold n77_al3_cc; split_ifs <;> simp)
  rw [hs.tsum_prod' (fun n ↦ hs.prod_factor n)]
  set row : ℤ → ℂ := fun n ↦ ∑' j : ℤ, (n77_al3_cc n j : ℂ) * n77_al3_g q (n, j) with hrow
  have hrs : Summable row := hs.prod
  have hpos : ∀ m : ℕ, row m = (-1) ^ m * q ^ (3 * m ^ 2 + 2 * m) * n77_al3_S q m := by
    intro m
    have : ∀ j : ℤ, (n77_al3_cc m j : ℂ) * n77_al3_g q (m, j) =
        if 0 ≤ j ∧ j ≤ 2 * (m : ℤ) then n77_al3_g q (m, j) else 0 := by
      intro j
      unfold n77_al3_cc
      by_cases h : 0 ≤ j ∧ j ≤ 2 * (m : ℤ)
      · rw [ite_eq_left ⟨by positivity, h.1, h.2⟩, ite_eq_left h]; simp
      · rw [ite_eq_right (by tauto), ite_eq_right (by omega), ite_eq_right h]; simp
    simp only [hrow, this, n77_al3_tsum_window, n77_al3_S, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp [n77_al3_g, n77_al3_P_nat, n77_al3_T_nat]
  have hneg : ∀ m : ℕ, row (-((m : ℤ) + 1)) =
      (-1) ^ m * q ^ (3 * m ^ 2 + 2 * m) * q ^ (2 * m + 1) * n77_al3_S q m := by
    intro m
    have : ∀ j : ℤ, (n77_al3_cc (-((m : ℤ) + 1)) j : ℂ) * n77_al3_g q (-((m : ℤ) + 1), j) =
        if 0 ≤ j ∧ j ≤ 2 * (m : ℤ) then -n77_al3_g q (-((m : ℤ) + 1), j) else 0 := by
      intro j
      unfold n77_al3_cc
      by_cases h : 0 ≤ j ∧ j ≤ 2 * (m : ℤ)
      · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, h.1, by omega⟩, ite_eq_left h]; simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h]; simp
    simp only [hrow, this, n77_al3_tsum_window, n77_al3_S, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [n77_al3_g, n77_al3_P_neg, n77_al3_T_nat, n77_al3_neg_one_zpow_neg]
    ring
  have h1 : Summable fun m : ℕ ↦ row m := hrs.comp_injective Nat.cast_injective
  have h2 : Summable fun m : ℕ ↦ row (-((m : ℤ) + 1)) :=
    hrs.comp_injective (fun a b h ↦ by simpa using h)
  rw [tsum_of_nat_of_neg_add_one h1 h2, ← h1.tsum_add h2]
  unfold n77_al3_D
  refine tsum_congr fun m ↦ ?_
  rw [hpos, hneg]
  ring

/-- The reflection `j ↦ −1 − j` (that is `J ↦ −J`). -/
def n77_al3_refl : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1, -1 - p.2)
  invFun p := (p.1, -1 - p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

lemma n77_al3_tsum_refl {q : ℂ} (w : ℤ × ℤ → ℤ) :
    ∑' p : ℤ × ℤ, (w p : ℂ) * n77_al3_g q p =
      ∑' p : ℤ × ℤ, (w (p.1, -1 - p.2) : ℂ) * n77_al3_g q p := by
  rw [← n77_al3_refl.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp [n77_al3_refl, n77_al3_g_refl]

/-- **Theorem 345 (ii)** (v294): `D(q) = ½·Σ_{(n,j)∈ℤ²} sg(12n + 1 − 6j)(−1)ⁿq^{3n²+2n+j(j+1)/2}`.

Scope: `q ∈ ℂ`, `|q| < 1`; the sum of the text over `N ≡ 2 (mod 6)`, `J` odd is written over
`(n, j) ∈ ℤ²` with `N = 6n + 2`, `J = 2j + 1` (then `sg(2N − 3J) = sg(12n + 1 − 6j)`,
`(−1)^{(N−2)/6} = (−1)ⁿ`, `(2N² + 3J² − 11)/24 = 3n² + 2n + j(j + 1)/2`); the remark on the
cancellation in pairs is the proof, not a separate statement.
[formalises: v294 Theorem 345 (ii)] -/
theorem n77_al3_theorem345_ii {q : ℂ} (hq : ‖q‖ < 1) :
    n77_al3_D q = 1 / 2 * ∑' p : ℤ × ℤ, (n77_al3_sg p.1 p.2 : ℂ) * n77_al3_g q p := by
  have hb : ∀ w : ℤ × ℤ → ℤ, (∀ p, |w p| ≤ 1) → ∀ p, |w p| ≤ 2 := fun w h p ↦ (h p).trans
    (by norm_num)
  have hsg : ∀ p : ℤ × ℤ, |n77_al3_sg p.1 p.2| ≤ 1 := fun p ↦ by
    unfold n77_al3_sg; split_ifs <;> simp
  have hcc : ∀ p : ℤ × ℤ, |n77_al3_cc p.1 p.2| ≤ 1 := fun p ↦ by
    unfold n77_al3_cc; split_ifs <;> simp
  have hsgr : ∀ p : ℤ × ℤ, |n77_al3_sg p.1 (-1 - p.2)| ≤ 1 := fun p ↦ hsg (p.1, -1 - p.2)
  have hccr : ∀ p : ℤ × ℤ, |n77_al3_cc p.1 (-1 - p.2)| ≤ 1 := fun p ↦ hcc (p.1, -1 - p.2)
  have s1 := n77_al3_summable_mul hq _ (hb _ hsg)
  have s2 := n77_al3_summable_mul hq _ (hb _ hsgr)
  have s3 := n77_al3_summable_mul hq _ (hb _ hcc)
  have s4 := n77_al3_summable_mul hq _ (hb _ hccr)
  have e1 := n77_al3_tsum_refl (q := q) (fun p ↦ n77_al3_sg p.1 p.2)
  have e2 := n77_al3_tsum_refl (q := q) (fun p ↦ n77_al3_cc p.1 p.2)
  simp only at e1 e2
  have key : ∑' p : ℤ × ℤ, ((n77_al3_sg p.1 p.2 : ℂ) * n77_al3_g q p +
      (n77_al3_sg p.1 (-1 - p.2) : ℂ) * n77_al3_g q p) =
      2 * ∑' p : ℤ × ℤ, ((n77_al3_cc p.1 p.2 : ℂ) * n77_al3_g q p +
      (n77_al3_cc p.1 (-1 - p.2) : ℂ) * n77_al3_g q p) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    have := n77_al3_sg_cc p.1 p.2
    have hc : ((n77_al3_sg p.1 p.2 + n77_al3_sg p.1 (-1 - p.2) : ℤ) : ℂ) =
        ((2 * (n77_al3_cc p.1 p.2 + n77_al3_cc p.1 (-1 - p.2)) : ℤ) : ℂ) := by rw [this]
    push_cast at hc
    linear_combination n77_al3_g q p * hc
  rw [s1.tsum_add s2, s3.tsum_add s4, ← e1, ← e2, ← n77_al3_D_cone hq] at key
  linear_combination -key / 4

/-- **Theorem 345** (v294), both parts.

Scope: `q ∈ ℂ`, `|q| < 1`; (ii) over `(n, j) ∈ ℤ²` with `N = 6n + 2`, `J = 2j + 1`.
[formalises: v294 Theorem 345] -/
theorem n77_al3_theorem345 {q : ℂ} (hq : ‖q‖ < 1) :
    (q ^ 2; q ^ 2)_∞ * n77_al3_L q = n77_al3_D q ∧
      n77_al3_D q = 1 / 2 * ∑' p : ℤ × ℤ, (n77_al3_sg p.1 p.2 : ℂ) * n77_al3_g q p :=
  ⟨n77_al3_theorem345_i hq, n77_al3_theorem345_ii hq⟩

end MockTheta.N77
