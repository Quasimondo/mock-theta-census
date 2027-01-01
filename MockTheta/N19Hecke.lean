module

public import MockTheta.N19HeckeBailey
public import MockTheta.N6C101
import Mathlib.Tactic

/-!
# Andrews' Hecke-type double sums for the fifth-order mock theta functions `f₀`, `f₁`, `F₀`, `F₁`

G. E. Andrews, *The fifth and seventh order mock theta functions*, Trans. AMS 293 (1986).
For `q ∈ ℂ`, `0 < |q| < 1`, with the series of `MockTheta.N6C101`:

* `n19_hecke_f0`: `(q; q)_∞ f₀(q) = Σ_{n≥0} Σ_{|j|≤n} (−1)ʲq^{n(5n+1)/2−j²}(1 − q^{4n+2})`;
* `n19_hecke_f1`: `(q; q)_∞ f₁(q) = Σ_{n≥0} Σ_{|j|≤n} (−1)ʲq^{n(5n+3)/2−j²}(1 − q^{2n+1})`;
* `n19_hecke_F0`:
  `(q²; q²)_∞ F₀(q) = Σ_{n≥0} (−1)ⁿq^{5n²+2n}(1 + q^{6n+3}) Σ_{m=0}^{2n} q^{−m(m+1)/2}`;
* `n19_hecke_F1`:
  `(q²; q²)_∞ F₁(q) = Σ_{n≥0} (−1)ⁿq^{5n²+4n}(1 + q^{2n+1}) Σ_{m=0}^{2n} q^{−m(m+1)/2}`;
* `n19_hecke_f0_summable`, …, `n19_hecke_F1_summable`: the double sums converge absolutely.

Proof by Bailey pairs (tools in `MockTheta.N19HeckeBailey`, `MockTheta.LovejoyPairs`), with
`S_n = Σ_{|j|≤n} (−1)ʲq^{−j²}`, `T_n = Σ_{m≤2n} q^{−m(m+1)/2}`:

* `f`: the unit pair with `ρ₁ = −1`, `ρ₂ → 0` gives `(2(−1)ⁿ, (−1)ⁿ/(q²; q²)_n)` relative to `1`
  (`n19_hk_pairA_f`); Lovejoy's lattice step gives `α_n = q^{n²}(1 − q^{2n+1})S_n/(1 − q)`
  relative to `q` (`n19_hk_pairB_f`); Bailey's lemma with `ρ₁ → ∞`, `ρ₂ = −q` gives
  `α_n = q^{n(3n+1)/2}(1 − q^{2n+1})S_n/(1 − q)`, `β_n = 1/(−q; q)_n` relative to `q`
  (`n19_hk_pair_f1`), and `aab` the pair with the same `β` relative to `1` (`n19_hk_pair_f0`).
* `F` (base `q²`): the unit pair with `ρ₁ = q`, `ρ₂ → 0` gives `(qⁿ + q⁻ⁿ, q⁻ⁿ/(q; q)_{2n})`
  relative to `1` (`n19_hk_pairA_F`); the lattice step gives
  `α_n = q^{2n²}(1 − q^{4n+2})T_n/(1 − q²)` relative to `q²` (`n19_hk_pairB_F`); Bailey's lemma with
  `ρ₁ → ∞`, `ρ₂ = q` gives `β_n = 1/(q³; q²)_n` relative to `q²` (`n19_hk_pair_F1`); the second
  lattice step `n19_hk_aab2` (`β_n ↦ q^{2n}β_n`, relative to `1`) followed by Bailey's lemma with
  `ρ₁ → ∞`, `ρ₂ = q` gives `β_n = 1/(q; q²)_n` relative to `1` (`n19_hk_pair_F0`).

The identities are then the weak Bailey lemma `n19_hk_weak_bailey`.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

namespace MockTheta.N19

open MockTheta.Lovejoy QSeries.Analytic MockTheta.N6

variable {q : ℂ}

/-! ### Generalities -/

lemma n19_hk_gen (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : Gen q :=
  ⟨hq0, fun j hj h ↦ by
    have h1 : ‖q ^ j‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [h, norm_one] at h1; exact lt_irrefl _ h1⟩

lemma n19_hk_poch_ne (hq : ‖q‖ ≤ 1) {x : ℂ} (hx : ‖x‖ < 1) (k : ℕ) : (x; q)_k ≠ 0 := by
  rw [qPochhammer, prod_ne_zero_iff]
  intro i _ h0
  have h1 : x * q ^ i = 1 := by linear_combination -h0
  have h2 : ‖x * q ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖x‖ * ‖q‖ ^ i ≤ ‖x‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq
      _ < 1 := by rwa [mul_one]
  rw [h1, norm_one] at h2; exact lt_irrefl _ h2

lemma n19_hk_pair_congr {a q : ℂ} {α α' β β' : ℕ → ℂ} (h : Bailey.IsBaileyPair a q α β)
    (hα : ∀ n, α' n = α n) (hβ : ∀ n, β' n = β n) : Bailey.IsBaileyPair a q α' β' := by
  rw [funext hα, funext hβ]; exact h

lemma n19_hk_two_choose (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [choose_two_succ']; nlinarith

/-! ### The Bailey pairs for `f₀`, `f₁` -/

/-- `S_n = Σ_{|j|≤n} (−1)ʲq^{−j²}`. -/
noncomputable def n19_hk_S (q : ℂ) (n : ℕ) : ℂ := ∑ j ∈ Icc (-(n : ℤ)) n, (-1) ^ j * q ^ (-j ^ 2)

/-- `(2(−1)ⁿ, (−1)ⁿ/(q²; q²)_n)` relative to `1`. -/
lemma n19_hk_pairA_f (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Bailey.IsBaileyPair 1 q (fun n ↦ if n = 0 then 1 else 2 * (-1) ^ n)
      (fun n ↦ (-1) ^ n / ((-q; q)_n * (q; q)_n)) := by
  have hg := n19_hk_gen hq0 hq
  have hnq : ∀ k, (-q; q)_k ≠ 0 := n19_hk_poch_ne hq.le (by rwa [norm_neg])
  refine n19_hk_pair_congr (n19_hk_unit_zero (ρ := -1) (c := -q) hq0 (by norm_num) (by ring)
    hg.poch_q hnq) (fun n ↦ ?_) (fun n ↦ ?_)
  · rcases n with _ | m
    · simp
    · have h1 : (-1; q)_(m + 1) = 2 * (-q; q)_m := by
        rw [qPochhammer_succ, neg_one_mul]; norm_num
      have h2 : (-q; q)_(m + 1) = (-q; q)_m * (1 + q ^ (m + 1)) := by
        rw [qPochhammer_succ']; ring
      have h3 := hnq m
      have h4 := hnq (m + 1)
      rw [h2] at h4
      have h5 : (1 : ℂ) + q ^ (m + 1) ≠ 0 := right_ne_zero_of_mul h4
      simp only [Nat.add_one_ne_zero, ↓reduceIte, h1, h2]
      rcases neg_one_pow_eq_or ℂ (m + 1) with h | h <;> rw [h] <;> field_simp
  · have h3 := hnq n
    have h4 := hg.poch_q n
    rcases neg_one_pow_eq_or ℂ n with h | h <;> rw [h] <;> field_simp

lemma n19_hk_S_eq (n : ℕ) :
    ∑ j ∈ range (n + 1), (if j = 0 then 1 else 2 * (-1) ^ j) / q ^ j ^ 2 = n19_hk_S q n := by
  rw [n19_hk_S, ← sum_αsym_Icc]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases j with _ | m
  · simp [αsym]
  · have e1 : ((-1 : ℂ)) ^ (-((m + 1 : ℕ) : ℤ)) = (-1) ^ (m + 1) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
    have e2 : q ^ (-((m + 1 : ℕ) : ℤ) ^ 2) = (q ^ (m + 1) ^ 2)⁻¹ := by
      rw [zpow_neg, ← zpow_natCast]; norm_cast
    simp only [αsym, Nat.add_one_ne_zero, ↓reduceIte, neg_sq, e1, e2, zpow_natCast]
    ring

/-- The lattice step: relative to `q`. -/
lemma n19_hk_pairB_f (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Bailey.IsBaileyPair q q
      (fun n ↦ q ^ n ^ 2 * (1 - q ^ (2 * n + 1)) / (1 - q) * n19_hk_S q n)
      (fun n ↦ (-1) ^ n / ((-q; q)_n * (q; q)_n)) :=
  n19_hk_pair_congr (lattice (n19_hk_gen hq0 hq) _ _ (n19_hk_pairA_f hq0 hq))
    (fun n ↦ by rw [n19_hk_S_eq]) (fun _ ↦ rfl)

/-- The pair of `f₁`: `β_n = 1/(−q; q)_n` relative to `q`. -/
lemma n19_hk_pair_f1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Bailey.IsBaileyPair q q
      (fun n ↦ q ^ (n.choose 2 + n + n ^ 2) * (1 - q ^ (2 * n + 1)) / (1 - q) * n19_hk_S q n)
      (fun n ↦ 1 / (-q; q)_n) := by
  have hg := n19_hk_gen hq0 hq
  have hnq : ∀ k, (-q; q)_k ≠ 0 := n19_hk_poch_ne hq.le (by rwa [norm_neg])
  refine n19_hk_pair_congr (n19_hk_step_inf (ρ := -q) (c := -q) hq0 (neg_ne_zero.mpr hq0) (by ring)
    hg.poch_q hg.poch_qq hnq _ _ (n19_hk_pairB_f hq0 hq)) (fun n ↦ ?_) (fun n ↦ ?_)
  · have h3 := hnq n
    rw [neg_pow q n, pow_add, pow_add]
    rcases neg_one_pow_eq_or ℂ n with h | h <;> rw [h] <;> field_simp
  · have hb := n19_hk_qbin hg.poch_q n
    calc 1 / (-q; q)_n = 1 / (-q; q)_n * ∑ j ∈ range (n + 1), (-1) ^ j * q ^ j.choose 2 * q ^ j /
          ((q; q)_(n - j) * (q; q)_j) := by rw [hb, mul_one]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        have h3 := hnq n
        have h4 := hnq j
        have h5 := hg.poch_q j
        have h6 := hg.poch_q (n - j)
        rw [neg_pow q j]
        rcases neg_one_pow_eq_or ℂ j with h | h <;> rw [h] <;> field_simp

/-- The pair of `f₀`: `β_n = 1/(−q; q)_n` relative to `1`. -/
lemma n19_hk_pair_f0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Bailey.IsBaileyPair 1 q (aabα q fun n ↦ q ^ (n.choose 2 + n + n ^ 2) *
      (1 - q ^ (2 * n + 1)) / (1 - q) * n19_hk_S q n) (fun n ↦ 1 / (-q; q)_n) :=
  aab (n19_hk_gen hq0 hq) _ _ (n19_hk_pair_f1 hq0 hq)

/-! ### Summability -/

lemma n19_hk_norm_zpow_le (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {e : ℤ} {n : ℕ} (he : (n : ℤ) ≤ e) :
    ‖q ^ e‖ ≤ ‖q‖ ^ n := by
  rw [norm_zpow, ← zpow_natCast]
  exact zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr hq0) hq.le he

lemma n19_hk_norm_one_sub_le (hq : ‖q‖ < 1) (k : ℕ) : ‖1 - q ^ k‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_pow]
  linarith [pow_le_one₀ (n := k) (norm_nonneg q) hq.le]

lemma n19_hk_norm_one_add_le (hq : ‖q‖ < 1) (k : ℕ) : ‖1 + q ^ k‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_pow]
  linarith [pow_le_one₀ (n := k) (norm_nonneg q) hq.le]

lemma n19_hk_norm_pow_le (hq : ‖q‖ < 1) (k : ℕ) : ‖q ^ k‖ ≤ 2 := by
  rw [norm_pow]
  linarith [pow_le_one₀ (n := k) (norm_nonneg q) hq.le]

lemma n19_hk_poch_lower (hq : ‖q‖ < 1) {x : ℂ} (hx : ‖x‖ ≤ ‖q‖) (k : ℕ) :
    qPochhammerInf ‖q‖ ‖q‖ ≤ ‖(x; q)_k‖ :=
  (qPochhammerInf_le_qPochhammer_real (norm_nonneg q) hq k).trans
    (norm_qPochhammer_ge_of_norm_le hq hx k)

lemma n19_hk_summable_card (hq : ‖q‖ < 1) {ι : Type*} (s : ℕ → Finset ι) (f : ℕ → ι → ℝ)
    (hs : ∀ n, (s n).card = 2 * n + 1) (h0 : ∀ n i, 0 ≤ f n i)
    (hf : ∀ n, ∀ i ∈ s n, f n i ≤ 2 * ‖q‖ ^ n) : Summable fun n ↦ ∑ i ∈ s n, f n i := by
  have hx : ‖(‖q‖ : ℝ)‖ < 1 := by rwa [norm_norm]
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hx
  have h2 := summable_geometric_of_lt_one (norm_nonneg q) hq
  have h3 : Summable fun n : ℕ ↦ (2 * (n : ℝ) + 1) * (2 * ‖q‖ ^ n) :=
    ((h1.mul_left 4).add (h2.mul_left 2)).congr fun n ↦ by ring
  refine Summable.of_nonneg_of_le (fun n ↦ sum_nonneg fun i _ ↦ h0 n i) (fun n ↦ ?_) h3
  calc ∑ i ∈ s n, f n i ≤ (s n).card • (2 * ‖q‖ ^ n) := sum_le_card_nsmul _ _ _ (hf n)
    _ = _ := by rw [hs, nsmul_eq_mul]; push_cast; ring

lemma n19_hk_summable_S (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (E : ℕ → ℤ)
    (hE : ∀ n : ℕ, (n : ℤ) + n ^ 2 ≤ E n) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 2) :
    Summable fun n : ℕ ↦ ∑ j ∈ Icc (-(n : ℤ)) n, ‖(-1) ^ j * q ^ (E n - j ^ 2) * w n‖ := by
  refine n19_hk_summable_card hq _ _ (fun n ↦ ?_) (fun n i ↦ norm_nonneg _) (fun n j hj ↦ ?_)
  · rw [Int.card_Icc]; omega
  · rw [mem_Icc] at hj
    have hj2 : j ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith [hj.1, hj.2]
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, mul_comm]
    exact mul_le_mul (hw n) (n19_hk_norm_zpow_le hq0 hq (by have := hE n; linarith))
      (norm_nonneg _) (by norm_num)

lemma n19_hk_summable_beta {a : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ ≤ 1) {b : ℕ → ℂ} {C : ℝ}
    (hb : ∀ j, ‖b j‖ ≤ C) : Summable fun j ↦ ‖a ^ j * q ^ j ^ 2 * b j‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  refine Summable.of_nonneg_of_le (fun j ↦ norm_nonneg _) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right C)
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have h1 : ‖a‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg a) ha
  have h2 : ‖q‖ ^ j ^ 2 ≤ ‖q‖ ^ j :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_self_pow two_ne_zero j)
  calc ‖a‖ ^ j * ‖q‖ ^ j ^ 2 * ‖b j‖ ≤ 1 * ‖q‖ ^ j * C := by gcongr; exact hb j
    _ = ‖q‖ ^ j * C := by ring

/-! ### The identities for `f₁`, `f₀` -/

lemma n19_hk_term (hq0 : q ≠ 0) (e : ℕ) (w : ℂ) (n : ℕ) :
    q ^ e * w * n19_hk_S q n = ∑ j ∈ Icc (-(n : ℤ)) n, (-1) ^ j * q ^ ((e : ℤ) - j ^ 2) * w := by
  rw [n19_hk_S, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [zpow_sub₀ hq0, zpow_natCast, zpow_neg]
  ring

lemma n19_hk_e0 (n : ℕ) :
    (n : ℤ) * (5 * n + 1) / 2 = ((n.choose 2 + n + 2 * n ^ 2 : ℕ) : ℤ) := by
  have h := n19_hk_two_choose n
  refine Int.ediv_eq_of_eq_mul_right two_ne_zero ?_
  zify at h
  push_cast
  linear_combination -h

lemma n19_hk_e1 (n : ℕ) :
    (n : ℤ) * (5 * n + 3) / 2 = ((n.choose 2 + 2 * n + 2 * n ^ 2 : ℕ) : ℤ) := by
  have h := n19_hk_two_choose n
  refine Int.ediv_eq_of_eq_mul_right two_ne_zero ?_
  zify at h
  push_cast
  linear_combination -h

/-- Absolute convergence of the double sum of `n19_hecke_f1`. -/
theorem n19_hecke_f1_summable (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ∑ j ∈ Icc (-(n : ℤ)) n,
      ‖(-1) ^ j * q ^ ((n : ℤ) * (5 * n + 3) / 2 - j ^ 2) * (1 - q ^ (2 * n + 1))‖ :=
  n19_hk_summable_S hq0 hq _ (fun n ↦ by
    rw [n19_hk_e1]; norm_cast; nlinarith [Nat.zero_le (n.choose 2), Nat.zero_le (n ^ 2)])
    _ (fun n ↦ n19_hk_norm_one_sub_le hq _)

/-- **Andrews' Hecke-type identity for `f₁`**:
`(q; q)_∞ f₁(q) = Σ_{n≥0} Σ_{|j|≤n} (−1)ʲq^{n(5n+3)/2−j²}(1 − q^{2n+1})`. -/
theorem n19_hecke_f1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    qPochhammerInf q q * n6_c101_f1 q = ∑' n : ℕ, ∑ j ∈ Icc (-(n : ℤ)) n,
      (-1) ^ j * q ^ ((n : ℤ) * (5 * n + 3) / 2 - j ^ 2) * (1 - q ^ (2 * n + 1)) := by
  have hg := n19_hk_gen hq0 hq
  have hq1 : (1 : ℂ) - q ≠ 0 := sub_ne_zero.mpr (by simpa using (hg.2 1 le_rfl).symm)
  set H : ℕ → ℂ := fun n ↦ ∑ j ∈ Icc (-(n : ℤ)) n,
      (-1) ^ j * q ^ ((n : ℤ) * (5 * n + 3) / 2 - j ^ 2) * (1 - q ^ (2 * n + 1)) with hH
  have hterm : ∀ r : ℕ, q ^ r * q ^ r ^ 2 * (q ^ (r.choose 2 + r + r ^ 2) *
      (1 - q ^ (2 * r + 1)) / (1 - q) * n19_hk_S q r) = (1 - q)⁻¹ * H r := fun r ↦ by
    simp only [hH]
    rw [n19_hk_e1, ← n19_hk_term hq0]
    field_simp
    ring
  have hα : Summable fun r : ℕ ↦ ‖q ^ r * q ^ r ^ 2 * (q ^ (r.choose 2 + r + r ^ 2) *
      (1 - q ^ (2 * r + 1)) / (1 - q) * n19_hk_S q r)‖ := by
    simp only [hterm]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      ((n19_hecke_f1_summable hq0 hq).mul_left ‖(1 - q)⁻¹‖)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
  have hβ : Summable fun j : ℕ ↦ ‖q ^ j * q ^ j ^ 2 * (1 / (-q; q)_j)‖ :=
    n19_hk_summable_beta hq hq.le (C := 1 / qPochhammerInf ‖q‖ ‖q‖) fun j ↦ by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le (qPochhammerInf_norm_pos hq)
        (n19_hk_poch_lower hq (by rw [norm_neg]) j)
  have hw := n19_hk_weak_bailey hq hq.le _ _ (n19_hk_pair_f1 hq0 hq) hα hβ
  simp only [hterm] at hw
  rw [tsum_mul_left] at hw
  have hf : n6_c101_f1 q = ∑' j : ℕ, q ^ j * q ^ j ^ 2 * (1 / (-q; q)_j) := by
    rw [n6_c101_f1]; exact tsum_congr fun j ↦ by rw [pow_add]; ring
  rw [qPochhammerInf_eq_one_sub_mul q hq, hf, mul_assoc, hw]
  exact mul_inv_cancel_left₀ hq1 _

/-- Absolute convergence of the double sum of `n19_hecke_f0`. -/
theorem n19_hecke_f0_summable (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ∑ j ∈ Icc (-(n : ℤ)) n,
      ‖(-1) ^ j * q ^ ((n : ℤ) * (5 * n + 1) / 2 - j ^ 2) * (1 - q ^ (4 * n + 2))‖ :=
  n19_hk_summable_S hq0 hq _ (fun n ↦ by
    rw [n19_hk_e0]; norm_cast; nlinarith [Nat.zero_le (n.choose 2), Nat.zero_le (n ^ 2)])
    _ (fun n ↦ n19_hk_norm_one_sub_le hq _)

/-- **Andrews' Hecke-type identity for `f₀`**:
`(q; q)_∞ f₀(q) = Σ_{n≥0} Σ_{|j|≤n} (−1)ʲq^{n(5n+1)/2−j²}(1 − q^{4n+2})`. -/
theorem n19_hecke_f0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    qPochhammerInf q q * n6_c101_f0 q = ∑' n : ℕ, ∑ j ∈ Icc (-(n : ℤ)) n,
      (-1) ^ j * q ^ ((n : ℤ) * (5 * n + 1) / 2 - j ^ 2) * (1 - q ^ (4 * n + 2)) := by
  have hg := n19_hk_gen hq0 hq
  have hq1 : (1 : ℂ) - q ≠ 0 := sub_ne_zero.mpr (by simpa using (hg.2 1 le_rfl).symm)
  have hne : ∀ j : ℕ, (1 : ℂ) - q ^ (j + 1) ≠ 0 := fun j ↦
    sub_ne_zero.mpr (hg.2 _ (by omega)).symm
  set G : ℕ → ℂ := fun n ↦ q ^ (n.choose 2 + n + 2 * n ^ 2) * 1 * n19_hk_S q n with hG
  set K : ℕ → ℂ := fun n ↦ q ^ (n.choose 2 + n + 2 * n ^ 2) * q ^ (4 * n + 2) * n19_hk_S q n with hK
  set K' : ℕ → ℂ := fun n ↦ if n = 0 then 0 else K (n - 1) with hK'
  have hEn : ∀ n : ℕ, (n : ℤ) + n ^ 2 ≤ ((n.choose 2 + n + 2 * n ^ 2 : ℕ) : ℤ) := fun n ↦ by
    norm_cast; nlinarith [Nat.zero_le (n.choose 2), Nat.zero_le (n ^ 2)]
  have hGs : Summable G := by
    refine Summable.of_norm_bounded (n19_hk_summable_S hq0 hq _ hEn (fun _ ↦ 1)
      (fun _ ↦ by rw [norm_one]; norm_num)) fun n ↦ ?_
    simp only [hG]
    rw [n19_hk_term hq0]
    exact norm_sum_le _ _
  have hKs : Summable K := by
    refine Summable.of_norm_bounded (n19_hk_summable_S hq0 hq _ hEn (fun n ↦ q ^ (4 * n + 2))
      (fun n ↦ n19_hk_norm_pow_le hq _)) fun n ↦ ?_
    simp only [hK]
    rw [n19_hk_term hq0]
    exact norm_sum_le _ _
  have hK's : Summable K' := (summable_nat_add_iff 1).mp (by simpa [hK'] using hKs)
  have hterm : ∀ r : ℕ, 1 ^ r * q ^ r ^ 2 * aabα q (fun n ↦ q ^ (n.choose 2 + n + n ^ 2) *
      (1 - q ^ (2 * n + 1)) / (1 - q) * n19_hk_S q n) r = G r - K' r := fun r ↦ by
    rcases r with _ | m
    · simp only [aabα, hG, hK']
      simp
      field_simp
    · have h1 := hne (2 * m)
      have h2 := hne (2 * m + 2)
      simp only [aabα, hG, hK', hK, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by ring, choose_two_succ']
      field_simp
      ring
  have hα : Summable fun r : ℕ ↦ ‖1 ^ r * q ^ r ^ 2 * aabα q (fun n ↦
      q ^ (n.choose 2 + n + n ^ 2) * (1 - q ^ (2 * n + 1)) / (1 - q) * n19_hk_S q n) r‖ := by
    simp only [hterm]
    exact (hGs.sub hK's).norm
  have hβ : Summable fun j : ℕ ↦ ‖(1 : ℂ) ^ j * q ^ j ^ 2 * (1 / (-q; q)_j)‖ :=
    n19_hk_summable_beta hq (by simp) (C := 1 / qPochhammerInf ‖q‖ ‖q‖) fun j ↦ by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le (qPochhammerInf_norm_pos hq)
        (n19_hk_poch_lower hq (by rw [norm_neg]) j)
  have hw := n19_hk_weak_bailey hq (by simp) _ _ (n19_hk_pair_f0 hq0 hq) hα hβ
  simp only [hterm] at hw
  have hK'K : ∑' n, K' n = ∑' n, K n := by
    rw [hK's.tsum_eq_zero_add]
    simp [hK']
  rw [hGs.tsum_sub hK's, hK'K, ← hGs.tsum_sub hKs] at hw
  have hf : n6_c101_f0 q = ∑' j : ℕ, 1 ^ j * q ^ j ^ 2 * (1 / (-q; q)_j) := by
    rw [n6_c101_f0]; exact tsum_congr fun j ↦ by ring
  rw [one_mul] at hw
  rw [hf, hw]
  refine tsum_congr fun n ↦ ?_
  simp only [hG, hK]
  rw [n19_hk_e0, ← n19_hk_term hq0]
  ring

/-! ### The Bailey pairs for `F₀`, `F₁` (base `q²`) -/

/-- `T_n = Σ_{m=0}^{2n} q^{−m(m+1)/2}`. -/
noncomputable def n19_hk_T (q : ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ range (2 * n + 1), q ^ (-((m : ℤ) * (m + 1) / 2))

lemma n19_hk_T_succ (n : ℕ) : n19_hk_T q (n + 1) = n19_hk_T q n +
    (q ^ (-(((n + 1) * (2 * n + 1) : ℕ) : ℤ)) + q ^ (-(((n + 1) * (2 * n + 3) : ℕ) : ℤ))) := by
  have e1 : ((2 * n + 1 : ℕ) : ℤ) * ((2 * n + 1 : ℕ) + 1) / 2 =
      (((n + 1) * (2 * n + 1) : ℕ) : ℤ) :=
    Int.ediv_eq_of_eq_mul_right two_ne_zero (by push_cast; ring)
  have e2 : ((2 * n + 1 + 1 : ℕ) : ℤ) * ((2 * n + 1 + 1 : ℕ) + 1) / 2 =
      (((n + 1) * (2 * n + 3) : ℕ) : ℤ) :=
    Int.ediv_eq_of_eq_mul_right two_ne_zero (by push_cast; ring)
  rw [n19_hk_T, n19_hk_T, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ,
    sum_range_succ, e1, e2, add_assoc]

/-- `(qⁿ + q⁻ⁿ, q⁻ⁿ/(q; q)_{2n})` relative to `1`, base `q²`. -/
lemma n19_hk_pairA_F (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Bailey.IsBaileyPair 1 (q ^ 2) (fun n ↦ if n = 0 then 1 else q ^ n + (q ^ n)⁻¹)
      (fun n ↦ 1 / (q ^ n * (q; q ^ 2)_n * (q ^ 2; q ^ 2)_n)) := by
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hQ := norm_sq_lt_one hq
  have hg := n19_hk_gen hQ0 hQ
  have hc : ∀ k, (q; q ^ 2)_k ≠ 0 := n19_hk_poch_ne hQ.le hq
  refine n19_hk_pair_congr (n19_hk_unit_zero (q := q ^ 2) (ρ := q) (c := q) hQ0 hq0 (by ring)
    hg.poch_q hc) (fun n ↦ ?_) (fun _ ↦ rfl)
  rcases n with _ | m
  · simp
  · have := hc (m + 1)
    have := pow_ne_zero (m + 1) hq0
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    field_simp
    ring

lemma n19_hk_T_eq (hq0 : q ≠ 0) (n : ℕ) :
    ∑ j ∈ range (n + 1), (if j = 0 then 1 else q ^ j + (q ^ j)⁻¹) / (q ^ 2) ^ j ^ 2 =
      n19_hk_T q n := by
  induction n with
  | zero => simp [n19_hk_T]
  | succ n ih =>
    rw [sum_range_succ, ih, n19_hk_T_succ]
    congr 1
    simp only [Nat.add_one_ne_zero, ↓reduceIte, zpow_neg, zpow_natCast]
    field_simp
    ring

/-- The lattice step: relative to `q²`. -/
lemma n19_hk_pairB_F (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Bailey.IsBaileyPair (q ^ 2) (q ^ 2)
      (fun n ↦ (q ^ 2) ^ n ^ 2 * (1 - (q ^ 2) ^ (2 * n + 1)) / (1 - q ^ 2) * n19_hk_T q n)
      (fun n ↦ 1 / (q ^ n * (q; q ^ 2)_n * (q ^ 2; q ^ 2)_n)) :=
  n19_hk_pair_congr (lattice (n19_hk_gen (pow_ne_zero 2 hq0) (norm_sq_lt_one hq)) _ _
    (n19_hk_pairA_F hq0 hq)) (fun n ↦ by rw [n19_hk_T_eq hq0]) (fun _ ↦ rfl)

lemma n19_hk_norm_cube_lt (hq : ‖q‖ < 1) : ‖q * q ^ 2‖ < 1 := by
  rw [norm_mul]
  have := norm_sq_lt_one hq
  nlinarith [norm_nonneg q, norm_nonneg (q ^ 2)]

/-- The pair of `F₁`: `β_n = 1/(q³; q²)_n` relative to `q²`. -/
lemma n19_hk_pair_F1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Bailey.IsBaileyPair (q ^ 2) (q ^ 2)
      (fun n ↦ (-1) ^ n * q ^ (3 * n ^ 2 + 2 * n) * (1 + q ^ (2 * n + 1)) / (1 + q) * n19_hk_T q n)
      (fun n ↦ 1 / (q * q ^ 2; q ^ 2)_n) := by
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hQ := norm_sq_lt_one hq
  have hg := n19_hk_gen hQ0 hQ
  have hgq := n19_hk_gen hq0 hq
  have hc : ∀ k, (q; q ^ 2)_k ≠ 0 := n19_hk_poch_ne hQ.le hq
  have hc3 : ∀ k, (q * q ^ 2; q ^ 2)_k ≠ 0 := n19_hk_poch_ne hQ.le (n19_hk_norm_cube_lt hq)
  refine n19_hk_pair_congr (n19_hk_step_inf (a := q ^ 2) (q := q ^ 2) (ρ := q) (c := q * q ^ 2)
    hQ0 hq0 (by ring) hg.poch_q hg.poch_qq hc3 _ _ (n19_hk_pairB_F hq0 hq))
    (fun n ↦ ?_) (fun n ↦ ?_)
  · have h1 : (q; q ^ 2)_n * (1 - q * (q ^ 2) ^ n) = (1 - q) * (q * q ^ 2; q ^ 2)_n := by
      rw [← qPochhammer_succ', qPochhammer_succ]
    have hC := n19_hk_two_choose n
    have h2 := hc3 n
    have h3 : (1 : ℂ) - q ≠ 0 := sub_ne_zero.mpr (by simpa using (hgq.2 1 le_rfl).symm)
    have h5 : (1 : ℂ) - q ^ 2 ≠ 0 := sub_ne_zero.mpr (hgq.2 2 (by norm_num)).symm
    have h4 : (1 : ℂ) + q ≠ 0 := fun h0 ↦ h5 (by linear_combination (1 - q) * h0)
    have h6 : (1 : ℂ) - q * (q ^ 2) ^ n ≠ 0 := by
      have := hc (n + 1)
      rw [qPochhammer_succ'] at this
      exact right_ne_zero_of_mul this
    have h7 : (q; q ^ 2)_n = (1 - q) * (q * q ^ 2; q ^ 2)_n / (1 - q * (q ^ 2) ^ n) := by
      rw [eq_div_iff h6, h1]
    rw [h7, ← hC]
    generalize (q * q ^ 2; q ^ 2)_n = P at h2 ⊢
    field_simp
    ring
  · have hb := n19_hk_qbin hg.poch_q n
    calc 1 / (q * q ^ 2; q ^ 2)_n = 1 / (q * q ^ 2; q ^ 2)_n * ∑ j ∈ range (n + 1),
          (-1) ^ j * (q ^ 2) ^ j.choose 2 * (q ^ 2) ^ j /
          ((q ^ 2; q ^ 2)_(n - j) * (q ^ 2; q ^ 2)_j) := by rw [hb, mul_one]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        have h3 := hc3 n
        have h4 := hc j
        have h5 := hg.poch_q j
        have h6 := hg.poch_q (n - j)
        have h7 := pow_ne_zero j hq0
        field_simp
        ring

/-- The pair of `F₀`: `β_n = 1/(q; q²)_n` relative to `1`. -/
lemma n19_hk_pair_F0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Bailey.IsBaileyPair 1 (q ^ 2)
      (fun n ↦ (-1) ^ n * q ^ n ^ 2 * n19_hk_aabα (q ^ 2) (fun n ↦ (q ^ 2) ^ n ^ 2 *
        (1 - (q ^ 2) ^ (2 * n + 1)) / (1 - q ^ 2) * n19_hk_T q n) n)
      (fun n ↦ 1 / (q; q ^ 2)_n) := by
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hQ := norm_sq_lt_one hq
  have hg := n19_hk_gen hQ0 hQ
  have hc : ∀ k, (q; q ^ 2)_k ≠ 0 := n19_hk_poch_ne hQ.le hq
  refine n19_hk_pair_congr (n19_hk_step_inf (a := 1) (q := q ^ 2) (ρ := q) (c := q) hQ0 hq0
    (by ring) hg.poch_q (one_mul_poch_ne hg) hc _ _ (n19_hk_aab2 hg _ _ (n19_hk_pairB_F hq0 hq)))
    (fun n ↦ ?_) (fun n ↦ ?_)
  · have hC := n19_hk_two_choose n
    have := hc n
    generalize n19_hk_aabα (q ^ 2) _ n = X
    rw [← hC]
    field_simp
    ring
  · have hb := n19_hk_qbin hg.poch_q n
    calc 1 / (q; q ^ 2)_n = 1 / (q; q ^ 2)_n * ∑ j ∈ range (n + 1),
          (-1) ^ j * (q ^ 2) ^ j.choose 2 * (q ^ 2) ^ j /
          ((q ^ 2; q ^ 2)_(n - j) * (q ^ 2; q ^ 2)_j) := by rw [hb, mul_one]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        have h3 := hc n
        have h4 := hc j
        have h5 := hg.poch_q j
        have h6 := hg.poch_q (n - j)
        have h7 := pow_ne_zero j hq0
        field_simp

/-! ### The identities for `F₁`, `F₀` -/

lemma n19_hk_tri (m : ℕ) : (m : ℤ) * (m + 1) / 2 * 2 = m * (m + 1) :=
  Int.ediv_mul_cancel (even_iff_two_dvd.mp (Int.even_mul_succ_self m))

lemma n19_hk_summable_T (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ → ℕ)
    (hN : ∀ n, 2 * n ^ 2 + 2 * n ≤ N n) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 2) :
    Summable fun n : ℕ ↦ ∑ m ∈ range (2 * n + 1),
      ‖(-1) ^ n * q ^ N n * w n * q ^ (-((m : ℤ) * (m + 1) / 2))‖ := by
  refine n19_hk_summable_card hq _ _ (fun n ↦ card_range _) (fun n i ↦ norm_nonneg _)
    (fun n m hm ↦ ?_)
  rw [mem_range] at hm
  have h1 := n19_hk_tri m
  have h0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have h2 : (m : ℤ) ≤ 2 * n := by omega
  have h3 : (m : ℤ) * (m + 1) / 2 ≤ 2 * n ^ 2 + n := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (add_nonneg (Int.natCast_nonneg (2 * n)) h0)]
  have h4 : ((2 * n ^ 2 + 2 * n : ℕ) : ℤ) ≤ N n := by exact_mod_cast hN n
  have e : (-1 : ℂ) ^ n * q ^ N n * w n * q ^ (-((m : ℤ) * (m + 1) / 2)) =
      (-1) ^ n * q ^ ((N n : ℤ) - (m : ℤ) * (m + 1) / 2) * w n := by
    rw [zpow_sub₀ hq0, zpow_natCast, zpow_neg]; ring
  rw [e, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_comm]
  exact mul_le_mul (hw n) (n19_hk_norm_zpow_le hq0 hq (by push_cast at h4; linarith))
    (norm_nonneg _) (by norm_num)

lemma n19_hk_norm_T_le (c w : ℂ) (n : ℕ) : ‖c * w * n19_hk_T q n‖ ≤
    ∑ m ∈ range (2 * n + 1), ‖c * w * q ^ (-((m : ℤ) * (m + 1) / 2))‖ := by
  rw [n19_hk_T, mul_sum]
  exact norm_sum_le _ _

/-- Absolute convergence of the double sum of `n19_hecke_F1`. -/
theorem n19_hecke_F1_summable (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ∑ m ∈ range (2 * n + 1),
      ‖(-1) ^ n * q ^ (5 * n ^ 2 + 4 * n) * (1 + q ^ (2 * n + 1)) *
        q ^ (-((m : ℤ) * (m + 1) / 2))‖ :=
  n19_hk_summable_T hq0 hq _ (fun n ↦ by nlinarith [Nat.zero_le (n ^ 2)]) _
    (fun n ↦ n19_hk_norm_one_add_le hq _)

/-- **Andrews' Hecke-type identity for `F₁`**:
`(q²; q²)_∞ F₁(q) = Σ_{n≥0} (−1)ⁿq^{5n²+4n}(1 + q^{2n+1}) Σ_{m=0}^{2n} q^{−m(m+1)/2}`. -/
theorem n19_hecke_F1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 2) (q ^ 2) * n6_c101_F1 q =
      ∑' n : ℕ, (-1) ^ n * q ^ (5 * n ^ 2 + 4 * n) * (1 + q ^ (2 * n + 1)) *
        ∑ m ∈ range (2 * n + 1), q ^ (-((m : ℤ) * (m + 1) / 2)) := by
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hQ := norm_sq_lt_one hq
  have hgq := n19_hk_gen hq0 hq
  have hc3 : ∀ k, (q * q ^ 2; q ^ 2)_k ≠ 0 := n19_hk_poch_ne hQ.le (n19_hk_norm_cube_lt hq)
  have h3 : (1 : ℂ) - q ≠ 0 := sub_ne_zero.mpr (by simpa using (hgq.2 1 le_rfl).symm)
  have h5 : (1 : ℂ) - q ^ 2 ≠ 0 := sub_ne_zero.mpr (hgq.2 2 (by norm_num)).symm
  have h4 : (1 : ℂ) + q ≠ 0 := fun h0 ↦ h5 (by linear_combination (1 - q) * h0)
  have hterm : ∀ r : ℕ, (q ^ 2) ^ r * (q ^ 2) ^ r ^ 2 * ((-1) ^ r * q ^ (3 * r ^ 2 + 2 * r) *
      (1 + q ^ (2 * r + 1)) / (1 + q) * n19_hk_T q r) =
      (1 + q)⁻¹ * ((-1) ^ r * q ^ (5 * r ^ 2 + 4 * r) * (1 + q ^ (2 * r + 1)) * n19_hk_T q r) :=
    fun r ↦ by field_simp; ring
  have hα : Summable fun r : ℕ ↦ ‖(q ^ 2) ^ r * (q ^ 2) ^ r ^ 2 * ((-1) ^ r *
      q ^ (3 * r ^ 2 + 2 * r) * (1 + q ^ (2 * r + 1)) / (1 + q) * n19_hk_T q r)‖ := by
    simp only [hterm]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      ((n19_hecke_F1_summable hq0 hq).mul_left ‖(1 + q)⁻¹‖)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (n19_hk_norm_T_le _ _ _) (norm_nonneg _)
  have hβ : Summable fun j : ℕ ↦ ‖(q ^ 2) ^ j * (q ^ 2) ^ j ^ 2 * (1 / (q * q ^ 2; q ^ 2)_j)‖ :=
    n19_hk_summable_beta hQ hQ.le (C := 1 / qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖) fun j ↦ by
      rw [norm_div, norm_one]
      refine one_div_le_one_div_of_le (qPochhammerInf_norm_pos hQ) (n19_hk_poch_lower hQ ?_ j)
      rw [norm_mul]
      nlinarith [norm_nonneg q, norm_nonneg (q ^ 2)]
  have hw := n19_hk_weak_bailey hQ hQ.le _ _ (n19_hk_pair_F1 hq0 hq) hα hβ
  simp only [hterm] at hw
  rw [tsum_mul_left] at hw
  have hf : n6_c101_F1 q =
      (1 - q)⁻¹ * ∑' j : ℕ, (q ^ 2) ^ j * (q ^ 2) ^ j ^ 2 * (1 / (q * q ^ 2; q ^ 2)_j) := by
    rw [n6_c101_F1, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have := hc3 j
    rw [qPochhammer_succ]
    field_simp
    ring
  have e : qPochhammerInf (q ^ 2) (q ^ 2) * n6_c101_F1 q = (1 - q ^ 2) * (1 - q)⁻¹ *
      (qPochhammerInf (q ^ 2 * q ^ 2) (q ^ 2) *
        ∑' j : ℕ, (q ^ 2) ^ j * (q ^ 2) ^ j ^ 2 * (1 / (q * q ^ 2; q ^ 2)_j)) := by
    rw [qPochhammerInf_eq_one_sub_mul (q ^ 2) hQ, hf]; ring
  rw [e, hw]
  change _ = ∑' n : ℕ, (-1) ^ n * q ^ (5 * n ^ 2 + 4 * n) * (1 + q ^ (2 * n + 1)) * n19_hk_T q n
  field_simp
  ring

/-- Absolute convergence of the double sum of `n19_hecke_F0`. -/
theorem n19_hecke_F0_summable (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ∑ m ∈ range (2 * n + 1),
      ‖(-1) ^ n * q ^ (5 * n ^ 2 + 2 * n) * (1 + q ^ (6 * n + 3)) *
        q ^ (-((m : ℤ) * (m + 1) / 2))‖ :=
  n19_hk_summable_T hq0 hq _ (fun n ↦ by nlinarith [Nat.zero_le (n ^ 2)]) _
    (fun n ↦ n19_hk_norm_one_add_le hq _)

/-- **Andrews' Hecke-type identity for `F₀`**:
`(q²; q²)_∞ F₀(q) = Σ_{n≥0} (−1)ⁿq^{5n²+2n}(1 + q^{6n+3}) Σ_{m=0}^{2n} q^{−m(m+1)/2}`. -/
theorem n19_hecke_F0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 2) (q ^ 2) * n6_c101_F0 q =
      ∑' n : ℕ, (-1) ^ n * q ^ (5 * n ^ 2 + 2 * n) * (1 + q ^ (6 * n + 3)) *
        ∑ m ∈ range (2 * n + 1), q ^ (-((m : ℤ) * (m + 1) / 2)) := by
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hQ := norm_sq_lt_one hq
  have hg := n19_hk_gen hQ0 hQ
  have hgq := n19_hk_gen hq0 hq
  have hc : ∀ k, (q; q ^ 2)_k ≠ 0 := n19_hk_poch_ne hQ.le hq
  have h3 : (1 : ℂ) - q ≠ 0 := sub_ne_zero.mpr (by simpa using (hgq.2 1 le_rfl).symm)
  have h5 : (1 : ℂ) - q ^ 2 ≠ 0 := sub_ne_zero.mpr (hgq.2 2 (by norm_num)).symm
  have hne : ∀ j : ℕ, (1 : ℂ) - (q ^ 2) ^ (j + 1) ≠ 0 := fun j ↦
    sub_ne_zero.mpr (hg.2 _ (by omega)).symm
  set G : ℕ → ℂ := fun n ↦ (-1) ^ n * q ^ (5 * n ^ 2 + 2 * n) * 1 * n19_hk_T q n with hG
  set K : ℕ → ℂ := fun n ↦ (-1) ^ n * q ^ (5 * n ^ 2 + 2 * n) * q ^ (6 * n + 3) * n19_hk_T q n
    with hK
  set K' : ℕ → ℂ := fun n ↦ if n = 0 then 0 else K (n - 1) with hK'
  have hNn : ∀ n : ℕ, 2 * n ^ 2 + 2 * n ≤ 5 * n ^ 2 + 2 * n := fun n ↦ by
    nlinarith [Nat.zero_le (n ^ 2)]
  have hGs : Summable G :=
    Summable.of_norm_bounded (n19_hk_summable_T hq0 hq _ hNn (fun _ ↦ 1)
      (fun _ ↦ by rw [norm_one]; norm_num)) fun n ↦ n19_hk_norm_T_le _ _ _
  have hKs : Summable K :=
    Summable.of_norm_bounded (n19_hk_summable_T hq0 hq _ hNn (fun n ↦ q ^ (6 * n + 3))
      (fun n ↦ n19_hk_norm_pow_le hq _)) fun n ↦ n19_hk_norm_T_le _ _ _
  have hK's : Summable K' := (summable_nat_add_iff 1).mp (by simpa [hK'] using hKs)
  have hterm : ∀ r : ℕ, 1 ^ r * (q ^ 2) ^ r ^ 2 * ((-1) ^ r * q ^ r ^ 2 *
      n19_hk_aabα (q ^ 2) (fun n ↦ (q ^ 2) ^ n ^ 2 * (1 - (q ^ 2) ^ (2 * n + 1)) / (1 - q ^ 2) *
        n19_hk_T q n) r) = G r + K' r := fun r ↦ by
    rcases r with _ | m
    · simp only [n19_hk_aabα, hG, hK']
      simp
      field_simp
    · have h1 := hne (2 * m)
      have h2 := hne (2 * m + 2)
      simp only [n19_hk_aabα, hG, hK', hK, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by ring]
      field_simp
      ring
  have hα : Summable fun r : ℕ ↦ ‖1 ^ r * (q ^ 2) ^ r ^ 2 * ((-1) ^ r * q ^ r ^ 2 *
      n19_hk_aabα (q ^ 2) (fun n ↦ (q ^ 2) ^ n ^ 2 * (1 - (q ^ 2) ^ (2 * n + 1)) / (1 - q ^ 2) *
        n19_hk_T q n) r)‖ := by
    simp only [hterm]
    exact (hGs.add hK's).norm
  have hβ : Summable fun j : ℕ ↦ ‖(1 : ℂ) ^ j * (q ^ 2) ^ j ^ 2 * (1 / (q; q ^ 2)_j)‖ :=
    n19_hk_summable_beta hQ (by simp)
      (C := 2 / (‖1 - q‖ * qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖)) fun j ↦ by
      have hc0 := qPochhammerInf_norm_pos hQ
      have h1 : (q; q ^ 2)_j * (1 - q * (q ^ 2) ^ j) = (1 - q) * (q * q ^ 2; q ^ 2)_j := by
        rw [← qPochhammer_succ', qPochhammer_succ]
      have h2 : qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖ ≤ ‖(q * q ^ 2; q ^ 2)_j‖ :=
        n19_hk_poch_lower hQ (by rw [norm_mul]; nlinarith [norm_nonneg q, norm_nonneg (q ^ 2)]) j
      have h4 : ‖1 - q * (q ^ 2) ^ j‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, norm_pow]
        have := pow_le_one₀ (n := j) (norm_nonneg (q ^ 2)) hQ.le
        nlinarith [norm_nonneg q, pow_nonneg (norm_nonneg (q ^ 2)) j]
      have h6 := congrArg norm h1
      rw [norm_mul, norm_mul] at h6
      have h7 : 0 < ‖1 - q‖ := norm_pos_iff.mpr h3
      rw [norm_div, norm_one, div_le_div_iff₀ (norm_pos_iff.mpr (hc j)) (mul_pos h7 hc0)]
      nlinarith [norm_nonneg (q; q ^ 2)_j, mul_le_mul_of_nonneg_left h2 h7.le,
        mul_le_mul_of_nonneg_left h4 (norm_nonneg (q; q ^ 2)_j)]
  have hw := n19_hk_weak_bailey hQ (by simp) _ _ (n19_hk_pair_F0 hq0 hq) hα hβ
  simp only [hterm] at hw
  have hK'K : ∑' n, K' n = ∑' n, K n := by
    rw [hK's.tsum_eq_zero_add]
    simp [hK']
  rw [hGs.tsum_add hK's, hK'K, ← hGs.tsum_add hKs, one_mul] at hw
  have hf : n6_c101_F0 q = ∑' j : ℕ, 1 ^ j * (q ^ 2) ^ j ^ 2 * (1 / (q; q ^ 2)_j) := by
    rw [n6_c101_F0]; exact tsum_congr fun j ↦ by rw [← pow_mul]; ring
  rw [hf, hw]
  refine tsum_congr fun n ↦ ?_
  change G n + K n = (-1) ^ n * q ^ (5 * n ^ 2 + 2 * n) * (1 + q ^ (6 * n + 3)) * n19_hk_T q n
  simp only [hG, hK]
  ring

end MockTheta.N19
