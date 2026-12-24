module

public import MockTheta.N75LConeF2
public import QSeries.Analytic.BaileyOneLimit
import Mathlib.Tactic

/-!
# BLR Proposition 3.2, the `F₄` half, given the Bailey pair relative to `1` of Lemma 3.1

For `0 < |q| < 1` and `1 ≤ ℓ ≤ k`: if `(α_n, H_n(k, ℓ; 1; q)χ_{n≠0})` is a Bailey pair relative to
`1` with `α_n = −q^{(k+1)n²−n}(1 − q^{2n})Σ_{−n≤ν<n}(−1)^ν q^{−e_ν}` (Lemma 3.1 (3.1)–(3.2) of
Bringmann–Lovejoy–Rolen, the hypothesis `n75_l_pair1`), then the partial sums of
`F₄(k, ℓ; q) = 2Σ_{n≥1}(q²; q²)_{n−1}(−q)ⁿH_n(k, ℓ; 1; q)` converge to `−𝒩⁺_{(0,β)}(q)`.

Proof: Bailey's lemma (2.3) (`QSeries.Analytic.BaileyOne.tendsto_one`) gives the limit
`2Σ_n (−q)ⁿα_n/(1 − q^{2n})`, and `(−q)ⁿα_n/(1 − q^{2n})` is minus the sum of the terms of `𝒩⁺`
on the shell `n`, `−n ≤ ν < n`; the shells `±n` form the cone (`n75_l_cone0_iff`).
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N75

open MockTheta.N64

/-- The shells of `𝒩⁺_{(0,β)}`: `−|n| ≤ ν < |n|`. -/
def n75_l_S0 (p : ℤ × ℤ) : Prop := -|p.1| ≤ p.2 ∧ p.2 < |p.1|

instance : DecidablePred n75_l_S0 := fun p ↦ by unfold n75_l_S0; infer_instance

lemma n75_l_key1 {D β t : ℤ} (h1 : 0 < β) (h2 : β < D) : 0 < D * t + β ↔ 0 ≤ t := by
  constructor
  · intro h
    rcases le_or_gt 0 t with h' | h'
    · exact h'
    · nlinarith
  · intro h; nlinarith

lemma n75_l_key2 {D β t : ℤ} (h1 : 0 < β) (h2 : β < D) : β < D * t ↔ 1 ≤ t := by
  constructor
  · intro h
    rcases le_or_gt 1 t with h' | h'
    · exact h'
    · nlinarith
  · intro h; nlinarith

/-- The cone of `𝒩⁺_{(0,β)}` is the union of the shells `−|n| ≤ ν < |n|`. -/
lemma n75_l_cone0_iff (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) (p : ℤ × ℤ) :
    (2 * k + 2) * |n64_Y k (n75_c1_beta k ℓ) p| < (2 * k + 1) * |n64_X k 0 p| ↔ n75_l_S0 p := by
  obtain ⟨n, ν⟩ := p
  simp only [n64_X, n64_Y, n75_c1_beta, n75_l_S0, add_zero]
  have hk : (1 : ℤ) ≤ k := by exact_mod_cast h1.trans h2
  have hb1 : (1 : ℤ) ≤ 2 * k + 1 - 2 * ℓ := by omega
  have hb2 : (2 * k + 1 - 2 * ℓ : ℤ) ≤ 2 * k - 1 := by omega
  generalize hβ : (2 * k + 1 - 2 * ℓ : ℤ) = β at hb1 hb2
  rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < 4 * k + 4)]
  rw [show (2 * k + 2) * |(4 * k + 2) * ν + β| < (2 * k + 1) * ((4 * k + 4) * |n|) ↔
      |(4 * k + 2) * ν + β| < (4 * k + 2) * |n| from by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith]
  rw [abs_lt]
  rw [show -((4 * k + 2) * |n|) < (4 * k + 2) * ν + β ↔ 0 < (4 * k + 2) * (ν + |n|) + β from
      ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩,
    show (4 * k + 2) * ν + β < (4 * k + 2) * |n| ↔ β < (4 * k + 2) * (|n| - ν) from
      ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩,
    n75_l_key1 (by omega) (by omega), n75_l_key2 (by omega) (by omega)]
  omega

/-- `e = (k + 1)n² − e_ν` for `𝒩⁺_{(0,β)}`. -/
lemma n75_l_E0 (k ℓ : ℕ) (n ν : ℤ) :
    n64_E k 0 (n75_c1_beta k ℓ) (n, ν) = (k + 1) * n ^ 2 - V105.eν k ℓ ν := by
  have h := V105.two_eν k ℓ ν
  simp only [n64_E, n75_c1_beta]
  rw [show n * ((2 * k + 2) * n + 0) - ν * ((2 * k + 1) * ν + (2 * k + 1 - 2 * ℓ)) =
    2 * ((k + 1) * n ^ 2 - V105.eν k ℓ ν) by linear_combination h]
  exact Int.mul_ediv_cancel_left _ two_ne_zero

lemma n75_l_E0_ge (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) (p : ℤ × ℤ) (hp : n75_l_S0 p) :
    2 * |p.1| - 2 ≤ n64_E k 0 (n75_c1_beta k ℓ) p := by
  obtain ⟨n, ν⟩ := p
  rw [n75_l_E0]
  simp only [n75_l_S0] at hp ⊢
  have h := V105.two_eν k ℓ ν
  have hk : (ℓ : ℤ) ≤ k := by exact_mod_cast h2
  have hl : (1 : ℤ) ≤ ℓ := by exact_mod_cast h1
  set m := |n| with hm
  have hn2 : n ^ 2 = m ^ 2 := (sq_abs n).symm
  have hm0 : 0 ≤ m := abs_nonneg n
  obtain ⟨h3, h4⟩ := hp
  have hA : (2 * k + 1) * ν ^ 2 + (2 * ((k : ℤ) - ℓ) + 1) * ν ≤ (2 * k + 1) * m ^ 2 := by
    rcases le_or_gt 0 ν with h5 | h5
    · have h6 : (m - ν) * (m + ν) ≥ m + ν := by nlinarith
      nlinarith
    · have h6 : ν ^ 2 ≤ m ^ 2 := by nlinarith
      have h7 : (2 * ((k : ℤ) - ℓ) + 1) * ν ≤ 0 := by nlinarith
      have h8 : (2 * (k : ℤ) + 1) * ν ^ 2 ≤ (2 * k + 1) * m ^ 2 := by nlinarith
      linarith
  have hC : 0 ≤ (m - 2) ^ 2 := sq_nonneg _
  rw [hn2]
  nlinarith

/-- The term `(−1)^{n+ν}q^e` of `𝒩⁺_{(0,β)}(q)`. -/
def n75_l_G0 (k ℓ : ℕ) (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  (-1 : ℂ) ^ (p.1 + p.2) * q ^ n64_E k 0 (n75_c1_beta k ℓ) p

/-- The summand of `𝒩⁺_{(0,β)}(q)`. -/
def n75_l_f0 (k ℓ : ℕ) (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  if (2 * k + 2) * |n64_Y k (n75_c1_beta k ℓ) p| < (2 * k + 1) * |n64_X k 0 p| then
    (-1 : ℂ) ^ (p.1 + p.2) * q ^ n64_E k 0 (n75_c1_beta k ℓ) p else 0

lemma n75_l_f0_eq (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) (q : ℂ) (p : ℤ × ℤ) :
    n75_l_f0 k ℓ q p = if n75_l_S0 p then n75_l_G0 k ℓ q p else 0 := by
  rw [n75_l_f0, n75_l_G0]
  exact if_congr (n75_l_cone0_iff k ℓ h1 h2 p) rfl rfl

lemma n75_l_G0_neg (k ℓ : ℕ) (q : ℂ) (n ν : ℤ) :
    n75_l_G0 k ℓ q (-n, ν) = n75_l_G0 k ℓ q (n, ν) := by
  simp only [n75_l_G0, n75_l_E0, neg_sq]
  congr 1
  rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_neg, ← inv_zpow, inv_neg_one]

lemma n75_l_f0_bound (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (p : ℤ × ℤ) :
    ‖n75_l_f0 k ℓ q p‖ ≤ ‖q‖ ^ (-2 : ℤ) * (‖q‖ ^ p.1.natAbs * ‖q‖ ^ p.2.natAbs) := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.2 hq0
  rw [n75_l_f0_eq k ℓ h1 h2]
  split_ifs with hp
  · rw [n75_l_G0, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow,
      ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq'.ne', ← zpow_add₀ hq'.ne',
      Int.natCast_natAbs, Int.natCast_natAbs]
    have hE := n75_l_E0_ge k ℓ h1 h2 p hp
    have hν : |p.2| ≤ |p.1| := by
      simp only [n75_l_S0] at hp; rw [abs_le]; constructor <;> linarith [hp.1, hp.2]
    exact zpow_le_zpow_right_of_le_one₀ hq' hq.le (by linarith)
  · rw [norm_zero]; positivity

lemma n75_l_f0_summable (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) : Summable (n75_l_f0 k ℓ q) := by
  have hs := n75_l_summable_abs (norm_nonneg q) hq
  exact Summable.of_norm_bounded ((hs.mul_of_nonneg hs (fun _ ↦ by positivity)
    (fun _ ↦ by positivity)).mul_left (‖q‖ ^ (-2 : ℤ))) (n75_l_f0_bound k ℓ h1 h2 hq0 hq)

/-- The shell sum `T_n = Σ_{−n≤ν<n} (−1)^{n+ν}q^{(k+1)n²−e_ν}`. -/
def n75_l_T0 (k ℓ : ℕ) (q : ℂ) (n : ℕ) : ℂ :=
  ∑ ν ∈ Ico (-(n : ℤ)) n, n75_l_G0 k ℓ q ((n : ℤ), ν)

lemma n75_l_inner0 (R m : ℤ) (hm : m ≤ R) (u : ℤ → ℂ) :
    ∑ ν ∈ Icc (-R) R, (if -m ≤ ν ∧ ν < m then u ν else 0) = ∑ ν ∈ Ico (-m) m, u ν := by
  rw [← sum_filter]
  congr 1
  ext ν
  simp only [mem_filter, mem_Icc, mem_Ico]
  omega

lemma n75_l_finite0 (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) (q : ℂ) (R : ℕ) :
    ∑ p ∈ Ico (-(R : ℤ)) (R + 1) ×ˢ Icc (-(R : ℤ)) R, n75_l_f0 k ℓ q p =
      2 * ∑ r ∈ range R, n75_l_T0 k ℓ q (r + 1) := by
  rw [sum_product,
    show Ico (-(R : ℤ)) (R + 1) = Ico (-(R : ℤ)) 0 ∪ Ico 0 (R + 1) from
      (Ico_union_Ico_eq_Ico (by omega) (by omega)).symm,
    sum_union (Ico_disjoint_Ico_consecutive _ _ _), two_mul]
  have hA : ∑ n ∈ Ico (0 : ℤ) (R + 1), ∑ ν ∈ Icc (-(R : ℤ)) R, n75_l_f0 k ℓ q (n, ν) =
      ∑ r ∈ range (R + 1), n75_l_T0 k ℓ q r := by
    refine sum_nbij' (fun n ↦ n.toNat) (fun r ↦ (r : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [mem_Ico, mem_range] at hn ⊢; omega
    · intro r hr; simp only [mem_Ico, mem_range] at hr ⊢; omega
    · intro n hn; simp only [mem_Ico] at hn; simp; omega
    · intro r _; simp
    · intro n hn
      simp only [mem_Ico] at hn
      have hn' : ((n.toNat : ℕ) : ℤ) = n := by omega
      rw [n75_l_T0, hn', ← n75_l_inner0 R n (by omega)]
      refine sum_congr rfl fun ν _ ↦ ?_
      rw [n75_l_f0_eq k ℓ h1 h2]
      exact if_congr (by simp [n75_l_S0, abs_of_nonneg hn.1]) rfl rfl
  have hB : ∑ n ∈ Ico (-(R : ℤ)) 0, ∑ ν ∈ Icc (-(R : ℤ)) R, n75_l_f0 k ℓ q (n, ν) =
      ∑ r ∈ range R, n75_l_T0 k ℓ q (r + 1) := by
    refine sum_nbij' (fun n ↦ (-n - 1).toNat) (fun r ↦ -(r : ℤ) - 1) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [mem_Ico, mem_range] at hn ⊢; omega
    · intro r hr; simp only [mem_Ico, mem_range] at hr ⊢; omega
    · intro n hn; simp only [mem_Ico] at hn; omega
    · intro r _; simp
    · intro n hn
      simp only [mem_Ico] at hn
      have hn' : (((-n - 1).toNat + 1 : ℕ) : ℤ) = -n := by omega
      rw [n75_l_T0, hn', ← n75_l_inner0 R (-n) (by omega)]
      refine sum_congr rfl fun ν _ ↦ ?_
      rw [n75_l_f0_eq k ℓ h1 h2, show (-n, ν) = (-n, ν) from rfl, n75_l_G0_neg]
      exact if_congr (by simp [n75_l_S0, abs_of_neg hn.2]) rfl rfl
  rw [hA, hB, sum_range_succ', add_comm]
  simp [n75_l_T0]

/-- `α_n = −q^{(k+1)n²−n}(1 − q^{2n})Σ_{−n≤ν<n}(−1)^ν q^{−e_ν}`, the `α` of (3.1) of the paper. -/
def n75_l_alpha1 (q : ℂ) (k ℓ n : ℕ) : ℂ :=
  -(q ^ ((k + 1) * n ^ 2 - n)) * (1 - q ^ (2 * n)) *
    ∑ ν ∈ Ico (-(n : ℤ)) n, (-1 : ℂ) ^ ν * q ^ (-V105.eν k ℓ ν)

/-- Lemma 3.1 (3.1)–(3.2) of Bringmann–Lovejoy–Rolen at `q`: `(α_n, H_n(k, ℓ; 1; q)χ_{n≠0})` is
a Bailey pair relative to `1`, `α` as in `n75_l_alpha1`. -/
def n75_l_pair1 (k ℓ : ℕ) (q : ℂ) : Prop :=
  ∀ n, 1 ≤ n → N6.n6_t278_H q k ℓ 1 n =
    ∑ r ∈ range (n + 1), n75_l_alpha1 q k ℓ r / ((q; q)_(n - r) * (q; q)_(n + r))

lemma n75_l_alpha1_rel (k ℓ : ℕ) {q : ℂ} (hq0 : q ≠ 0) (n : ℕ) :
    (-q) ^ n * n75_l_alpha1 q k ℓ n = -((1 - q ^ (2 * n)) * n75_l_T0 k ℓ q n) := by
  rw [n75_l_alpha1, n75_l_T0, mul_sum, mul_sum, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun ν _ ↦ ?_
  simp only [n75_l_G0, n75_l_E0]
  have hn : n ≤ (k + 1) * n ^ 2 :=
    le_trans (Nat.le_self_pow two_ne_zero n) (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
  have e1 : ((k : ℤ) + 1) * (n : ℤ) ^ 2 - V105.eν k ℓ ν =
      (((k + 1) * n ^ 2 : ℕ) : ℤ) + -V105.eν k ℓ ν := by push_cast; ring
  rw [e1, zpow_add₀ hq0, zpow_natCast, zpow_add₀ (by norm_num), zpow_natCast,
    show (k + 1) * n ^ 2 = n + ((k + 1) * n ^ 2 - n) by omega, pow_add, neg_pow]
  rw [show n + ((k + 1) * n ^ 2 - n) - n = (k + 1) * n ^ 2 - n by omega]
  ring

lemma n75_l_T0_norm (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (n : ℕ) : ‖n75_l_T0 k ℓ q n‖ ≤ 2 * n * ‖q‖ ^ (2 * (n : ℤ) - 2) := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.2 hq0
  rw [n75_l_T0]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ ν ∈ Ico (-(n : ℤ)) n, ‖n75_l_G0 k ℓ q ((n : ℤ), ν)‖ ≤ ‖q‖ ^ (2 * (n : ℤ) - 2) :=
    fun ν hν ↦ by
      have hp : n75_l_S0 ((n : ℤ), ν) := by
        simp only [n75_l_S0, abs_of_nonneg (Int.natCast_nonneg n)]; exact mem_Ico.1 hν
      have hE := n75_l_E0_ge k ℓ h1 h2 _ hp
      simp only [abs_of_nonneg (Int.natCast_nonneg n)] at hE
      rw [n75_l_G0, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow]
      exact zpow_le_zpow_right_of_le_one₀ hq' hq.le hE
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, Int.card_Ico, nsmul_eq_mul]
  rw [show (n : ℤ) - -(n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  push_cast; rfl

lemma n75_l_alpha1_summable (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) : Summable fun n ↦ ‖n75_l_alpha1 q k ℓ n‖ := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have hx : ‖‖q‖‖ < 1 := by rwa [norm_norm]
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one 1 hx).mul_left (4 * ‖q‖ ^ (-2 : ℤ)))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs
  have hr := congrArg norm (n75_l_alpha1_rel k ℓ hq0 n)
  rw [norm_mul, norm_neg, norm_mul, norm_pow, norm_neg] at hr
  have hqn : 0 < ‖q‖ ^ n := pow_pos hq' n
  have h2n : ‖1 - q ^ (2 * n)‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) (q ^ (2 * n))
    rw [norm_one, norm_pow] at this
    have := pow_le_one₀ (n := 2 * n) (norm_nonneg q) hq.le
    linarith
  have hT := n75_l_T0_norm k ℓ h1 h2 hq0 hq n
  have hz : ‖q‖ ^ (2 * (n : ℤ) - 2) = ‖q‖ ^ n * (‖q‖ ^ n * ‖q‖ ^ (-2 : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ hq'.ne', show 2 * (n : ℤ) = ((n + n : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_add]
    ring
  rw [hz] at hT
  have key : ‖q‖ ^ n * ‖n75_l_alpha1 q k ℓ n‖ ≤
      ‖q‖ ^ n * (4 * ‖q‖ ^ (-2 : ℤ) * ((n : ℝ) ^ 1 * ‖q‖ ^ n)) := by
    rw [hr]
    calc ‖1 - q ^ (2 * n)‖ * ‖n75_l_T0 k ℓ q n‖
        ≤ 2 * (2 * n * (‖q‖ ^ n * (‖q‖ ^ n * ‖q‖ ^ (-2 : ℤ)))) := by
          gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left key hqn

/-- `𝒩⁺_{(0,β)}(q) = 2Σ_{n≥1} T_n`. -/
lemma n75_l_Nplus0_eq (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) :
    n64_Nplus k 0 (n75_c1_beta k ℓ) q = 2 * ∑' r, n75_l_T0 k ℓ q (r + 1) := by
  change ∑' p, n75_l_f0 k ℓ q p = _
  have hf := n75_l_f0_summable k ℓ h1 h2 hq0 hq
  set B : ℕ → Finset (ℤ × ℤ) := fun R ↦ Ico (-(R : ℤ)) (R + 1) ×ˢ Icc (-(R : ℤ)) R
  have hB : Tendsto B atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun R R' h ↦ ?_) (fun p ↦ ?_)
    · have : (R : ℤ) ≤ R' := by exact_mod_cast h
      exact product_subset_product (Ico_subset_Ico (by omega) (by omega))
        (Icc_subset_Icc (by omega) (by omega))
    · refine ⟨p.1.natAbs + p.2.natAbs, ?_⟩
      simp only [B, mem_product, mem_Ico, mem_Icc]
      omega
  have ht1 := hf.hasSum.comp hB
  have hT : Summable fun r ↦ n75_l_T0 k ℓ q (r + 1) := by
    have hα := (summable_nat_add_iff 1).2 (n75_l_alpha1_summable k ℓ h1 h2 hq0 hq)
    have h1q : 0 < 1 - ‖q‖ := by linarith
    refine Summable.of_norm_bounded (hα.div_const (1 - ‖q‖)) (fun r ↦ ?_)
    have hr := congrArg norm (n75_l_alpha1_rel k ℓ hq0 (r + 1))
    rw [norm_mul, norm_neg, norm_mul, norm_pow, norm_neg] at hr
    have hn : 1 - ‖q‖ ≤ ‖1 - q ^ (2 * (r + 1))‖ := by
      have := norm_sub_norm_le (1 : ℂ) (q ^ (2 * (r + 1)))
      rw [norm_one, norm_pow] at this
      have := pow_le_of_le_one (norm_nonneg q) hq.le (show 2 * (r + 1) ≠ 0 by omega)
      linarith
    rw [le_div_iff₀ h1q]
    have h3 := pow_le_one₀ (n := r + 1) (norm_nonneg q) hq.le
    have h4 := mul_le_mul_of_nonneg_left hn (norm_nonneg (n75_l_T0 k ℓ q (r + 1)))
    have h5 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (n75_l_alpha1 q k ℓ (r + 1)))
    nlinarith
  have ht2 := ((hT.hasSum.mul_left 2).tendsto_sum_nat)
  refine tendsto_nhds_unique (ht1.congr fun R ↦ ?_) ht2
  simp only [Function.comp, B]
  rw [n75_l_finite0 k ℓ h1 h2, mul_sum]

/-- **Proposition 3.2 of Bringmann–Lovejoy–Rolen, the `F₄` half, given Lemma 3.1 (3.1)–(3.2)**:
for `0 < |q| < 1` and `1 ≤ ℓ ≤ k`, if `n75_l_pair1 k ℓ q`, the partial sums of `F₄(k, ℓ; q)`
converge to `−𝒩⁺_{(0,β)}(q)`. -/
theorem n75_l_F4 (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hpair : n75_l_pair1 k ℓ q) :
    Tendsto (n75_c1_F4part k ℓ q) atTop (𝓝 (-n64_Nplus k 0 (n75_c1_beta k ℓ) q)) := by
  have hα0 : n75_l_alpha1 q k ℓ 0 = 0 := by simp [n75_l_alpha1]
  have h := QSeries.Analytic.BaileyOne.tendsto_one hq0 hq (n75_l_alpha1 q k ℓ) hα0
    (n75_l_alpha1_summable k ℓ h1 h2 hq0 hq)
  have hb : ∀ i, QSeries.Analytic.BaileyOne.beta1 q (n75_l_alpha1 q k ℓ) (i + 1) =
      N6.n6_t278_H q k ℓ 1 (i + 1) := fun i ↦ by
    rw [QSeries.Analytic.BaileyOne.beta1, hpair (i + 1) (by omega)]
  simp only [hb] at h
  have hv : ∑' r, (-q) ^ (r + 1) * n75_l_alpha1 q k ℓ (r + 1) / (1 - q ^ (2 * r + 2)) =
      -∑' r, n75_l_T0 k ℓ q (r + 1) := by
    rw [← tsum_neg]
    refine tsum_congr fun r ↦ ?_
    have hne : (1 : ℂ) - q ^ (2 * r + 2) ≠ 0 := by
      intro h0
      have h4 : ‖q ^ (2 * r + 2)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      rw [(sub_eq_zero.1 h0).symm, norm_one] at h4
      exact lt_irrefl _ h4
    rw [n75_l_alpha1_rel k ℓ hq0, show 2 * (r + 1) = 2 * r + 2 by ring]
    field_simp
  rw [hv] at h
  rw [n75_l_Nplus0_eq k ℓ h1 h2 hq0 hq]
  have h' := h.const_mul 2
  convert h' using 1
  · funext M; simp only [n75_c1_F4part]
  · ring_nf

end MockTheta.N75
