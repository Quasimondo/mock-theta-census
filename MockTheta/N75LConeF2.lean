module

public import MockTheta.N75LPairQ
public import MockTheta.N75C1Cor67
public import QSeries.Analytic.BaileyAvgLimit
import Mathlib.Tactic

/-!
# BLR Proposition 3.2, the `F₂` half: `2F₂(k, ℓ; q) = 𝒩⁺_{(2k,β)}(q)`

For `0 < |q| < 1` and `1 ≤ ℓ ≤ k`: the averaged partial sums `n75_c1_F2avg k ℓ q` of
`F₂(k, ℓ; q) = Σ_n (−1)ⁿ(q²; q²)_n H_n(k, ℓ; 0; q)` converge to `𝒩⁺_{(2k,β)}(q)/2`.

Proof (Bringmann–Lovejoy–Rolen, §3): `H_n(k, ℓ; 0; q)` is the Bailey pair relative to `q` of
`α_n` (Lemma 3.1, `n75_l_pairQ`); Bailey's lemma at `ρ₁ = q`, `ρ₂ = −q` with the averaging
argument (`QSeries.Analytic.BaileyAvg.tendsto_avg`) gives the limit `((1 − q)/2)Σ(−1)ⁿα_n`; and
`(1 − q)(−1)ʳα_r` is the sum of the terms of `𝒩⁺` on the two shells `n = r` and `n = −r − 1`,
`|ν| ≤ r`, which together form the cone `(2k + 2)|Y| < (2k + 1)|X|` (`n75_l_cone_iff`).
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N75

open MockTheta.N64

/-- The two shells: `n ≥ 0`, `|ν| ≤ n`, or `n < 0`, `|ν| ≤ −n − 1`. -/
def n75_l_S (p : ℤ × ℤ) : Prop := (0 ≤ p.1 ∧ |p.2| ≤ p.1) ∨ (p.1 < 0 ∧ |p.2| ≤ -p.1 - 1)

instance : DecidablePred n75_l_S := fun p ↦ by unfold n75_l_S; infer_instance

lemma n75_l_key {D c t : ℤ} (hc : 0 < c) (hD : c ≤ D) : D * t < c ↔ t ≤ 0 := by
  constructor
  · intro h
    rcases le_or_gt t 0 with h' | h'
    · exact h'
    · nlinarith
  · intro h; nlinarith

/-- The cone of `𝒩⁺_{(2k,β)}` is the union of the two shells. -/
lemma n75_l_cone_iff (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) (p : ℤ × ℤ) :
    (2 * k + 2) * |n64_Y k (n75_c1_beta k ℓ) p| < (2 * k + 1) * |n64_X k (2 * k) p| ↔
      n75_l_S p := by
  obtain ⟨n, ν⟩ := p
  simp only [n64_X, n64_Y, n75_c1_beta, n75_l_S]
  have hk : (1 : ℤ) ≤ k := by exact_mod_cast h1.trans h2
  have hb1 : (1 : ℤ) ≤ 2 * k + 1 - 2 * ℓ := by omega
  have hb2 : (2 * k + 1 - 2 * ℓ : ℤ) ≤ 2 * k - 1 := by omega
  generalize hβ : (2 * k + 1 - 2 * ℓ : ℤ) = β at hb1 hb2
  rcases le_or_gt 0 n with hn | hn <;> rcases le_or_gt 0 ν with hν | hν
  · rw [abs_of_pos (by nlinarith : (0 : ℤ) < (4 * k + 2) * ν + β),
      abs_of_pos (by nlinarith : (0 : ℤ) < (4 * k + 4) * n + 2 * k), abs_of_nonneg hν]
    rw [show (2 * k + 2) * ((4 * k + 2) * ν + β) < (2 * k + 1) * ((4 * k + 4) * n + 2 * k) ↔
        ((2 * k + 2) * (4 * k + 2)) * (ν - n) < 2 * k * (2 * k + 1) - (2 * k + 2) * β from
        ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩,
      n75_l_key (by nlinarith) (by nlinarith)]
    omega
  · rw [abs_of_neg (by nlinarith : (4 * k + 2) * ν + β < (0 : ℤ)),
      abs_of_pos (by nlinarith : (0 : ℤ) < (4 * k + 4) * n + 2 * k), abs_of_neg hν]
    rw [show (2 * k + 2) * -((4 * k + 2) * ν + β) < (2 * k + 1) * ((4 * k + 4) * n + 2 * k) ↔
        ((2 * k + 2) * (4 * k + 2)) * (-ν - n) < 2 * k * (2 * k + 1) + (2 * k + 2) * β from
        ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩,
      n75_l_key (by nlinarith) (by nlinarith)]
    omega
  · rw [abs_of_pos (by nlinarith : (0 : ℤ) < (4 * k + 2) * ν + β),
      abs_of_neg (by nlinarith : (4 * k + 4) * n + 2 * k < (0 : ℤ)), abs_of_nonneg hν]
    rw [show (2 * k + 2) * ((4 * k + 2) * ν + β) < (2 * k + 1) * -((4 * k + 4) * n + 2 * k) ↔
        ((2 * k + 2) * (4 * k + 2)) * (ν - (-n - 1)) <
          (2 * k + 2) * (4 * k + 2) - 2 * k * (2 * k + 1) - (2 * k + 2) * β from
        ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩,
      n75_l_key (by nlinarith) (by nlinarith)]
    omega
  · rw [abs_of_neg (by nlinarith : (4 * k + 2) * ν + β < (0 : ℤ)),
      abs_of_neg (by nlinarith : (4 * k + 4) * n + 2 * k < (0 : ℤ)), abs_of_neg hν]
    rw [show (2 * k + 2) * -((4 * k + 2) * ν + β) < (2 * k + 1) * -((4 * k + 4) * n + 2 * k) ↔
        ((2 * k + 2) * (4 * k + 2)) * (-ν - (-n - 1)) <
          (2 * k + 2) * (4 * k + 2) - 2 * k * (2 * k + 1) + (2 * k + 2) * β from
        ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩,
      n75_l_key (by nlinarith) (by nlinarith)]
    omega

/-- `e = (k + 1)n² + kn − e_ν` for `𝒩⁺_{(2k,β)}`. -/
lemma n75_l_E (k ℓ : ℕ) (n ν : ℤ) :
    n64_E k (2 * k) (n75_c1_beta k ℓ) (n, ν) = (k + 1) * n ^ 2 + k * n - V105.eν k ℓ ν := by
  have h := V105.two_eν k ℓ ν
  simp only [n64_E, n75_c1_beta]
  rw [show n * ((2 * k + 2) * n + 2 * k) - ν * ((2 * k + 1) * ν + (2 * k + 1 - 2 * ℓ)) =
    2 * ((k + 1) * n ^ 2 + k * n - V105.eν k ℓ ν) by linear_combination h]
  exact Int.mul_ediv_cancel_left _ two_ne_zero

lemma n75_l_E_bound (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) (r ν : ℤ) (hr : 0 ≤ r) (hν : |ν| ≤ r) :
    2 * r - 1 ≤ n64_E k (2 * k) (n75_c1_beta k ℓ) (r, ν) ∧
      2 * r - 1 ≤ n64_E k (2 * k) (n75_c1_beta k ℓ) (-r - 1, ν) := by
  rw [n75_l_E, n75_l_E]
  have h := V105.two_eν k ℓ ν
  have hk : (ℓ : ℤ) ≤ k := by exact_mod_cast h2
  have hk0 : (1 : ℤ) ≤ ℓ := by exact_mod_cast h1
  obtain ⟨h3, h4⟩ := abs_le.1 hν
  have hν2 : ν ^ 2 ≤ r ^ 2 := by nlinarith
  have hA : (2 * k + 1) * ν ^ 2 ≤ (2 * (k : ℤ) + 1) * r ^ 2 := by nlinarith
  have hB : (2 * ((k : ℤ) - ℓ) + 1) * ν ≤ (2 * k - 1) * r := by nlinarith
  have hC : 0 ≤ (r - 1) * (r - 2) := by
    rcases le_or_gt r 1 with h5 | h5
    · have : r = 0 ∨ r = 1 := by omega
      rcases this with rfl | rfl <;> norm_num
    · nlinarith
  constructor <;> nlinarith

/-- The term `(−1)^{n+ν}q^e` of `𝒩⁺_{(2k,β)}(q)`. -/
def n75_l_G (k ℓ : ℕ) (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  (-1 : ℂ) ^ (p.1 + p.2) * q ^ n64_E k (2 * k) (n75_c1_beta k ℓ) p

/-- The summand of `𝒩⁺_{(2k,β)}(q)`. -/
def n75_l_f (k ℓ : ℕ) (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  if (2 * k + 2) * |n64_Y k (n75_c1_beta k ℓ) p| < (2 * k + 1) * |n64_X k (2 * k) p| then
    (-1 : ℂ) ^ (p.1 + p.2) * q ^ n64_E k (2 * k) (n75_c1_beta k ℓ) p else 0

lemma n75_l_f_eq (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) (q : ℂ) (p : ℤ × ℤ) :
    n75_l_f k ℓ q p = if n75_l_S p then n75_l_G k ℓ q p else 0 := by
  rw [n75_l_f, n75_l_G]
  exact if_congr (n75_l_cone_iff k ℓ h1 h2 p) rfl rfl

lemma n75_l_neg_one_zpow (r : ℕ) : (-1 : ℂ) ^ (-(r : ℤ) - 1) = -(-1) ^ r := by
  rw [zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast, zpow_one]
  rcases neg_one_pow_eq_or ℂ r with h | h <;> rw [h] <;> norm_num

/-- `(1 − q)(−1)ʳα_r` is the sum of the terms of `𝒩⁺` on the shells `n = r`, `n = −r − 1`. -/
lemma n75_l_shell (k ℓ : ℕ) {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (r : ℕ) :
    (1 - q) * ((-1) ^ r * n75_l_alpha q k ℓ r) = ∑ ν ∈ Icc (-(r : ℤ)) r,
      (n75_l_G k ℓ q ((r : ℤ), ν) + n75_l_G k ℓ q (-(r : ℤ) - 1, ν)) := by
  rw [n75_l_alpha, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun ν _ ↦ ?_
  simp only [n75_l_G, n75_l_E]
  have e1 : ((k : ℤ) + 1) * (r : ℤ) ^ 2 + k * r - V105.eν k ℓ ν =
      (((k + 1) * r ^ 2 + k * r : ℕ) : ℤ) + -V105.eν k ℓ ν := by push_cast; ring
  have e2 : ((k : ℤ) + 1) * (-(r : ℤ) - 1) ^ 2 + k * (-(r : ℤ) - 1) - V105.eν k ℓ ν =
      (((k + 1) * r ^ 2 + k * r : ℕ) : ℤ) + ((2 * r + 1 : ℕ) : ℤ) + -V105.eν k ℓ ν := by
    push_cast; ring
  rw [e1, e2, zpow_add₀ hq0, zpow_add₀ hq0, zpow_add₀ hq0]
  simp only [zpow_natCast]
  rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast, n75_l_neg_one_zpow]
  have h1q : (1 : ℂ) - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq1)
  field_simp
  ring

lemma n75_l_E_ge (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) (p : ℤ × ℤ) (hp : n75_l_S p) :
    |p.1| + |p.2| - 2 ≤ n64_E k (2 * k) (n75_c1_beta k ℓ) p := by
  obtain ⟨n, ν⟩ := p
  rcases hp with ⟨hn, hν⟩ | ⟨hn, hν⟩
  · have := (n75_l_E_bound k ℓ h1 h2 n ν hn hν).1
    simp only at hν ⊢
    rw [abs_of_nonneg hn]; linarith
  · have := (n75_l_E_bound k ℓ h1 h2 (-n - 1) ν (by omega) hν).2
    rw [show -(-n - 1) - 1 = n by ring] at this
    simp only at hν ⊢
    rw [abs_of_neg hn]; linarith

lemma n75_l_f_bound (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (p : ℤ × ℤ) :
    ‖n75_l_f k ℓ q p‖ ≤ ‖q‖ ^ (-2 : ℤ) * (‖q‖ ^ p.1.natAbs * ‖q‖ ^ p.2.natAbs) := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.2 hq0
  rw [n75_l_f_eq k ℓ h1 h2]
  split_ifs with hp
  · rw [n75_l_G, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow,
      ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq'.ne', ← zpow_add₀ hq'.ne',
      Int.natCast_natAbs, Int.natCast_natAbs]
    exact zpow_le_zpow_right_of_le_one₀ hq' hq.le (by linarith [n75_l_E_ge k ℓ h1 h2 p hp])
  · rw [norm_zero]; positivity

lemma n75_l_summable_abs {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) :
    Summable fun n : ℤ ↦ x ^ n.natAbs := by
  have h := summable_geometric_of_lt_one hx0 hx
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using h
  · simpa using h

lemma n75_l_f_summable (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) : Summable (n75_l_f k ℓ q) := by
  have hs := n75_l_summable_abs (norm_nonneg q) hq
  refine Summable.of_norm_bounded ((hs.mul_of_nonneg hs (fun _ ↦ by positivity)
    (fun _ ↦ by positivity)).mul_left (‖q‖ ^ (-2 : ℤ))) (n75_l_f_bound k ℓ h1 h2 hq0 hq)

lemma n75_l_inner (R m : ℤ) (hm : m ≤ R) (u : ℤ → ℂ) :
    ∑ ν ∈ Icc (-R) R, (if |ν| ≤ m then u ν else 0) = ∑ ν ∈ Icc (-m) m, u ν := by
  rw [← sum_filter]
  congr 1
  ext ν
  simp only [mem_filter, mem_Icc, abs_le]
  omega

lemma n75_l_finite (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (R : ℕ) :
    ∑ p ∈ Ico (-(R : ℤ) - 1) (R + 1) ×ˢ Icc (-(R : ℤ)) R, n75_l_f k ℓ q p =
      ∑ r ∈ range (R + 1), (1 - q) * ((-1) ^ r * n75_l_alpha q k ℓ r) := by
  simp_rw [n75_l_shell k ℓ hq0 hq1, sum_add_distrib]
  rw [sum_product,
    show Ico (-(R : ℤ) - 1) (R + 1) = Ico (-(R : ℤ) - 1) 0 ∪ Ico 0 (R + 1) from
      (Ico_union_Ico_eq_Ico (by omega) (by omega)).symm,
    sum_union (Ico_disjoint_Ico_consecutive _ _ _), add_comm]
  congr 1
  · refine sum_nbij' (fun n ↦ n.toNat) (fun r ↦ (r : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [mem_Ico, mem_range] at hn ⊢; omega
    · intro r hr; simp only [mem_Ico, mem_range] at hr ⊢; omega
    · intro n hn; simp only [mem_Ico] at hn; simp; omega
    · intro r _; simp
    · intro n hn
      simp only [mem_Ico] at hn
      have hn' : ((n.toNat : ℕ) : ℤ) = n := by omega
      simp only [hn']
      rw [← n75_l_inner R n (by omega)]
      refine sum_congr rfl fun ν _ ↦ ?_
      rw [n75_l_f_eq k ℓ h1 h2]
      exact if_congr (by simp [n75_l_S, hn.1]) rfl rfl
  · refine sum_nbij' (fun n ↦ (-n - 1).toNat) (fun r ↦ -(r : ℤ) - 1) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [mem_Ico, mem_range] at hn ⊢; omega
    · intro r hr; simp only [mem_Ico, mem_range] at hr ⊢; omega
    · intro n hn; simp only [mem_Ico] at hn; omega
    · intro r _; simp
    · intro n hn
      simp only [mem_Ico] at hn
      have hn' : (((-n - 1).toNat : ℕ) : ℤ) = -n - 1 := by omega
      simp only [hn', show -(-n - 1) - 1 = n by ring]
      rw [← n75_l_inner R (-n - 1) (by omega)]
      refine sum_congr rfl fun ν _ ↦ ?_
      rw [n75_l_f_eq k ℓ h1 h2]
      exact if_congr (by simp [n75_l_S, hn.2, not_le.2 hn.2]) rfl rfl

lemma n75_l_G_norm (k ℓ : ℕ) (q : ℂ) (p : ℤ × ℤ) :
    ‖n75_l_G k ℓ q p‖ = ‖q‖ ^ n64_E k (2 * k) (n75_c1_beta k ℓ) p := by
  rw [n75_l_G, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow]

lemma n75_l_alpha_bound (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (r : ℕ) :
    ‖1 - q‖ * ‖n75_l_alpha q k ℓ r‖ ≤ (2 * r + 1) * (2 * ‖q‖ ^ (2 * (r : ℤ) - 1)) := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have hq1 : q ≠ 1 := by rintro rfl; simp at hq
  have h := congrArg norm (n75_l_shell k ℓ hq0 hq1 r)
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ ν ∈ Icc (-(r : ℤ)) r, ‖n75_l_G k ℓ q ((r : ℤ), ν) + n75_l_G k ℓ q (-(r : ℤ) - 1, ν)‖
      ≤ 2 * ‖q‖ ^ (2 * (r : ℤ) - 1) := fun ν hν ↦ by
    have hν' : |ν| ≤ r := abs_le.2 (mem_Icc.1 hν)
    obtain ⟨e1, e2⟩ := n75_l_E_bound k ℓ h1 h2 r ν (by positivity) hν'
    refine (norm_add_le _ _).trans ?_
    rw [n75_l_G_norm, n75_l_G_norm]
    linarith [zpow_le_zpow_right_of_le_one₀ hq' hq.le e1,
      zpow_le_zpow_right_of_le_one₀ hq' hq.le e2]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, Int.card_Icc, nsmul_eq_mul]
  gcongr
  rw [show (r : ℤ) + 1 - -(r : ℤ) = ((2 * r + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  push_cast; rfl

lemma n75_l_alpha_summable (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) : Summable fun r ↦ ‖n75_l_alpha q k ℓ r‖ / ‖q‖ ^ r := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have hq1 : q ≠ 1 := by rintro rfl; simp at hq
  have h1q : 0 < ‖1 - q‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hq1))
  have hx : ‖‖q‖‖ < 1 := by rwa [norm_norm]
  have hs : Summable fun r : ℕ ↦ (2 * r + 1) * ‖q‖ ^ r := by
    have := ((summable_pow_mul_geometric_of_norm_lt_one 1 hx).mul_left 2).add
      (summable_geometric_of_lt_one hq'.le hq)
    refine this.congr fun r ↦ ?_
    simp only [pow_one]; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    (hs.mul_left (2 / (‖1 - q‖ * ‖q‖)))
  have hb := n75_l_alpha_bound k ℓ h1 h2 hq0 hq r
  have hz : ‖q‖ ^ (2 * (r : ℤ) - 1) = ‖q‖ ^ r * ‖q‖ ^ r * ‖q‖⁻¹ := by
    rw [zpow_sub₀ hq'.ne', zpow_one, show 2 * (r : ℤ) = ((2 * r : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, div_eq_mul_inv]
    ring
  rw [hz] at hb
  have hr : 0 < ‖q‖ ^ r := pow_pos hq' r
  rw [div_le_iff₀ hr, ← mul_le_mul_iff_of_pos_left h1q]
  calc ‖1 - q‖ * ‖n75_l_alpha q k ℓ r‖ ≤ _ := hb
    _ = ‖1 - q‖ * (2 / (‖1 - q‖ * ‖q‖) * ((2 * r + 1) * ‖q‖ ^ r) * ‖q‖ ^ r) := by
      field_simp

/-- `𝒩⁺_{(2k,β)}(q) = (1 − q)Σ_r (−1)ʳα_r`. -/
lemma n75_l_Nplus_eq (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) :
    n64_Nplus k (2 * k) (n75_c1_beta k ℓ) q = (1 - q) * ∑' r, (-1) ^ r * n75_l_alpha q k ℓ r := by
  have hq1 : q ≠ 1 := by rintro rfl; simp at hq
  have hq' : 0 < ‖q‖ := norm_pos_iff.2 hq0
  change ∑' p, n75_l_f k ℓ q p = _
  have hf := n75_l_f_summable k ℓ h1 h2 hq0 hq
  set B : ℕ → Finset (ℤ × ℤ) := fun R ↦ Ico (-(R : ℤ) - 1) (R + 1) ×ˢ Icc (-(R : ℤ)) R
  have hB : Tendsto B atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun R R' h ↦ ?_) (fun p ↦ ?_)
    · have : (R : ℤ) ≤ R' := by exact_mod_cast h
      exact product_subset_product (Ico_subset_Ico (by omega) (by omega))
        (Icc_subset_Icc (by omega) (by omega))
    · refine ⟨p.1.natAbs + p.2.natAbs, ?_⟩
      simp only [B, mem_product, mem_Ico, mem_Icc]
      omega
  have ht1 := hf.hasSum.comp hB
  have hs : Summable fun r ↦ (-1 : ℂ) ^ r * n75_l_alpha q k ℓ r := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      (n75_l_alpha_summable k ℓ h1 h2 hq0 hq)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact le_div_self (norm_nonneg _) (pow_pos hq' r) (pow_le_one₀ hq'.le hq.le)
  have ht2 := ((hs.hasSum.mul_left (1 - q)).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique (ht1.congr fun R ↦ ?_) ht2
  simp only [Function.comp, B]
  rw [n75_l_finite k ℓ h1 h2 hq0 hq1]

lemma n75_l_gen {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : Lovejoy.Gen q :=
  ⟨hq0, fun j hj h ↦ by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact (pow_lt_one₀ (norm_nonneg q) hq (by omega)).ne this⟩

/-- **Proposition 3.2 of Bringmann–Lovejoy–Rolen, the `F₂` half**: for `0 < |q| < 1` and
`1 ≤ ℓ ≤ k`, the averaged partial sums of `F₂(k, ℓ; q)` converge to `𝒩⁺_{(2k,β)}(q)/2`. -/
theorem n75_l_F2 (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Tendsto (n75_c1_F2avg k ℓ q) atTop (𝓝 (n64_Nplus k (2 * k) (n75_c1_beta k ℓ) q / 2)) := by
  have hG := n75_l_gen hq0 hq
  have h := QSeries.Analytic.BaileyAvg.tendsto_avg hq0 hq (n75_l_alpha q k ℓ)
    (n75_l_alpha_summable k ℓ h1 h2 hq0 hq)
  have hb : ∀ n, QSeries.Analytic.BaileyAvg.beta q (n75_l_alpha q k ℓ) n =
      N6.n6_t278_H q k ℓ 0 n := fun n ↦ by
    rw [QSeries.Analytic.BaileyAvg.beta, n75_l_pairQ hG k ℓ h1 h2 n]
  simp only [hb] at h
  rw [n75_l_Nplus_eq k ℓ h1 h2 hq0 hq, mul_div_right_comm]
  exact h

end MockTheta.N75
