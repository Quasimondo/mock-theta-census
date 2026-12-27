module

public import MockTheta.N19Hecke
public import QSeries.AppellLerch.PsiProduct
public import QSeries.Analytic.JacobiCubeEval
import Mathlib.Tactic

/-!
# v283 Lemma P395 (1): Andrews' double sums for `φ₀`, `φ₁` and for `ψ(q)φ_j(−q)`

G. E. Andrews, *The fifth and seventh order mock theta functions*, Trans. AMS 293 (1986),
(6.4) and the corrected (6.8). With `Q = q²`, `P_n = Σ_{|j|≤n} (−1)ʲq^{−3j²−j}`:

* `n77_v1_pair_one`: the Bailey pair (base `Q`) relative to `1` with
  `β_n = (−1)ⁿQ^{−n(n+1)/2}/(Q; Q)_n` (Bailey's lemma for the unit pair with `ρ₁, ρ₂ → 0`, as the
  limit `ρ → 0` of `N19.n19_hk_unit_zero`);
* `n77_v1_pair_q`: the pair relative to `Q` with `β_n = 1` and
  `α_n = Q^{2n²+n}(1 − Q^{2n+1})P_n/(1 − Q)` (Lovejoy's lattice step, then `ρ₁, ρ₂ → ∞`), and
  `n77_v1_pair_1`: the pair relative to `1` with `β_n = 1` (Agarwal–Andrews–Bressoud);
* `n77_v1_andrews_phi0`, `n77_v1_andrews_phi1`: Bailey's lemma with `ρ₁ → ∞`, `ρ₂ = −q`,
  `n → ∞`: `φ₀(q) = (−q; q²)_∞/(q²; q²)_∞·Σ_n q^{5n²+2n}(1 − q^{6n+3})P_n` and
  `φ₁(q) = (−q; q²)_∞/(q²; q²)_∞·q·Σ_n q^{5n²+4n}(1 − q^{2n+1})P_n`;
* `n77_v1_p395_one`: the two double sums for `ψ(q)φ₀(−q)`, `ψ(q)φ₁(−q)`.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.Lovejoy QSeries.Analytic MockTheta.N6 MockTheta.N19

variable {q : ℂ}

/-! ### The pair relative to `1` with `ρ₁, ρ₂ → 0` -/

/-- `α_n` of the unit pair with `ρ₁ = t`, `ρ₂ → 0`, with `tⁿ(Q/t; Q)_n = ∏_{i<n}(t − Q·Qⁱ)`. -/
def n77_v1_At (Q t : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 1 else (t; Q)_n * (1 + Q ^ n) / ∏ i ∈ range n, (t - Q * Q ^ i)

/-- `β_n` of the same pair. -/
def n77_v1_Bt (Q t : ℂ) (n : ℕ) : ℂ := 1 / ((∏ i ∈ range n, (t - Q * Q ^ i)) * (Q; Q)_n)

lemma n77_v1_prod_ne {Q : ℂ} (hQ : Gen Q) (n : ℕ) : ∏ i ∈ range n, ((0 : ℂ) - Q * Q ^ i) ≠ 0 := by
  rw [prod_ne_zero_iff]
  intro i _
  rw [zero_sub, neg_ne_zero]
  exact mul_ne_zero hQ.1 (pow_ne_zero _ hQ.1)

/-- **The pair relative to `1`** (base `Q`): `α₀ = 1`, `α_n = (1 + Qⁿ)/∏_{i<n}(−Q^{i+1})`,
`β_n = 1/(∏_{i<n}(−Q^{i+1})·(Q; Q)_n)`. -/
theorem n77_v1_pair_one {Q : ℂ} (hQ : Gen Q) :
    Bailey.IsBaileyPair 1 Q (n77_v1_At Q 0) (n77_v1_Bt Q 0) := by
  have hcont : ∀ n, ContinuousAt (fun t ↦ ∏ i ∈ range n, (t - Q * Q ^ i)) 0 := fun n ↦
    (continuous_finsetProd _ fun i _ ↦ continuous_id.sub continuous_const).continuousAt
  refine n19_hk_pair_limit (n77_v1_At Q) (n77_v1_Bt Q) (fun n ↦ ?_) (fun n ↦ ?_) ?_
  · unfold n77_v1_At
    split_ifs
    · exact continuousAt_const
    · refine ContinuousAt.div ?_ (hcont n) (n77_v1_prod_ne hQ n)
      refine ContinuousAt.mul ?_ continuousAt_const
      exact (continuous_finsetProd _ fun i _ ↦
        continuous_const.sub (continuous_id.mul continuous_const)).continuousAt
  · unfold n77_v1_Bt
    exact continuousAt_const.div ((hcont n).mul continuousAt_const)
      (mul_ne_zero (n77_v1_prod_ne hQ n) (hQ.poch_q n))
  · set S : Set ℂ := {0} ∪ Set.range (fun i : ℕ ↦ Q * Q ^ i)
    have hS : S.Countable := (Set.countable_singleton 0).union (Set.countable_range _)
    refine (n19_hk_frequently hS).mono fun t ht ↦ ?_
    have ht0 : t ≠ 0 := fun h ↦ ht (Or.inl h)
    have hP : ∀ n, ∏ i ∈ range n, (t - Q * Q ^ i) ≠ 0 := fun n ↦ by
      rw [prod_ne_zero_iff]
      intro i _ h
      exact ht (Or.inr ⟨i, (sub_eq_zero.1 h).symm⟩)
    have hpow : ∀ n, (Q * t⁻¹; Q)_n * t ^ n = ∏ i ∈ range n, (t - Q * Q ^ i) :=
      n19_hk_div_poch_mul_pow ht0 Q
    have hcp : ∀ k, (Q * t⁻¹; Q)_k ≠ 0 := fun k h ↦ hP k (by rw [← hpow, h, zero_mul])
    have h := n19_hk_unit_zero (ρ := t) (c := Q * t⁻¹) hQ.1 ht0 (by field_simp) hQ.poch_q hcp
    refine n19_hk_pair_congr h (fun n ↦ ?_) (fun n ↦ ?_)
    · unfold n77_v1_At
      split_ifs
      · rfl
      · rw [← hpow, mul_comm (t ^ n)]
    · unfold n77_v1_Bt
      rw [← hpow, mul_comm _ (t ^ n)]

/-! ### The pairs with `β = 1` -/

/-- `P_n = Σ_{|j|≤n} (−1)ʲq^{−3j²−j}`. -/
def n77_v1_P (q : ℂ) (n : ℕ) : ℂ := ∑ j ∈ Icc (-(n : ℤ)) n, (-1) ^ j * q ^ (-(3 * j ^ 2 + j))

lemma n77_v1_prod_zero (Q : ℂ) (n : ℕ) :
    ∏ i ∈ range n, ((0 : ℂ) - Q * Q ^ i) = (-1) ^ n * Q ^ n.choose 2 * Q ^ n := by
  rw [← n19_hk_prod_neg_pow, show Q ^ n = ∏ _i ∈ range n, Q by simp, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by ring

lemma n77_v1_At_div (hq0 : q ≠ 0) (j : ℕ) :
    n77_v1_At (q ^ 2) 0 j / (q ^ 2) ^ j ^ 2 =
      αsym (fun ν : ℤ ↦ (-1) ^ ν * q ^ (-(3 * ν ^ 2 + ν))) j := by
  rcases j with _ | m
  · simp [n77_v1_At, αsym]
  · simp only [n77_v1_At, αsym, Nat.add_one_ne_zero, ↓reduceIte]
    generalize m + 1 = j
    have hc : j ^ 2 = 2 * j.choose 2 + j := (n19_hk_two_choose j).symm
    set c := j.choose 2
    have e1 : (-(3 * (j : ℤ) ^ 2 + j)) = -((6 * c + 4 * j : ℕ) : ℤ) := by
      have : ((j ^ 2 : ℕ) : ℤ) = ((2 * c + j : ℕ) : ℤ) := by rw [hc]
      push_cast at this ⊢; linear_combination (-3) * this
    have e2 : (-(3 * (-(j : ℤ)) ^ 2 + -(j : ℤ))) = -((6 * c + 2 * j : ℕ) : ℤ) := by
      have : ((j ^ 2 : ℕ) : ℤ) = ((2 * c + j : ℕ) : ℤ) := by rw [hc]
      push_cast at this ⊢; linear_combination (-3) * this
    have e3 : ((-1 : ℂ)) ^ (-(j : ℤ)) = (-1) ^ j := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
    simp only [qPochhammer_zero_fst, n77_v1_prod_zero, e1, e2, e3, zpow_neg, zpow_natCast,
      one_mul, zpow_natCast]
    rw [hc]
    rcases neg_one_pow_eq_or ℂ j with h | h <;> rw [h] <;> field_simp <;> ring

lemma n77_v1_sum_At (hq0 : q ≠ 0) (n : ℕ) :
    ∑ j ∈ range (n + 1), n77_v1_At (q ^ 2) 0 j / (q ^ 2) ^ j ^ 2 = n77_v1_P q n := by
  rw [n77_v1_P, ← sum_αsym_Icc]
  exact sum_congr rfl fun j _ ↦ n77_v1_At_div hq0 j

/-- **The pair relative to `Q = q²` with `β = 1`**:
`α_n = Q^{2n²+n}(1 − Q^{2n+1})P_n/(1 − Q)`. -/
theorem n77_v1_pair_q (hq0 : q ≠ 0) (hQ : Gen (q ^ 2)) :
    Bailey.IsBaileyPair (q ^ 2) (q ^ 2) (fun n ↦ (q ^ 2) ^ n * (q ^ 2) ^ (n ^ 2) *
      ((q ^ 2) ^ (n ^ 2) * (1 - (q ^ 2) ^ (2 * n + 1)) / (1 - q ^ 2) * n77_v1_P q n))
      (fun _ ↦ 1) := by
  have hl := lattice hQ _ _ (n77_v1_pair_one hQ)
  have hlim := Bailey.qBaileyLemma_limit (h := hl)
    (α' := fun n ↦ (q ^ 2) ^ n * (q ^ 2) ^ (n ^ 2) *
      ((q ^ 2) ^ (n ^ 2) * (1 - (q ^ 2) ^ (2 * n + 1)) / (1 - q ^ 2) * n77_v1_P q n))
    (β' := fun _ ↦ (1 : ℂ)) (hqpoc := fun k ↦ isUnit_iff_ne_zero.mpr (hQ.poch_q k))
    (haqpoc := fun k ↦ isUnit_iff_ne_zero.mpr (hQ.poch_qq k))
    (hα' := fun n ↦ by rw [n77_v1_sum_At hq0])
  refine hlim fun n ↦ ?_
  set Q := q ^ 2
  have hb := n19_hk_qbin hQ.poch_q n
  rw [← hb]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [bInv_of_ne (hQ.poch_q _), n77_v1_Bt, n77_v1_prod_zero]
  have hc : j ^ 2 = 2 * j.choose 2 + j := (n19_hk_two_choose j).symm
  rw [hc]
  have h1 := hQ.poch_q j
  have h2 := hQ.poch_q (n - j)
  have h3 : Q ≠ 0 := hQ.1
  rcases neg_one_pow_eq_or ℂ j with h | h <;> rw [h] <;> field_simp <;> ring

/-- **The pair relative to `1` with `β = 1`** (base `Q = q²`). -/
theorem n77_v1_pair_1 (hq0 : q ≠ 0) (hQ : Gen (q ^ 2)) :
    Bailey.IsBaileyPair 1 (q ^ 2) (aabα (q ^ 2) fun n ↦ (q ^ 2) ^ n * (q ^ 2) ^ (n ^ 2) *
      ((q ^ 2) ^ (n ^ 2) * (1 - (q ^ 2) ^ (2 * n + 1)) / (1 - q ^ 2) * n77_v1_P q n))
      (fun _ ↦ 1) :=
  aab hQ _ _ (n77_v1_pair_q hq0 hQ)

/-! ### The limit `n → ∞` -/

/-- The limit `n → ∞` of a relation of the shape of Bailey's lemma with `ρ₁ → ∞`, `ρ₂` finite:
if `Σ_{j≤n} u_j/(Q; Q)_{n−j} = (c; Q)_n·Σ_{r≤n} v_r/((Q; Q)_{n−r}(A; Q)_{n+r})` for all `n`,
then `Σu = (c; Q)_∞/(A; Q)_∞·Σv`. -/
theorem n77_v1_lim {Q c A : ℂ} (hQ : ‖Q‖ < 1) (hA : ‖A‖ ≤ ‖Q‖) (u v : ℕ → ℂ)
    (hu : Summable fun j ↦ ‖u j‖) (hv : Summable fun r ↦ ‖v r‖)
    (h : ∀ n, ∑ j ∈ range (n + 1), u j / (Q; Q)_(n - j) =
      (c; Q)_n * ∑ r ∈ range (n + 1), v r / ((Q; Q)_(n - r) * (A; Q)_(n + r))) :
    ∑' j, u j = (c; Q)_∞ / (A; Q)_∞ * ∑' r, v r := by
  set c0 : ℝ := qPochhammerInf ‖Q‖ ‖Q‖
  have hc0 : 0 < c0 := qPochhammerInf_norm_pos hQ
  have hqp : ∀ k, c0 ≤ ‖(Q; Q)_k‖ := fun k ↦ n19_hk_poch_lower hQ le_rfl k
  have hap : ∀ k, c0 ≤ ‖(A; Q)_k‖ := fun k ↦ n19_hk_poch_lower hQ hA k
  have hq1 : (Q; Q)_∞ ≠ 0 := qPochhammerInf_self_ne_zero hQ
  have ha1 : (A; Q)_∞ ≠ 0 := fun h0 ↦ by
    have := norm_qPochhammerInf_ge_of_norm_le hQ hA; rw [h0, norm_zero] at this; linarith
  have hsub : ∀ j : ℕ, Tendsto (fun n : ℕ ↦ n - j) atTop atTop := fun j ↦
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + j, fun n hn ↦ by omega⟩
  have hadd : ∀ j : ℕ, Tendsto (fun n : ℕ ↦ n + j) atTop atTop := fun j ↦
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hL : Tendsto (fun n ↦ ∑' j, if j ≤ n then u j / (Q; Q)_(n - j) else 0) atTop
      (𝓝 (∑' j, u j / (Q; Q)_∞)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j ↦ ‖u j‖ / c0) (hu.div_const c0)
      (fun j ↦ ?_) (Eventually.of_forall fun n j ↦ ?_)
    · have h1 : Tendsto (fun n ↦ u j / (Q; Q)_(n - j)) atTop (𝓝 (u j / (Q; Q)_∞)) :=
        tendsto_const_nhds.div ((tendsto_qPochhammer_qPochhammerInf Q hQ).comp (hsub j)) hq1
      exact h1.congr' ((eventually_ge_atTop j).mono fun n hn ↦ by simp [hn])
    · split_ifs
      · rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hc0 (hqp _)
      · rw [norm_zero]; positivity
  have hR : Tendsto (fun n ↦ (c; Q)_n * ∑' r, if r ≤ n then
      v r / ((Q; Q)_(n - r) * (A; Q)_(n + r)) else 0) atTop
      (𝓝 ((c; Q)_∞ * ∑' r, v r / ((Q; Q)_∞ * (A; Q)_∞))) := by
    refine (tendsto_qPochhammer_qPochhammerInf c hQ).mul ?_
    refine tendsto_tsum_of_dominated_convergence (bound := fun r ↦ ‖v r‖ / (c0 * c0))
      (hv.div_const (c0 * c0)) (fun r ↦ ?_) (Eventually.of_forall fun n r ↦ ?_)
    · have h1 : Tendsto (fun n ↦ v r / ((Q; Q)_(n - r) * (A; Q)_(n + r))) atTop
          (𝓝 (v r / ((Q; Q)_∞ * (A; Q)_∞))) :=
        tendsto_const_nhds.div (((tendsto_qPochhammer_qPochhammerInf Q hQ).comp (hsub r)).mul
          ((tendsto_qPochhammer_qPochhammerInf A hQ).comp (hadd r))) (mul_ne_zero hq1 ha1)
      exact h1.congr' ((eventually_ge_atTop r).mono fun n hn ↦ by simp [hn])
    · split_ifs
      · rw [norm_div]
        refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
        rw [norm_mul]
        exact mul_le_mul (hqp _) (hap _) hc0.le (norm_nonneg _)
      · rw [norm_zero]; positivity
  have heq : ∀ n, (∑' j, if j ≤ n then u j / (Q; Q)_(n - j) else 0) =
      (c; Q)_n * ∑' r, if r ≤ n then v r / ((Q; Q)_(n - r) * (A; Q)_(n + r)) else 0 := by
    intro n
    have hz : ∀ j, j ∉ range (n + 1) → ¬j ≤ n := fun j hj ↦ by rw [mem_range] at hj; omega
    have hp : ∀ j, j ∈ range (n + 1) → j ≤ n := fun j hj ↦ by rw [mem_range] at hj; omega
    have e1 : (∑' j, if j ≤ n then u j / (Q; Q)_(n - j) else 0) =
        ∑ j ∈ range (n + 1), u j / (Q; Q)_(n - j) := by
      rw [tsum_eq_sum (s := range (n + 1)) (fun j hj ↦ by simp [hz j hj])]
      exact sum_congr rfl fun j hj ↦ by simp [hp j hj]
    have e2 : (∑' r, if r ≤ n then v r / ((Q; Q)_(n - r) * (A; Q)_(n + r)) else 0) =
        ∑ r ∈ range (n + 1), v r / ((Q; Q)_(n - r) * (A; Q)_(n + r)) := by
      rw [tsum_eq_sum (s := range (n + 1)) (fun j hj ↦ by simp [hz j hj])]
      exact sum_congr rfl fun j hj ↦ by simp [hp j hj]
    rw [e1, e2, h n]
  have hfin := tendsto_nhds_unique hL (hR.congr fun n ↦ (heq n).symm)
  rw [tsum_div_const, tsum_div_const] at hfin
  field_simp at hfin
  rw [div_mul_eq_mul_div, eq_div_iff ha1]
  linear_combination hfin

/-! ### Andrews' (6.4) for `φ₀` -/

lemma n77_v1_term (hq0 : q ≠ 0) (e : ℕ) (n : ℕ) :
    q ^ e * n77_v1_P q n = ∑ j ∈ Icc (-(n : ℤ)) n, (-1) ^ j * q ^ ((e : ℤ) - 3 * j ^ 2 - j) := by
  rw [n77_v1_P, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [show (e : ℤ) - 3 * j ^ 2 - j = e + -(3 * j ^ 2 + j) by ring, zpow_add₀ hq0, zpow_natCast]
  ring

lemma n77_v1_summable_E (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (E : ℕ → ℤ)
    (hE : ∀ n : ℕ, ∀ j ∈ Icc (-(n : ℤ)) n, (n : ℤ) ≤ E n - 3 * j ^ 2 - j) (w : ℕ → ℂ)
    (hw : ∀ n, ‖w n‖ ≤ 2) :
    Summable fun n : ℕ ↦ ∑ j ∈ Icc (-(n : ℤ)) n, ‖(-1) ^ j * q ^ (E n - 3 * j ^ 2 - j) * w n‖ := by
  refine n19_hk_summable_card hq _ _ (fun n ↦ ?_) (fun n i ↦ norm_nonneg _) (fun n j hj ↦ ?_)
  · rw [Int.card_Icc]; omega
  · rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, mul_comm]
    exact mul_le_mul (hw n) (n19_hk_norm_zpow_le hq0 hq (hE n j hj)) (norm_nonneg _)
      (by norm_num)

lemma n77_v1_E0 (n : ℕ) : ∀ j ∈ Icc (-(n : ℤ)) n,
    (n : ℤ) ≤ (5 * (n : ℤ) ^ 2 + 2 * n) - 3 * j ^ 2 - j := fun j hj ↦ by
  rw [mem_Icc] at hj; nlinarith [hj.1, hj.2]

lemma n77_v1_E1 (n : ℕ) : ∀ j ∈ Icc (-(n : ℤ)) n,
    (n : ℤ) ≤ (5 * (n : ℤ) ^ 2 + 4 * n) - 3 * j ^ 2 - j := fun j hj ↦ by
  rw [mem_Icc] at hj; nlinarith [hj.1, hj.2]

/-- Summability of `Σ_n Σ_{|j|≤n} (−1)ʲq^{E_n−3j²−j}w_n` from that of the norms. -/
lemma n77_v1_summable_of_norm {f : ℕ → ℤ → ℂ}
    (h : Summable fun n : ℕ ↦ ∑ j ∈ Icc (-(n : ℤ)) n, ‖f n j‖) :
    Summable fun n : ℕ ↦ ∑ j ∈ Icc (-(n : ℤ)) n, f n j :=
  Summable.of_norm_bounded h fun _ ↦ norm_sum_le _ _

lemma n77_v1_one_sub_ne (hQ : Gen (q ^ 2)) (k : ℕ) : (1 : ℂ) - (q ^ 2) ^ (k + 1) ≠ 0 :=
  sub_ne_zero.mpr (hQ.2 _ (by omega)).symm

/-- **Andrews (1986) (6.4)**: for `0 < |q| < 1`,
`φ₀(q) = (−q; q²)_∞/(q²; q²)_∞·Σ_{n≥0} Σ_{|j|≤n} (−1)ʲq^{5n²+2n−3j²−j}(1 − q^{6n+3})`. -/
theorem n77_v1_andrews_phi0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n6_c101_phi0 q = (-q; q ^ 2)_∞ / (q ^ 2; q ^ 2)_∞ * ∑' n : ℕ, ∑ j ∈ Icc (-(n : ℤ)) n,
      (-1) ^ j * q ^ (5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j) * (1 - q ^ (6 * n + 3)) := by
  have hQn : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hQ : Gen (q ^ 2) := n19_hk_gen (pow_ne_zero 2 hq0) hQn
  set Q := q ^ 2 with hQdef
  have hQ1 : (1 : ℂ) - Q ≠ 0 := by simpa using n77_v1_one_sub_ne hQ 0
  have hcp : ∀ k, (-q; Q)_k ≠ 0 := n19_hk_poch_ne hQn.le (by rwa [norm_neg])
  set α'' : ℕ → ℂ := fun n ↦ Q ^ n * Q ^ (n ^ 2) *
      (Q ^ (n ^ 2) * (1 - Q ^ (2 * n + 1)) / (1 - Q) * n77_v1_P q n) with hα''
  have hpair := n19_hk_step_inf (a := 1) (q := Q) (ρ := -q) (c := -q) hQ.1 (neg_ne_zero.2 hq0)
    (by rw [hQdef]; ring) hQ.poch_q (by simpa using hQ.poch_q) hcp _ _ (n77_v1_pair_1 hq0 hQ)
  -- the two sides
  set G : ℕ → ℂ := fun n ↦ ∑ j ∈ Icc (-(n : ℤ)) n,
    (-1) ^ j * q ^ (5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j) * 1 with hG
  set K : ℕ → ℂ := fun n ↦ ∑ j ∈ Icc (-(n : ℤ)) n,
    (-1) ^ j * q ^ (5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j) * q ^ (6 * n + 3) with hK
  set K' : ℕ → ℂ := fun n ↦ if n = 0 then 0 else K (n - 1) with hK'
  have hGn := n77_v1_summable_E hq0 hq _ n77_v1_E0 (fun _ ↦ 1) (fun _ ↦ by norm_num)
  have hKn := n77_v1_summable_E hq0 hq _ n77_v1_E0 (fun n ↦ q ^ (6 * n + 3))
    (fun n ↦ n19_hk_norm_pow_le hq _)
  have hGs : Summable fun n ↦ ‖G n‖ := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_sum_le _ _) hGn
  have hKs : Summable fun n ↦ ‖K n‖ := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_sum_le _ _) hKn
  have hK's : Summable fun n ↦ ‖K' n‖ := (summable_nat_add_iff 1).mp (by simpa [hK'] using hKs)
  -- `α'_r = G_r − K'_r`
  have hv : ∀ r : ℕ, (-1) ^ r * Q ^ r.choose 2 * (-q; Q)_r * (-q) ^ r / (-q; Q)_r *
      aabα Q α'' r = G r - K' r := by
    intro r
    have hc : (-1) ^ r * Q ^ r.choose 2 * (-q; Q)_r * (-q) ^ r / (-q; Q)_r = q ^ r ^ 2 := by
      have := hcp r
      rw [hQdef] at this ⊢
      rw [neg_pow q r, ← n19_hk_two_choose r]
      rcases neg_one_pow_eq_or ℂ r with h | h <;> rw [h] <;> field_simp <;> ring
    rw [hc]
    rcases r with _ | m
    · simp only [aabα, hα'', hG, hK', ↓reduceIte, sub_zero]
      rw [show (0 : ℕ) ^ 2 = 0 by norm_num]
      simp only [pow_zero, one_mul, mul_zero, zero_add, pow_one, CharP.cast_eq_zero,
        neg_zero, mul_one]
      rw [div_self hQ1, one_mul, n77_v1_P]
      simp
    · have h1 := n77_v1_one_sub_ne hQ (2 * m + 2)
      have h2 := n77_v1_one_sub_ne hQ (2 * m)
      have t1 := n77_v1_term hq0 (5 * (m + 1) ^ 2 + 2 * (m + 1)) (m + 1)
      have t2 := n77_v1_term hq0 (5 * m ^ 2 + 2 * m + 6 * m + 3) m
      simp only [aabα, hα'', hK', Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by ring]
      have eG : G (m + 1) = q ^ (5 * (m + 1) ^ 2 + 2 * (m + 1)) * n77_v1_P q (m + 1) := by
        rw [t1, hG]; refine sum_congr rfl fun j _ ↦ ?_; push_cast; ring_nf
      have eK : K m = q ^ (5 * m ^ 2 + 2 * m + 6 * m + 3) * n77_v1_P q m := by
        rw [t2, hK]; refine sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, ← zpow_natCast q (6 * m + 3), ← zpow_add₀ hq0]; push_cast; ring_nf
      have hq2 : (1 : ℂ) - q ^ 2 ≠ 0 := hQ1
      rw [eG, eK, hQdef]
      field_simp
      ring
  -- `u_j = q^{j²}(−q; q²)_j`
  have hu : ∀ j : ℕ, (-1) ^ j * Q ^ j.choose 2 * (-q; Q)_j * (-q) ^ j =
      q ^ j ^ 2 * (-q; q ^ 2)_j := by
    intro j
    rw [hQdef, neg_pow q j, ← n19_hk_two_choose j]
    rcases neg_one_pow_eq_or ℂ j with h | h <;> rw [h] <;> ring
  have hus : Summable fun j : ℕ ↦ ‖(-1) ^ j * Q ^ j.choose 2 * (-q; Q)_j * (-q) ^ j‖ := by
    simp only [hu]
    have := n19_hk_summable_beta (a := 1) hq (by simp)
      (b := fun j ↦ (-q; q ^ 2)_j) (fun j ↦ norm_qPochhammer_le (-q) hQn j)
    simpa using this
  have hvs : Summable fun r ↦ ‖G r - K' r‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ norm_sub_le _ _) (hGs.add hK's)
  have hlim := n77_v1_lim (c := -q) hQn le_rfl _ (fun r ↦ G r - K' r) hus hvs (fun n ↦ by
    have h1 := hpair n
    simp only [one_mul, bInv_of_ne (hQ.poch_q _), mul_one] at h1
    have h2 := hcp n
    calc ∑ j ∈ range (n + 1), (-1) ^ j * Q ^ j.choose 2 * (-q; Q)_j * (-q) ^ j / (Q; Q)_(n - j)
        = (-q; Q)_n * ∑ j ∈ range (n + 1), (-1) ^ j * Q ^ j.choose 2 * (-q; Q)_j * (-q) ^ j /
          ((-q; Q)_n * (Q; Q)_(n - j)) := by
          rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
          have := hQ.poch_q (n - j)
          field_simp
      _ = _ := by
          rw [h1]; congr 1; refine sum_congr rfl fun r _ ↦ ?_
          rw [← hv r]; ring)
  have hK'0 : ∑' n, K' n = ∑' n, K n := by
    rw [(hK's.of_norm).tsum_eq_zero_add]
    simp [hK']
  have hfin : ∑' r, (G r - K' r) = ∑' n : ℕ, ∑ j ∈ Icc (-(n : ℤ)) n,
      (-1) ^ j * q ^ (5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j) * (1 - q ^ (6 * n + 3)) := by
    rw [(hGs.of_norm).tsum_sub (hK's.of_norm), hK'0, ← (hGs.of_norm).tsum_sub (hKs.of_norm)]
    refine tsum_congr fun n ↦ ?_
    simp only [hG, hK, ← sum_sub_distrib, mul_sub]
  rw [← hfin, ← hlim, n6_c101_phi0]
  exact tsum_congr fun j ↦ (hu j).symm

/-! ### The corrected (6.8) for `φ₁` -/

/-- **Andrews (1986) (6.8), corrected**: for `0 < |q| < 1`,
`φ₁(q) = (−q; q²)_∞/(q²; q²)_∞·q·Σ_{n≥0} Σ_{|j|≤n} (−1)ʲq^{5n²+4n−3j²−j}(1 − q^{2n+1})`
(Andrews prints it without the factor `q` and with `1 + q^{2n+1}`). -/
theorem n77_v1_andrews_phi1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n6_c101_phi1 q = (-q; q ^ 2)_∞ / (q ^ 2; q ^ 2)_∞ * q * ∑' n : ℕ, ∑ j ∈ Icc (-(n : ℤ)) n,
      (-1) ^ j * q ^ (5 * (n : ℤ) ^ 2 + 4 * n - 3 * j ^ 2 - j) * (1 - q ^ (2 * n + 1)) := by
  have hQn : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hQ : Gen (q ^ 2) := n19_hk_gen (pow_ne_zero 2 hq0) hQn
  set Q := q ^ 2 with hQdef
  have hQ1 : (1 : ℂ) - Q ≠ 0 := by simpa using n77_v1_one_sub_ne hQ 0
  have hq1 : (1 : ℂ) - q ≠ 0 := fun h ↦ hQ1 (by
    rw [hQdef, show (1 : ℂ) - q ^ 2 = (1 - q) * (1 + q) by ring, h, zero_mul])
  have hq1' : (1 : ℂ) + q ≠ 0 := fun h ↦ hQ1 (by
    rw [hQdef, show (1 : ℂ) - q ^ 2 = (1 - q) * (1 + q) by ring, h, mul_zero])
  have hcp0 : ∀ k, (-q; Q)_k ≠ 0 := n19_hk_poch_ne hQn.le (by rwa [norm_neg])
  have hcp : ∀ k, (-q * Q; Q)_k ≠ 0 := n19_hk_poch_ne hQn.le (by
    rw [norm_mul, norm_neg]; nlinarith [norm_nonneg q, norm_nonneg Q])
  have hpair := n19_hk_step_inf (a := Q) (q := Q) (ρ := -q) (c := -q * Q) hQ.1
    (neg_ne_zero.2 hq0) (by rw [hQdef]; ring) hQ.poch_q hQ.poch_qq hcp _ _
    (n77_v1_pair_q hq0 hQ)
  set G : ℕ → ℂ := fun n ↦ ∑ j ∈ Icc (-(n : ℤ)) n,
    (-1) ^ j * q ^ (5 * (n : ℤ) ^ 2 + 4 * n - 3 * j ^ 2 - j) * 1 with hG
  set K : ℕ → ℂ := fun n ↦ ∑ j ∈ Icc (-(n : ℤ)) n,
    (-1) ^ j * q ^ (5 * (n : ℤ) ^ 2 + 4 * n - 3 * j ^ 2 - j) * q ^ (2 * n + 1) with hK
  have hGn := n77_v1_summable_E hq0 hq _ n77_v1_E1 (fun _ ↦ 1) (fun _ ↦ by norm_num)
  have hKn := n77_v1_summable_E hq0 hq _ n77_v1_E1 (fun n ↦ q ^ (2 * n + 1))
    (fun n ↦ n19_hk_norm_pow_le hq _)
  have hGs : Summable fun n ↦ ‖G n‖ := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_sum_le _ _) hGn
  have hKs : Summable fun n ↦ ‖K n‖ := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_sum_le _ _) hKn
  have hv : ∀ r : ℕ, (-1) ^ r * Q ^ r.choose 2 * (-q; Q)_r * (-q * Q) ^ r / (-q * Q; Q)_r *
      (Q ^ r * Q ^ (r ^ 2) * (Q ^ (r ^ 2) * (1 - Q ^ (2 * r + 1)) / (1 - Q) * n77_v1_P q r)) =
      (1 - q)⁻¹ * (G r - K r) := by
    intro r
    have hrat : (-q; Q)_r * (1 + q ^ (2 * r + 1)) = (1 + q) * (-q * Q; Q)_r := by
      have e1 := qPochhammer_succ' (a := -q) (q := Q) (n := r)
      have e2 := qPochhammer_succ (a := -q) (q := Q) (n := r)
      rw [e1, hQdef] at e2
      rw [hQdef]
      linear_combination e2
    have hodd : (1 : ℂ) + q ^ (2 * r + 1) ≠ 0 := by
      intro h
      have : ‖q ^ (2 * r + 1)‖ = 1 := by rw [show q ^ (2 * r + 1) = -1 by linear_combination h,
        norm_neg, norm_one]
      rw [norm_pow] at this
      exact absurd this (pow_lt_one₀ (norm_nonneg q) hq (by omega)).ne
    have hP : (-q; Q)_r = (1 + q) * (-q * Q; Q)_r / (1 + q ^ (2 * r + 1)) := by
      rw [eq_div_iff hodd, hrat]
    have t1 := n77_v1_term hq0 (5 * r ^ 2 + 4 * r) r
    have t2 := n77_v1_term hq0 (5 * r ^ 2 + 4 * r + (2 * r + 1)) r
    have eG : G r = q ^ (5 * r ^ 2 + 4 * r) * n77_v1_P q r := by
      rw [t1, hG]; refine sum_congr rfl fun j _ ↦ ?_; push_cast; ring_nf
    have eK : K r = q ^ (5 * r ^ 2 + 4 * r + (2 * r + 1)) * n77_v1_P q r := by
      rw [t2, hK]; refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, ← zpow_natCast q (2 * r + 1), ← zpow_add₀ hq0]; push_cast; ring_nf
    have h3 := hcp r
    have hc : r ^ 2 = 2 * r.choose 2 + r := (n19_hk_two_choose r).symm
    rw [eG, eK, hP, hQdef]
    rw [hQdef] at h3
    have hQ1' : (1 : ℂ) - q ^ 2 ≠ 0 := hQ1
    generalize (-q * q ^ 2; q ^ 2)_r = D at h3 ⊢
    rw [hc, neg_mul, neg_pow (q * q ^ 2) r]
    rcases neg_one_pow_eq_or ℂ r with h | h <;> rw [h] <;> field_simp <;> ring
  have hu : ∀ j : ℕ, (-1) ^ j * Q ^ j.choose 2 * (-q; Q)_j * (-q * Q) ^ j =
      q ^ j ^ 2 * (q ^ (2 * j) * (-q; q ^ 2)_j) := by
    intro j
    rw [hQdef, neg_mul, neg_pow (q * q ^ 2) j, ← n19_hk_two_choose j]
    rcases neg_one_pow_eq_or ℂ j with h | h <;> rw [h] <;> ring
  have hus : Summable fun j : ℕ ↦ ‖(-1) ^ j * Q ^ j.choose 2 * (-q; Q)_j * (-q * Q) ^ j‖ := by
    simp only [hu]
    have := n19_hk_summable_beta (a := 1) hq (by simp)
      (b := fun j ↦ q ^ (2 * j) * (-q; q ^ 2)_j) (C := Real.exp (‖-q‖ / (1 - ‖q ^ 2‖)))
      (fun j ↦ by
        rw [norm_mul, norm_pow]
        calc ‖q‖ ^ (2 * j) * ‖(-q; q ^ 2)_j‖ ≤ 1 * Real.exp (‖-q‖ / (1 - ‖q ^ 2‖)) := by
              gcongr
              · exact pow_le_one₀ (norm_nonneg q) hq.le
              · exact norm_qPochhammer_le (-q) hQn j
          _ = _ := one_mul _)
    simpa using this
  have hvs : Summable fun r ↦ ‖(1 - q)⁻¹ * (G r - K r)‖ := by
    simp only [norm_mul]
    exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ norm_sub_le _ _)
      (hGs.add hKs)).mul_left _
  have hA : ‖Q * Q‖ ≤ ‖Q‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hQn.le
  have hlim := n77_v1_lim (c := -q * Q) hQn hA _ (fun r ↦ (1 - q)⁻¹ * (G r - K r)) hus hvs
    (fun n ↦ by
      have h1 := hpair n
      simp only [bInv_of_ne (hQ.poch_q _), bInv_of_ne (hQ.poch_qq _), mul_one] at h1
      have h2 := hcp n
      calc ∑ j ∈ range (n + 1), (-1) ^ j * Q ^ j.choose 2 * (-q; Q)_j * (-q * Q) ^ j /
            (Q; Q)_(n - j)
          = (-q * Q; Q)_n * ∑ j ∈ range (n + 1), (-1) ^ j * Q ^ j.choose 2 * (-q; Q)_j *
            (-q * Q) ^ j / ((-q * Q; Q)_n * (Q; Q)_(n - j)) := by
            rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
            have := hQ.poch_q (n - j)
            generalize (-q * Q; Q)_n = D at h2 ⊢
            field_simp
        _ = _ := by
            rw [h1]; congr 1; refine sum_congr rfl fun r _ ↦ ?_
            rw [← hv r]; ring)
  have hq1inf : (-q; Q)_∞ = (1 + q) * (-q * Q; Q)_∞ := by
    rw [qPochhammerInf_eq_one_sub_mul _ hQn]; ring
  have hQinf : (Q; Q)_∞ = (1 - Q) * (Q * Q; Q)_∞ := qPochhammerInf_eq_one_sub_mul _ hQn
  have hQQ : (Q * Q; Q)_∞ ≠ 0 := fun h0 ↦ by
    have := norm_qPochhammerInf_ge_of_norm_le hQn hA
    rw [h0, norm_zero] at this; linarith [qPochhammerInf_norm_pos hQn]
  have hphi : n6_c101_phi1 q = q * ∑' j : ℕ,
      (-1) ^ j * Q ^ j.choose 2 * (-q; Q)_j * (-q * Q) ^ j := by
    rw [n6_c101_phi1, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    simp only [hu]
    ring
  have hsum : ∑' r, (1 - q)⁻¹ * (G r - K r) = (1 - q)⁻¹ * ∑' n : ℕ, ∑ j ∈ Icc (-(n : ℤ)) n,
      (-1) ^ j * q ^ (5 * (n : ℤ) ^ 2 + 4 * n - 3 * j ^ 2 - j) * (1 - q ^ (2 * n + 1)) := by
    rw [tsum_mul_left]
    congr 1
    refine tsum_congr fun n ↦ ?_
    simp only [hG, hK, ← sum_sub_distrib, mul_sub]
  rw [hphi, hlim, hsum, hq1inf, hQinf]
  have hQ1' : (1 : ℂ) - q ^ 2 ≠ 0 := hQ1
  rw [hQdef] at hQQ ⊢
  field_simp
  ring

/-! ### (1): the double sums for `ψ(q)φ₀(−q)`, `ψ(q)φ₁(−q)` -/

lemma n77_v1_neg_zpow (hq0 : q ≠ 0) (E : ℤ) (n : ℕ) (h : Even (E - n)) :
    (-q) ^ E = (-1) ^ n * q ^ E := by
  rw [show E = (E - n) + n by ring, zpow_add₀ (neg_ne_zero.2 hq0), zpow_add₀ hq0, h.neg_zpow,
    zpow_natCast, zpow_natCast, neg_pow]
  ring

lemma n77_v1_even0 (n : ℕ) (j : ℤ) : Even ((5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j) - n) := by
  rw [show (5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j) - n =
    (n : ℤ) * (n + 1) - j * (j + 1) + 2 * (2 * n ^ 2 - j ^ 2) by ring]
  exact ((Int.even_mul_succ_self _).sub (Int.even_mul_succ_self _)).add (even_two_mul _)

lemma n77_v1_even1 (n : ℕ) (j : ℤ) : Even ((5 * (n : ℤ) ^ 2 + 4 * n - 3 * j ^ 2 - j) - n) := by
  rw [show (5 * (n : ℤ) ^ 2 + 4 * n - 3 * j ^ 2 - j) - n =
    (n : ℤ) * (n + 1) - j * (j + 1) + 2 * (2 * n ^ 2 + n - j ^ 2) by ring]
  exact ((Int.even_mul_succ_self _).sub (Int.even_mul_succ_self _)).add (even_two_mul _)

/-- **v283 Lemma P395 (1)**: for `0 < |q| < 1`, with `ψ(q) = Σ_{k≥0} q^{k(k+1)/2}`,
`ψ(q)φ₀(−q) = Σ_{n≥0} Σ_{|j|≤n} (−1)^{n+j}q^{5n²+2n−3j²−j}(1 + q^{6n+3})`,
`ψ(q)φ₁(−q) = Σ_{n≥0} Σ_{|j|≤n} (−1)^{n+j+1}q^{5n²+4n+1−3j²−j}(1 + q^{2n+1})`; and the two
Andrews identities at `+q` behind them, `n77_v1_andrews_phi0` ((6.4)) and
`n77_v1_andrews_phi1` (the corrected (6.8): factor `q` and `1 − q^{2n+1}`).

Scope: `φ₀`, `φ₁` are `N6.n6_c101_phi0`, `N6.n6_c101_phi1` (so `φ₀(−q)` is
`n6_c101_phi0 (−q) = Σ(−1)ⁿq^{n²}(q; q²)_n`); `q ≠ 0` is assumed (the text has `|q| < 1`).
Proved by the route of the text: the Bailey pairs of Andrews' Theorem 4 and Lemma 7 (here
derived from the unit pair by Bailey's lemma with `ρ₁, ρ₂ → 0`, Lovejoy's lattice step,
`ρ₁, ρ₂ → ∞` and the Agarwal–Andrews–Bressoud step), Bailey's lemma with `ρ₁ → ∞`, `ρ₂ = −q`
(`N19.n19_hk_step_inf`), `n → ∞` (`n77_v1_lim`), and Gauss' product for `ψ`.
[formalises: v283 Lemma P395 (1)] -/
theorem n77_v1_p395_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' k : ℕ, q ^ (k * (k + 1) / 2)) * n6_c101_phi0 (-q) =
      ∑' n : ℕ, ∑ j ∈ Icc (-(n : ℤ)) n, (-1) ^ ((n : ℤ) + j) *
        q ^ (5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j) * (1 + q ^ (6 * n + 3)) ∧
    (∑' k : ℕ, q ^ (k * (k + 1) / 2)) * n6_c101_phi1 (-q) =
      ∑' n : ℕ, ∑ j ∈ Icc (-(n : ℤ)) n, (-1) ^ ((n : ℤ) + j + 1) *
        q ^ (5 * (n : ℤ) ^ 2 + 4 * n + 1 - 3 * j ^ 2 - j) * (1 + q ^ (2 * n + 1)) := by
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  have hq0' : -q ≠ 0 := neg_ne_zero.2 hq0
  have hpsi := QSeries.AppellLerch.tsum_psi_eq_qPochhammerInf_div (q := q) two_ne_zero hq
  have hQn : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have h1 : (q; q ^ 2)_∞ ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt hq hQn
  have h2 : (q ^ 2; q ^ 2)_∞ ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt hQn hQn
  have hm1 : (-1 : ℂ) ≠ 0 := by norm_num
  have a0 := n77_v1_andrews_phi0 hq0' hq'
  have a1 := n77_v1_andrews_phi1 hq0' hq'
  rw [neg_neg, neg_sq] at a0 a1
  rw [hpsi, a0, a1]
  constructor
  · rw [← mul_assoc, div_mul_div_comm, mul_comm (q ^ 2; q ^ 2)_∞, div_self
      (mul_ne_zero h1 h2), one_mul]
    refine tsum_congr fun n ↦ sum_congr rfl fun j _ ↦ ?_
    rw [n77_v1_neg_zpow hq0 _ n (n77_v1_even0 n j), zpow_add₀ hm1, zpow_natCast,
      Odd.neg_pow (⟨3 * n + 1, by ring⟩ : Odd (6 * n + 3))]
    ring
  · rw [← mul_assoc, ← mul_assoc, div_mul_div_comm, mul_comm (q ^ 2; q ^ 2)_∞, div_self
      (mul_ne_zero h1 h2), one_mul, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [n77_v1_neg_zpow hq0 _ n (n77_v1_even1 n j), zpow_add₀ hm1, zpow_add₀ hm1,
      zpow_natCast, Odd.neg_pow (⟨n, by ring⟩ : Odd (2 * n + 1)),
      show 5 * (n : ℤ) ^ 2 + 4 * n + 1 - 3 * j ^ 2 - j =
        (5 * (n : ℤ) ^ 2 + 4 * n - 3 * j ^ 2 - j) + 1 by ring, zpow_add₀ hq0]
    simp only [zpow_one]
    ring

end MockTheta.N77
