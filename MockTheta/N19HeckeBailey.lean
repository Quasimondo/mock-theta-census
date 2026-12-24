module

public import MockTheta.LovejoyPairs
public import QSeries.Analytic.QPochhammerLower
public import QSeries.Analytic.EulerSwap
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-!
# Bailey-pair tools for Andrews' Hecke-type identities of the fifth-order mock theta functions

All statements use `Bailey.IsBaileyPair a q α β`:
`β_n = Σ_{r≤n} α_r/((q; q)_{n−r}(aq; q)_{n+r})`.

* `n19_hk_step_inf`: Bailey's lemma with `ρ₁ → ∞`, `ρ₂ = ρ` (over `ℂ`; `c = aq/ρ`):
  `α′_n = (−1)ⁿq^{n(n−1)/2}(ρ; q)_n cⁿ/(c; q)_n·α_n`,
  `β′_n = Σ_{j≤n} (−1)ʲq^{j(j−1)/2}(ρ; q)_j cʲ/((c; q)_n(q; q)_{n−j})·β_j`.
  It is the limit `t → 0` of `Bailey.qBaileyLemma` with `ρ₁ = 1/t` (`n19_hk_pair_limit`).
* `n19_hk_unit_zero`: Bailey's lemma with `ρ₁ = ρ`, `ρ₂ → 0` for the unit pair relative to `1`
  (`c = q/ρ`): `α_n = (ρ; q)_n(1 + qⁿ)/(ρⁿ(c; q)_n)` (`n ≥ 1`), `β_n = 1/(ρⁿ(c; q)_n(q; q)_n)`.
* `n19_hk_aab2`: a pair `(α, β)` relative to `q` gives the pair relative to `1` with
  `α′_n = (1 − q)(qⁿα_n/(1 − q^{2n+1}) − q^{n−1}α_{n−1}/(1 − q^{2n−1}))`, `β′_n = qⁿβ_n`.
* `n19_hk_qbin`: `Σ_{j≤n} (−1)ʲq^{j(j+1)/2}/((q; q)_{n−j}(q; q)_j) = 1`.
* `n19_hk_weak_bailey`: the weak Bailey lemma over `ℂ`, `‖q‖ < 1`, `‖a‖ ≤ 1`:
  `(aq; q)_∞·Σ_j aʲq^{j²}β_j = Σ_r a^r q^{r²}α_r` (both series absolutely convergent).
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

namespace MockTheta.N19

open MockTheta.Lovejoy QSeries.Analytic

/-! ### Limits of Bailey pairs -/

/-- A countable set of complex numbers is avoided arbitrarily close to `0`. -/
lemma n19_hk_frequently {S : Set ℂ} (hS : S.Countable) : ∃ᶠ t in 𝓝 (0 : ℂ), t ∉ S :=
  mem_closure_iff_frequently.mp ((hS.dense_compl ℝ) 0)

/-- If `(A t, B t)` is a Bailey pair for `t` arbitrarily close to `0` and all `A t n`, `B t n` are
continuous at `t = 0`, then `(A 0, B 0)` is a Bailey pair. -/
lemma n19_hk_pair_limit {a q : ℂ} (A B : ℂ → ℕ → ℂ)
    (hA : ∀ n, ContinuousAt (fun t ↦ A t n) 0) (hB : ∀ n, ContinuousAt (fun t ↦ B t n) 0)
    (h : ∃ᶠ t in 𝓝 (0 : ℂ), Bailey.IsBaileyPair a q (A t) (B t)) :
    Bailey.IsBaileyPair a q (A 0) (B 0) := by
  intro n
  refine tendsto_nhds_unique_of_frequently_eq (hB n).tendsto ?_ (h.mono fun t ht ↦ ht n)
  exact tendsto_finsetSum _ fun r _ ↦ (((hA r).tendsto).mul_const _).mul_const _

lemma n19_hk_prod_neg_pow (q : ℂ) (n : ℕ) :
    ∏ i ∈ range n, (-q ^ i) = (-1) ^ n * q ^ n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, choose_two_succ' n]
    ring

/-- `(x/t; q)_n tⁿ = ∏_{i<n} (t − xqⁱ)`. -/
lemma n19_hk_div_poch_mul_pow {q t : ℂ} (ht : t ≠ 0) (x : ℂ) (n : ℕ) :
    (x * t⁻¹; q)_n * t ^ n = ∏ i ∈ range n, (t - x * q ^ i) := by
  have h : t ^ n = ∏ _i ∈ range n, t := by simp
  rw [qPochhammer, h, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  field_simp

/-- `(1/t; q)_n tⁿ = ∏_{i<n} (t − qⁱ)`. -/
lemma n19_hk_inv_poch_mul_pow {q t : ℂ} (ht : t ≠ 0) (n : ℕ) :
    (t⁻¹; q)_n * t ^ n = ∏ i ∈ range n, (t - q ^ i) := by
  simpa using n19_hk_div_poch_mul_pow (q := q) ht 1 n

/-- **Bailey's lemma with `ρ₁ → ∞`, `ρ₂ = ρ`** (`c = aq/ρ`). -/
theorem n19_hk_step_inf {a q ρ c : ℂ} (hq0 : q ≠ 0) (hρ : ρ ≠ 0) (hc : c * ρ = a * q)
    (hqp : ∀ k, (q; q)_k ≠ 0) (haq : ∀ k, (a * q; q)_k ≠ 0) (hcp : ∀ k, (c; q)_k ≠ 0)
    (α β : ℕ → ℂ) (h : Bailey.IsBaileyPair a q α β) :
    Bailey.IsBaileyPair a q
      (fun n ↦ (-1) ^ n * q ^ n.choose 2 * (ρ; q)_n * c ^ n / (c; q)_n * α n)
      (fun n ↦ ∑ j ∈ range (n + 1), (-1) ^ j * q ^ j.choose 2 * (ρ; q)_j * c ^ j /
        ((c; q)_n * (q; q)_(n - j)) * β j) := by
  set A : ℂ → ℕ → ℂ := fun t n ↦ (∏ i ∈ range n, (t - q ^ i)) * (ρ; q)_n * c ^ n /
    ((a * q * t; q)_n * (c; q)_n) * α n with hA
  set B : ℂ → ℕ → ℂ := fun t n ↦ ∑ j ∈ range (n + 1), (∏ i ∈ range j, (t - q ^ i)) * (ρ; q)_j *
    (c * t; q)_(n - j) * c ^ j / ((a * q * t; q)_n * (c; q)_n * (q; q)_(n - j)) * β j with hB
  have hA0 : A 0 = fun n ↦ (-1) ^ n * q ^ n.choose 2 * (ρ; q)_n * c ^ n / (c; q)_n * α n := by
    funext n
    simp only [hA, zero_sub, mul_zero, qPochhammer_zero_fst, one_mul, n19_hk_prod_neg_pow]
  have hB0 : B 0 = fun n ↦ ∑ j ∈ range (n + 1), (-1) ^ j * q ^ j.choose 2 * (ρ; q)_j * c ^ j /
      ((c; q)_n * (q; q)_(n - j)) * β j := by
    funext n
    simp only [hB, zero_sub, mul_zero, qPochhammer_zero_fst, one_mul, mul_one, n19_hk_prod_neg_pow]
  rw [← hA0, ← hB0]
  refine n19_hk_pair_limit A B (fun n ↦ ?_) (fun n ↦ ?_) ?_
  · have hden : ContinuousAt (fun t : ℂ ↦ (a * q * t; q)_n * (c; q)_n) 0 := by
      simp only [qPochhammer]; fun_prop
    refine (ContinuousAt.div (by fun_prop) hden ?_).mul continuousAt_const
    simpa using hcp n
  · refine tendsto_finsetSum _ fun j _ ↦ ?_
    have hnum : ContinuousAt (fun t : ℂ ↦ (∏ i ∈ range j, (t - q ^ i)) * (ρ; q)_j *
        (c * t; q)_(n - j) * c ^ j) 0 := by
      simp only [qPochhammer]; fun_prop
    have hden : ContinuousAt (fun t : ℂ ↦ (a * q * t; q)_n * (c; q)_n * (q; q)_(n - j)) 0 := by
      simp only [qPochhammer]; fun_prop
    refine (ContinuousAt.div hnum hden ?_).mul continuousAt_const
    simpa using ⟨hcp n, hqp (n - j)⟩
  · have hS : ({0} ∪ Set.range fun i : ℕ ↦ (a * q * q ^ i)⁻¹ : Set ℂ).Countable :=
      (Set.countable_singleton 0).union (Set.countable_range _)
    refine (n19_hk_frequently hS).mono fun t ht ↦ ?_
    rw [Set.mem_union, not_or, Set.mem_singleton_iff, Set.mem_range, not_exists] at ht
    obtain ⟨ht0, ht1⟩ := ht
    have hgood : ∀ k, (a * q * t; q)_k ≠ 0 := fun k ↦ by
      rw [qPochhammer, prod_ne_zero_iff]
      intro i _ h0
      have h1 : a * q * q ^ i * t = 1 := by linear_combination -h0
      exact ht1 i (eq_inv_of_mul_eq_one_right h1).symm
    have e1 : a * q * bInv ρ = c := by rw [bInv_of_ne hρ, ← hc]; field_simp
    have e2 : a * q * bInv (t⁻¹ * ρ) = c * t := by
      rw [bInv_of_ne (mul_ne_zero (inv_ne_zero ht0) hρ), ← hc]; field_simp
    have e3 : a * q * bInv t⁻¹ = a * q * t := by rw [bInv_of_ne (inv_ne_zero ht0), inv_inv]
    refine Bailey.qBaileyLemma a q α β _ _ h t⁻¹ ρ (isUnit_iff_ne_zero.mpr (inv_ne_zero ht0))
      (isUnit_iff_ne_zero.mpr hρ) (isUnit_iff_ne_zero.mpr hq0)
      (fun k ↦ isUnit_iff_ne_zero.mpr (hqp k)) (fun k ↦ isUnit_iff_ne_zero.mpr (haq k))
      (fun k ↦ by rw [e3]; exact isUnit_iff_ne_zero.mpr (hgood k))
      (fun k ↦ by rw [e1]; exact isUnit_iff_ne_zero.mpr (hcp k)) (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [e1, e2, e3, bInv_of_ne (hgood n), bInv_of_ne (hcp n)]
      simp only [hA]
      rw [← n19_hk_inv_poch_mul_pow ht0]
      have := hgood n
      have := hcp n
      field_simp
      ring
    · simp only [hB]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [e1, e2, e3, bInv_of_ne (hgood n), bInv_of_ne (hcp n), bInv_of_ne (hqp _),
        ← n19_hk_inv_poch_mul_pow ht0]
      have := hgood n
      have := hcp n
      have := hqp (n - j)
      field_simp
      ring

/-- **Bailey's lemma with `ρ₁ = ρ`, `ρ₂ → 0` for the unit pair relative to `1`** (`c = q/ρ`). -/
theorem n19_hk_unit_zero {q ρ c : ℂ} (hq0 : q ≠ 0) (hρ : ρ ≠ 0) (hc : c * ρ = q)
    (hqp : ∀ k, (q; q)_k ≠ 0) (hcp : ∀ k, (c; q)_k ≠ 0) :
    Bailey.IsBaileyPair 1 q
      (fun n ↦ if n = 0 then 1 else (ρ; q)_n * (1 + q ^ n) / (ρ ^ n * (c; q)_n))
      (fun n ↦ 1 / (ρ ^ n * (c; q)_n * (q; q)_n)) := by
  set A : ℂ → ℕ → ℂ := fun t n ↦ (ρ; q)_n * (t; q)_n * c ^ n /
    ((c; q)_n * ∏ i ∈ range n, (t - q * q ^ i)) * RogersRamanujan.α₁ q n with hA
  set B : ℂ → ℕ → ℂ := fun t n ↦ (∏ i ∈ range n, (t - c * q ^ i)) /
    ((c; q)_n * (∏ i ∈ range n, (t - q * q ^ i)) * (q; q)_n) with hB
  have hP1 : ∀ n, ∏ i ∈ range n, (0 - q * q ^ i) = (-1) ^ n * q ^ n.choose 2 * q ^ n := fun n ↦ by
    rw [← n19_hk_prod_neg_pow, show q ^ n = ∏ _i ∈ range n, q by simp, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by ring
  have hP2 : ∀ n, ∏ i ∈ range n, (0 - c * q ^ i) = (-1) ^ n * q ^ n.choose 2 * c ^ n := fun n ↦ by
    rw [← n19_hk_prod_neg_pow, show c ^ n = ∏ _i ∈ range n, c by simp, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by ring
  have hqn : ∀ n, q ^ n = c ^ n * ρ ^ n := fun n ↦ by rw [← hc, mul_pow]
  have hs : ∀ n : ℕ, ((-1 : ℂ)) ^ n ≠ 0 := fun n ↦ pow_ne_zero _ (by norm_num)
  have hA0 : A 0 = fun n ↦ if n = 0 then 1 else (ρ; q)_n * (1 + q ^ n) / (ρ ^ n * (c; q)_n) := by
    funext n
    simp only [hA, hP1, qPochhammer_zero_fst, mul_one, RogersRamanujan.α₁]
    split_ifs with hn
    · subst hn; simp
    · have h1 := hcp n
      have h2 := hs n
      have h3 : q ^ n.choose 2 ≠ 0 := pow_ne_zero _ hq0
      have h4 : q ^ n ≠ 0 := pow_ne_zero _ hq0
      have h5 : ρ ^ n ≠ 0 := pow_ne_zero _ hρ
      rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero h1 (mul_ne_zero (mul_ne_zero h2 h3) h4))
        (mul_ne_zero h5 h1)]
      linear_combination (-((ρ; q)_n * (1 + q ^ n) * (c; q)_n * (-1) ^ n * q ^ n.choose 2)) * hqn n
  have hB0 : B 0 = fun n ↦ 1 / (ρ ^ n * (c; q)_n * (q; q)_n) := by
    funext n
    simp only [hB, hP1, hP2]
    have h1 := hcp n
    have h2 := hs n
    have h3 : q ^ n.choose 2 ≠ 0 := pow_ne_zero _ hq0
    have h4 : q ^ n ≠ 0 := pow_ne_zero _ hq0
    have h5 : ρ ^ n ≠ 0 := pow_ne_zero _ hρ
    have h6 := hqp n
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h1 (mul_ne_zero (mul_ne_zero h2 h3) h4)) h6)
      (mul_ne_zero (mul_ne_zero h5 h1) h6)]
    linear_combination (-((c; q)_n * (q; q)_n * (-1) ^ n * q ^ n.choose 2)) * hqn n
  rw [← hA0, ← hB0]
  refine n19_hk_pair_limit A B (fun n ↦ ?_) (fun n ↦ ?_) ?_
  · have hnum : ContinuousAt (fun t : ℂ ↦ (ρ; q)_n * (t; q)_n * c ^ n) 0 := by
      simp only [qPochhammer]; fun_prop
    refine (ContinuousAt.div hnum (by fun_prop) ?_).mul continuousAt_const
    rw [hP1]
    exact mul_ne_zero (hcp n) (mul_ne_zero (mul_ne_zero (hs n) (pow_ne_zero _ hq0))
      (pow_ne_zero _ hq0))
  · refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    rw [hP1]
    exact mul_ne_zero (mul_ne_zero (hcp n) (mul_ne_zero (mul_ne_zero (hs n) (pow_ne_zero _ hq0))
      (pow_ne_zero _ hq0))) (hqp n)
  · have hS : ({0} ∪ Set.range fun i : ℕ ↦ q * q ^ i : Set ℂ).Countable :=
      (Set.countable_singleton 0).union (Set.countable_range _)
    refine (n19_hk_frequently hS).mono fun t ht ↦ ?_
    rw [Set.mem_union, not_or, Set.mem_singleton_iff, Set.mem_range, not_exists] at ht
    obtain ⟨ht0, ht1⟩ := ht
    have hgood : ∀ k, (q * t⁻¹; q)_k ≠ 0 := fun k ↦ by
      rw [qPochhammer, prod_ne_zero_iff]
      intro i _ h0
      refine ht1 i ?_
      field_simp at h0
      linear_combination -h0
    have e1 : 1 * q * bInv ρ = c := by rw [bInv_of_ne hρ, ← hc]; field_simp
    have e2 : 1 * q * bInv (ρ * t) = c * t⁻¹ := by
      rw [bInv_of_ne (mul_ne_zero hρ ht0), ← hc]; field_simp
    have e3 : 1 * q * bInv t = q * t⁻¹ := by rw [bInv_of_ne ht0, one_mul]
    refine Bailey.qBaileyLemma 1 q (RogersRamanujan.α₁ q) RogersRamanujan.β _ _
      (isBaileyPair_α₁_β fun k ↦ isUnit_iff_ne_zero.mpr (hqp k)) ρ t
      (isUnit_iff_ne_zero.mpr hρ) (isUnit_iff_ne_zero.mpr ht0) (isUnit_iff_ne_zero.mpr hq0)
      (fun k ↦ isUnit_iff_ne_zero.mpr (hqp k))
      (fun k ↦ by rw [one_mul]; exact isUnit_iff_ne_zero.mpr (hqp k))
      (fun k ↦ by rw [e1]; exact isUnit_iff_ne_zero.mpr (hcp k))
      (fun k ↦ by rw [e3]; exact isUnit_iff_ne_zero.mpr (hgood k)) (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [e1, e2, e3, bInv_of_ne (hgood n), bInv_of_ne (hcp n)]
      simp only [hA]
      rw [← n19_hk_div_poch_mul_pow ht0, mul_pow c, inv_pow]
      have := hgood n
      have := hcp n
      have := pow_ne_zero n ht0
      field_simp
    · rw [sum_eq_single 0 (fun j _ hj ↦ by simp [RogersRamanujan.β, hj]) (by simp)]
      rw [e1, e2, e3, bInv_of_ne (hgood n), bInv_of_ne (hcp n), bInv_of_ne (hqp _)]
      simp only [hB, RogersRamanujan.β]
      rw [← n19_hk_div_poch_mul_pow ht0, ← n19_hk_div_poch_mul_pow ht0]
      have := hgood n
      have := hcp n
      have := hqp n
      simp only [qPochhammer_zero, pow_zero, Nat.sub_zero, ite_true, mul_one, one_mul]
      field_simp

/-! ### The `q`-binomial sum and the second lattice step -/

/-- `Σ_{j≤n} (−1)ʲq^{j(j−1)/2}qʲ/((q; q)_{n−j}(q; q)_j) = 1` (the `q`-binomial theorem at `q`). -/
lemma n19_hk_qbin {q : ℂ} (hqp : ∀ k, (q; q)_k ≠ 0) (n : ℕ) :
    ∑ j ∈ range (n + 1), (-1) ^ j * q ^ j.choose 2 * q ^ j / ((q; q)_(n - j) * (q; q)_j) = 1 := by
  have key : ∀ j ∈ range (n + 1), (-1) ^ j * q ^ j.choose 2 * q ^ j /
      ((q; q)_(n - j) * (q; q)_j) = qChoose q n j * (-q) ^ j * q ^ j.choose 2 / (q; q)_n :=
    fun j hj ↦ by
      have h := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) (n := n) (k := j)
        (by have := mem_range.mp hj; omega)
      have h1 := hqp j
      have h2 := hqp (n - j)
      rw [div_eq_div_iff (mul_ne_zero h2 h1) (hqp n), ← h]
      ring
  rw [sum_congr rfl key, ← sum_div, ← qPochhammer_eq_sum_qChoose, div_self (hqp n)]

section Field

variable {F : Type*} [Field F]

/-- `α′₀ = α₀`, `α′ₙ = (1 − q)(qⁿαₙ/(1 − q^{2n+1}) − q^{n−1}αₙ₋₁/(1 − q^{2n−1}))`. -/
def n19_hk_aabα (q : F) (α : ℕ → F) : ℕ → F
  | 0 => α 0
  | m + 1 => q ^ (m + 1) * (1 - q) / (1 - q ^ (2 * m + 3)) * α (m + 1) -
      q ^ m * (1 - q) / (1 - q ^ (2 * m + 1)) * α m

/-- A Bailey pair `(α, β)` relative to `q` gives the pair `(α′, qⁿβₙ)` relative to `1`
(Agarwal–Andrews–Bressoud). -/
theorem n19_hk_aab2 {q : F} (hq : Gen q) (α β : ℕ → F) (h : Bailey.IsBaileyPair q q α β) :
    Bailey.IsBaileyPair 1 q (n19_hk_aabα q α) (fun n ↦ q ^ n * β n) := by
  rw [isBaileyPair_iff hq hq.poch_qq] at h
  rw [isBaileyPair_iff hq (one_mul_poch_ne hq)]
  intro n
  rw [h n]
  have hq1 : (1 : F) - q ≠ 0 := sub_ne_zero.mpr (by simpa using (hq.2 1 le_rfl).symm)
  have hne : ∀ j : ℕ, (1 : F) - q ^ (j + 1) ≠ 0 := fun j ↦
    sub_ne_zero.mpr (hq.2 _ (by omega)).symm
  set A : ℕ → F := fun k ↦ q ^ k * (1 - q) / (1 - q ^ (2 * k + 1)) with hA
  set D : ℕ → F := fun k ↦ (q; q)_(n - k) * (1 * q; q)_(n + k) with hD
  have hA0 : A 0 = 1 := by
    simp only [hA, mul_zero, zero_add, pow_one, pow_zero, one_mul]; exact div_self hq1
  have t1 : ∑ k ∈ range (n + 1), n19_hk_aabα q α k / D k = ∑ k ∈ range n,
      (A (k + 1) * α (k + 1) / D (k + 1) - A k * α k / D (k + 1)) + α 0 / D 0 := by
    rw [sum_range_succ']
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [n19_hk_aabα, hA, show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
    ring
  have t2 : ∑ k ∈ range (n + 1), A k * α k / D k =
      ∑ k ∈ range n, A (k + 1) * α (k + 1) / D (k + 1) + A 0 * α 0 / D 0 := sum_range_succ' _ _
  have t3 : ∑ k ∈ range (n + 1), A k * α k / D k =
      ∑ k ∈ range n, A k * α k / D k + A n * α n / D n := sum_range_succ _ _
  have hsplit : ∑ k ∈ range (n + 1), n19_hk_aabα q α k / D k =
      ∑ k ∈ range n, (A k * α k / D k - A k * α k / D (k + 1)) + A n * α n / D n := by
    rw [t1, sum_sub_distrib, sum_sub_distrib]
    rw [hA0, one_mul] at t2
    linear_combination t3 - t2
  have hR : ∑ r ∈ range (n + 1), n19_hk_aabα q α r / ((q; q)_(n - r) * (1 * q; q)_(n + r)) =
      ∑ k ∈ range (n + 1), n19_hk_aabα q α k / D k := rfl
  rw [hR, hsplit, mul_sum, sum_range_succ]
  congr 1
  · refine sum_congr rfl fun k hk ↦ ?_
    obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - k - 1, by have := mem_range.mp hk; omega⟩
    simp only [hA, hD, one_mul, show k + 1 + d - k = d + 1 by omega,
      show k + 1 + d - (k + 1) = d by omega, show k + 1 + d + (k + 1) = (k + 1 + d + k) + 1 by ring,
      poch_succ_q]
    rw [show (q; q)_(k + 1 + d + k) * (1 - q ^ (k + 1 + d + k + 1)) =
      (q; q)_(k + 1 + d + k + 1) from (poch_succ_q q _).symm, qPochhammer_succ (a := q)]
    have := hq.poch_q d
    have := hq.poch_q (k + 1 + d + k)
    have := hq.poch_qq (k + 1 + d + k)
    have := hne d
    have := hne (2 * k)
    have := hne (k + 1 + d + k)
    rw [poch_q_eq hq (k + 1 + d + k)]
    field_simp
    ring
  · simp only [hA, hD, one_mul, Nat.sub_self, show n + n = 2 * n by ring]
    have := hq.poch_qq (2 * n)
    have := hq.poch_q 0
    have := hne (2 * n)
    rw [poch_q_eq hq (2 * n)]
    field_simp

end Field

/-! ### The weak Bailey lemma over `ℂ` -/

/-- **Weak Bailey lemma**: for a Bailey pair relative to `a`, `‖a‖ ≤ 1`, `‖q‖ < 1`,
`(aq; q)_∞·Σ_j aʲq^{j²}β_j = Σ_r a^r q^{r²}α_r`, when both series converge absolutely. -/
theorem n19_hk_weak_bailey {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ ≤ 1) (α β : ℕ → ℂ)
    (h : Bailey.IsBaileyPair a q α β)
    (hα : Summable fun r ↦ ‖a ^ r * q ^ r ^ 2 * α r‖)
    (hβ : Summable fun j ↦ ‖a ^ j * q ^ j ^ 2 * β j‖) :
    (a * q; q)_∞ * ∑' j, a ^ j * q ^ j ^ 2 * β j = ∑' r, a ^ r * q ^ r ^ 2 * α r := by
  set c : ℝ := qPochhammerInf ‖q‖ ‖q‖ with hc
  have hc0 : 0 < c := qPochhammerInf_norm_pos hq
  have hqp : ∀ k, c ≤ ‖(q; q)_k‖ := qPochhammerInf_norm_le_norm_qPochhammer hq
  have haq' : ‖a * q‖ ≤ ‖q‖ := by
    rw [norm_mul]; nlinarith [norm_nonneg q, norm_nonneg a]
  have hap : ∀ k, c ≤ ‖(a * q; q)_k‖ := fun k ↦
    (qPochhammerInf_le_qPochhammer_real (norm_nonneg q) hq k).trans
      (norm_qPochhammer_ge_of_norm_le hq haq' k)
  have hqne : ∀ k, (q; q)_k ≠ 0 := fun k h0 ↦ by
    have := hqp k; rw [h0, norm_zero] at this; linarith
  have hane : ∀ k, (a * q; q)_k ≠ 0 := fun k h0 ↦ by
    have := hap k; rw [h0, norm_zero] at this; linarith
  have hq1 : (q; q)_∞ ≠ 0 := qPochhammerInf_self_ne_zero hq
  have ha1 : (a * q; q)_∞ ≠ 0 := fun h0 ↦ by
    have := norm_qPochhammerInf_ge_of_norm_le hq haq'; rw [h0, norm_zero] at this; linarith
  have hch := Bailey.qBaileyLemma_limit a q α β _ _ h (fun k ↦ isUnit_iff_ne_zero.mpr (hqne k))
    (fun k ↦ isUnit_iff_ne_zero.mpr (hane k)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  set u : ℕ → ℂ := fun j ↦ a ^ j * q ^ j ^ 2 * β j with hu
  set v : ℕ → ℂ := fun r ↦ a ^ r * q ^ r ^ 2 * α r with hv
  have hsub : ∀ j : ℕ, Tendsto (fun n : ℕ ↦ n - j) atTop atTop := fun j ↦
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + j, fun n hn ↦ by omega⟩
  have hadd : ∀ j : ℕ, Tendsto (fun n : ℕ ↦ n + j) atTop atTop := fun j ↦
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hL : Tendsto (fun n ↦ ∑' j, if j ≤ n then u j / (q; q)_(n - j) else 0) atTop
      (𝓝 (∑' j, u j / (q; q)_∞)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j ↦ ‖u j‖ / c) (hβ.div_const c)
      (fun j ↦ ?_) (Eventually.of_forall fun n j ↦ ?_)
    · have h1 : Tendsto (fun n ↦ u j / (q; q)_(n - j)) atTop (𝓝 (u j / (q; q)_∞)) :=
        tendsto_const_nhds.div ((tendsto_qPochhammer_qPochhammerInf q hq).comp (hsub j)) hq1
      exact h1.congr' ((eventually_ge_atTop j).mono fun n hn ↦ by simp [hn])
    · split_ifs
      · rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hc0 (hqp _)
      · rw [norm_zero]; positivity
  have hR : Tendsto (fun n ↦ ∑' r, if r ≤ n then
      v r / ((q; q)_(n - r) * (a * q; q)_(n + r)) else 0) atTop
      (𝓝 (∑' r, v r / ((q; q)_∞ * (a * q; q)_∞))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun r ↦ ‖v r‖ / (c * c))
      (hα.div_const (c * c)) (fun r ↦ ?_) (Eventually.of_forall fun n r ↦ ?_)
    · have h1 : Tendsto (fun n ↦ v r / ((q; q)_(n - r) * (a * q; q)_(n + r))) atTop
          (𝓝 (v r / ((q; q)_∞ * (a * q; q)_∞))) :=
        tendsto_const_nhds.div (((tendsto_qPochhammer_qPochhammerInf q hq).comp (hsub r)).mul
          ((tendsto_qPochhammer_qPochhammerInf (a * q) hq).comp (hadd r))) (mul_ne_zero hq1 ha1)
      exact h1.congr' ((eventually_ge_atTop r).mono fun n hn ↦ by simp [hn])
    · split_ifs
      · rw [norm_div]
        refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
        rw [norm_mul]
        exact mul_le_mul (hqp _) (hap _) hc0.le (norm_nonneg _)
      · rw [norm_zero]; positivity
  have heq : ∀ n, (∑' j, if j ≤ n then u j / (q; q)_(n - j) else 0) =
      ∑' r, if r ≤ n then v r / ((q; q)_(n - r) * (a * q; q)_(n + r)) else 0 := fun n ↦ by
    have hz : ∀ j, j ∉ range (n + 1) → ¬j ≤ n := fun j hj ↦ by rw [mem_range] at hj; omega
    have hp : ∀ j, j ∈ range (n + 1) → j ≤ n := fun j hj ↦ by rw [mem_range] at hj; omega
    have e1 : (∑' j, if j ≤ n then u j / (q; q)_(n - j) else 0) =
        ∑ j ∈ range (n + 1), u j / (q; q)_(n - j) := by
      rw [tsum_eq_sum (s := range (n + 1)) (fun j hj ↦ by simp [hz j hj])]
      exact sum_congr rfl fun j hj ↦ by simp [hp j hj]
    have e2 : (∑' r, if r ≤ n then v r / ((q; q)_(n - r) * (a * q; q)_(n + r)) else 0) =
        ∑ r ∈ range (n + 1), v r / ((q; q)_(n - r) * (a * q; q)_(n + r)) := by
      rw [tsum_eq_sum (s := range (n + 1)) (fun j hj ↦ by simp [hz j hj])]
      exact sum_congr rfl fun j hj ↦ by simp [hp j hj]
    rw [e1, e2]
    have h1 := hch n
    simp only [bInv_of_ne (hqne _), bInv_of_ne (hane _)] at h1
    calc ∑ j ∈ range (n + 1), u j / (q; q)_(n - j)
        = ∑ j ∈ range (n + 1), a ^ j * q ^ j ^ 2 * ((q; q)_(n - j))⁻¹ * β j :=
          sum_congr rfl fun j _ ↦ by simp only [hu]; ring
      _ = _ := h1
      _ = _ := sum_congr rfl fun r _ ↦ by ring
  have hfin := tendsto_nhds_unique hL (hR.congr fun n ↦ (heq n).symm)
  rw [tsum_div_const, tsum_div_const] at hfin
  field_simp at hfin
  linear_combination hfin

end MockTheta.N19
