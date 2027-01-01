module

public import MockTheta.N10P367
public import MockTheta.N10P366
public import MockTheta.M29
import Mathlib.Tactic

/-!
# v271 Corollary 138: the Gordon partitions by the number of parts

`g_n(P; Q)` is the generating function of the partitions with parts at most `2n`, exactly `P`
parts, at most `ℓ − 1` parts `1`, at most `k − 1` parts `2n` and `f_j + f_{j+1} ≤ k − 1`
(`n10_gordon Q (k − 1) ℓ k (2n) P`). With `c = 2(k − 1)n + ℓ − 1 − 2P`:

* `n10_Tgen_sum`, `n10_Hpart_eq`: `Σ_{s+κ=c} T_ℓ[s, κ]·Q^{−κn}` is the sum of the terms of
  `H_n(k, ℓ; 0; 1/Q)` with `c_{k−1} = c` (the q-binomial theorem for the last factor; the tuples
  with `n_{k−1} > n` drop out);
* `n10_Hpart_gordon`: that sum is `Q^{−(k−1)n(n+1)}·g_n(P)` (Lemmas P366 and P367);
* `n10_corollary138`: Corollary 138, with Observation M29 (a) (`m29a`, Theorem 143 of v146);
* `n10_H_eq_gordon`: (1.3) of Bringmann, Lovejoy and Rolen.
-/

@[expose] public section

open Finset PowerSeries
open scoped QTheory LaurentSeries

namespace MockTheta.N10

open MockTheta.ZS MockTheta.RS MockTheta.Paths MockTheta.V152

variable {K : Type*} [Field K]

/-! ## The last factor as a polynomial in `Q^{−n}` -/

lemma n10_qi_poch_ne_zero (n : ℕ) : ((qi : K⸨X⸩); qi)_n ≠ 0 := by
  rw [qi_eq, poch_inv _ sL2_ne_zero]
  have h : ((sL : K⸨X⸩) ^ 2; (sL : K⸨X⸩) ^ 2)_n ≠ 0 := by
    rw [← Qt_eq2]; exact (isBase_Qt (K := K)).poch_ne_zero _
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (zpow_ne_zero _ sL2_ne_zero)) h

/-- The q-binomial theorem: the polynomial of the last factor at `x = qⁿ`, `q = 1/Q`. -/
lemma n10_ev (c m n : ℕ) :
    ∑ κ ∈ range (c + 1), (nPoly (K := K) (c : ℤ) m).coeff (κ : ℤ) * (qi ^ n) ^ κ =
      ((qi (K := K); qi)_c)⁻¹ * ((qi : K⸨X⸩) ^ ((n : ℤ) + 1 - m); qi)_c := by
  rw [qPochhammer_eq_sum_qChoose (a := (qi : K⸨X⸩) ^ ((n : ℤ) + 1 - m)), mul_sum]
  refine sum_congr rfl fun κ _ ↦ ?_
  have h : (qi : K⸨X⸩) ^ ((n : ℤ) + 1 - m) = qi ^ ((1 : ℤ) - m) * qi ^ n := by
    rw [← zpow_natCast, ← zpow_add₀ qi_ne_zero]; congr 1; ring
  rw [coeff_nPoly, h, ← neg_mul, mul_pow]
  ring

lemma n10_ev_le (c m n : ℕ) (h : m ≤ n) :
    ((qi (K := K); qi)_c)⁻¹ * ((qi : K⸨X⸩) ^ ((n : ℤ) + 1 - m); qi)_c =
      gaussQi (((n - m : ℕ) : ℤ) + c) (n - m) := by
  set j := n - m with hj
  have e : (qi : K⸨X⸩) ^ ((n : ℤ) + 1 - m) = qi ^ (j + 1) := by
    rw [← zpow_natCast]; congr 1; omega
  have h1 := qChoose_mul_qPochhammer_mul_qPochhammer (q := (qi : K⸨X⸩))
    (show j ≤ j + c by omega)
  have h2 := qPochhammer_qq_add_left (qi : K⸨X⸩) (show j ≤ j + c by omega)
  rw [show j + c - j = c by omega] at h1 h2
  have hj0 := n10_qi_poch_ne_zero (K := K) j
  have hc0 := n10_qi_poch_ne_zero (K := K) c
  rw [gaussQi, ite_eq_left (by positivity), show ((j : ℤ) + c).toNat = j + c by omega, e,
    inv_mul_eq_iff_eq_mul₀ hc0]
  apply mul_left_cancel₀ hj0
  rw [← h2, ← h1]
  ring

lemma n10_ev_zero (c m n : ℕ) (h1 : n < m) (h2 : m ≤ n + c) :
    ((qi : K⸨X⸩) ^ ((n : ℤ) + 1 - m); qi)_c = 0 := by
  rw [qPochhammer]
  refine prod_eq_zero (mem_range.2 (show m - n - 1 < c by omega)) ?_
  rw [← zpow_natCast, ← zpow_add₀ qi_ne_zero,
    show (n : ℤ) + 1 - m + ((m - n - 1 : ℕ) : ℤ) = 0 by omega, zpow_zero, sub_self]

/-! ## The partial sums of the tuples for `b = 0` -/

lemma n10_cS_ge (ℓ : ℕ) (e : ℕ → ℕ) (i : ℕ) : 2 * (nS e (i + 1) : ℤ) ≤ cS ℓ 0 e (i + 1) := by
  rw [n10_cS_eq, sum_range_succ]
  have h1 : (0 : ℤ) ≤ ∑ r ∈ range i, (nS e (r + 1) : ℤ) := sum_nonneg fun r _ ↦ by positivity
  have h2 : (0 : ℤ) ≤ ((min (i + 1) (ℓ - 1) : ℕ) : ℤ) := by positivity
  push_cast at h2 ⊢
  linarith

lemma n10_cS_nonneg (ℓ : ℕ) (e : ℕ → ℕ) (i : ℕ) : 0 ≤ cS ℓ 0 e i := by
  rw [n10_cS_eq]
  have h1 : (0 : ℤ) ≤ ∑ r ∈ range i, (nS e (r + 1) : ℤ) := sum_nonneg fun r _ ↦ by positivity
  have h2 : (0 : ℤ) ≤ ((min i (ℓ - 1) : ℕ) : ℤ) := by positivity
  push_cast at h2 ⊢
  linarith

lemma n10_LamT_zero (B ℓ i m : ℕ) (C : ℤ) (h : C < 2 * m) :
    LamT (K := K) B ℓ 0 (i + 1) m C = 0 := by
  refine (tupS_congr B (i + 1) fun e ↦ ?_).trans (tupS_zero B (i + 1))
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  have := n10_cS_ge ℓ e i
  rw [h1] at this
  omega

lemma n10_LamT_indep (B B' ℓ b i m : ℕ) (C : ℤ) (hb : b ≤ 1) (h : m < B) (h' : m < B') :
    LamT (K := K) B ℓ b i m C = LamT B' ℓ b i m C := by
  rw [LamT_eq B ℓ b hb i m h, LamT_eq B' ℓ b hb i m h']

/-- **`Σ_{s+κ=c} T_ℓ[s, κ]·Q^{−κn}`** is the sum over `m = n_{k−1} ≤ n` of the partial sums of the
tuples times the last factor `[n − m + c; n − m]` at `1/Q`. -/
theorem n10_Tgen_sum (ℓ K' c n : ℕ) :
    ∑ κ ∈ range (c + 1), Tgen (K := K) ℓ 0 K' (c : ℤ) (κ : ℤ) * (qi ^ n) ^ κ =
      ∑ m ∈ range (n + 1), LamT (n + 1) ℓ 0 (K' + 1) m c *
        gaussQi (((n - m : ℕ) : ℤ) + c) (n - m) := by
  have hT : ∀ κ : ℕ, Tgen (K := K) ℓ 0 K' (c : ℤ) (κ : ℤ) = ∑ m ∈ range (c + K' + 2),
      (nPoly (K := K) (c : ℤ) m).coeff (κ : ℤ) * LamT (c + K' + 2) ℓ 0 (K' + 1) m c :=
    fun κ ↦ Tgen_eq ℓ 0 K' (by norm_num) c κ
  simp_rw [hT, sum_mul]
  rw [sum_comm]
  have h1 : ∀ m ∈ range (c + K' + 2), ∑ κ ∈ range (c + 1),
      (nPoly (K := K) (c : ℤ) m).coeff (κ : ℤ) * LamT (c + K' + 2) ℓ 0 (K' + 1) m c *
        (qi ^ n) ^ κ =
      if m ≤ n then LamT (m + 1) ℓ 0 (K' + 1) m c *
        gaussQi (((n - m : ℕ) : ℤ) + c) (n - m) else 0 := by
    intro m hm
    rw [mem_range] at hm
    rw [sum_congr rfl fun κ _ ↦ mul_right_comm _ _ _, ← sum_mul, n10_ev]
    by_cases hmn : m ≤ n
    · rw [ite_eq_left hmn, n10_ev_le c m n hmn,
        n10_LamT_indep _ (m + 1) ℓ 0 _ m _ (by norm_num) hm (by omega), mul_comm]
    · rw [ite_eq_right hmn]
      by_cases hc : (c : ℤ) < 2 * m
      · rw [n10_LamT_zero _ _ _ _ _ hc, mul_zero]
      · rw [n10_ev_zero c m n (by omega) (by omega), mul_zero, zero_mul]
  rw [sum_congr rfl h1, ← sum_filter,
    sum_congr (s₁ := range (n + 1)) rfl fun m hm ↦ by
      rw [n10_LamT_indep (n + 1) (m + 1) ℓ 0 _ m _ (by norm_num) (mem_range.1 hm) (by omega)]]
  refine sum_subset ?_ ?_
  · intro m hm
    rw [mem_filter] at hm
    exact mem_range.2 (by omega)
  · intro m hm hm'
    rw [mem_range] at hm
    rw [mem_filter, mem_range] at hm'
    rw [n10_LamT_zero _ _ _ _ _ (by omega), zero_mul]

/-! ## The terms of `H_n(k, ℓ; 0; 1/Q)` with `c_{k−1} = c` -/

/-- The term of a tuple is the product of the factors of the first `k − 1` increments and of
the last binomial coefficient. -/
lemma n10_hTerm_wt (ℓ b i : ℕ) (e : ℕ → ℕ) :
    n10_hTerm (qi : K⸨X⸩) ℓ b i e = wt ℓ b e i * gaussQi ((e i : ℤ) + cS ℓ b e i) (e i) := by
  have h0 : gaussQi (K := K) ((e 0 : ℤ) + cS ℓ b e 0) (e 0) = 1 := by
    simp only [cS, range_zero, sum_empty, Nat.cast_zero, mul_zero, sub_zero, add_zero,
      gaussQi_self]
  rw [n10_hTerm, wt, prod_mul_distrib, prod_mul_distrib, mul_assoc,
    ← prod_range_succ (fun r ↦ gaussQi (K := K) ((e r : ℤ) + cS ℓ b e r) (e r)),
    prod_range_succ' (fun r ↦ gaussQi (K := K) ((e r : ℤ) + cS ℓ b e r) (e r)), h0, mul_one]
  rfl

/-- The terms of `H_n(k, ℓ; 0; 1/Q)` with `c_{k−1} = c`, by `m = n_{k−1}`. -/
theorem n10_Hpart_eq (ℓ K' n c : ℕ) :
    n10_Hpart (qi : K⸨X⸩) ℓ 0 (K' + 1) n c =
      ∑ m ∈ range (n + 1), LamT (n + 1) ℓ 0 (K' + 1) m c *
        gaussQi (((n - m : ℕ) : ℤ) + c) (n - m) := by
  rw [n10_Hpart, sum_piFinset_tupS (n + 1) (K' + 1 + 1) (fun e ↦
    if nS e (K' + 1 + 1) = n ∧ cS ℓ 0 e (K' + 1) = (c : ℤ) then
      n10_hTerm (qi : K⸨X⸩) ℓ 0 (K' + 1) e else 0), tupS, ← sum_range_reflect]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [mem_range] at hm
  rw [LamT, mul_comm, ← tupS_mul_left, show n + 1 - 1 - m = n - m by omega]
  refine tupS_congr _ _ fun e ↦ ?_
  rw [nS_update_succ, cS_update _ _ _ _ _ _ le_rfl, n10_hTerm_wt, wt_update _ _ _ _ _ _ le_rfl,
    Function.update_self, cS_update _ _ _ _ _ _ le_rfl]
  by_cases h : nS e (K' + 1) = m ∧ cS ℓ 0 e (K' + 1) = c
  · rw [ite_eq_left ⟨by omega, h.2⟩, ite_eq_left h, h.2, mul_comm]
  · rw [ite_eq_right (fun h' ↦ h ⟨by omega, h'.2⟩), ite_eq_right h, mul_zero]

/-- **The terms of `H_n(k, ℓ; 0; 1/Q)` with `c_{k−1} = c = 2(k − 1)n + ℓ − 1 − 2P`** add up to
`Q^{−(k−1)n(n+1)}·g_n(P; Q)` (Lemmas P366 and P367). -/
theorem n10_Hpart_gordon (ℓ K' n c P : ℕ) (hℓ : 1 ≤ ℓ ∧ ℓ ≤ K' + 2)
    (h : c + 2 * P = 2 * (K' + 1) * n + ℓ - 1) :
    n10_Hpart (qi : K⸨X⸩) ℓ 0 (K' + 1) n c =
      (((sL : K⸨X⸩) ^ 2) ^ ((K' + 1) * n * (n + 1)))⁻¹ *
        n10_gordon ((sL : K⸨X⸩) ^ 2) (K' + 1) ℓ (K' + 2) (2 * n) P := by
  have hg := n10_H_graded ((sL : K⸨X⸩) ^ 2) sL2_ne_zero ℓ 0 (K' + 1) n (P + n + 1) (by norm_num)
    hℓ (by omega) c
  rw [← qi_eq] at hg
  rw [hg, ← n10_lemmaP367 ((sL : K⸨X⸩) ^ 2) (K' + 1) ℓ (K' + 1 + 1) (2 * n) P (P + n + 1)
    hℓ ⟨by omega, le_rfl⟩ (fun _ ↦ by omega) (by omega)]
  congr 1
  · rw [← zpow_natCast ((sL : K⸨X⸩) ^ 2) ((K' + 1) * n * (n + 1)), ← zpow_neg]
    congr 1
    push_cast
    ring
  · refine sum_congr rfl fun v _ ↦ ?_
    rw [show 2 * (n : ℤ) - ((0 : ℕ) : ℤ) + 1 = ((2 * n : ℕ) : ℤ) + 1 by push_cast; ring]
    refine if_congr ?_ rfl rfl
    have h' : (c : ℤ) + 2 * P = 2 * ((K' : ℤ) + 1) * n + ℓ - 1 := by
      have : ((c + 2 * P : ℕ) : ℤ) = ((2 * (K' + 1) * n + ℓ - 1 : ℕ) : ℤ) := by rw [h]
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      linarith
    constructor
    · intro h1
      have : (n10_parts (K' + 1) (extDn v) : ℤ) = P := by push_cast at h1; linarith
      exact_mod_cast this
    · intro h1
      rw [h1]; push_cast; linarith

theorem n10_Hpart_zero (ℓ K' n c : ℕ) (hℓ : 1 ≤ ℓ ∧ ℓ ≤ K' + 2)
    (h : ∀ P : ℕ, c + 2 * P ≠ 2 * (K' + 1) * n + ℓ - 1) :
    n10_Hpart (qi : K⸨X⸩) ℓ 0 (K' + 1) n c = 0 := by
  have hg := n10_H_graded ((sL : K⸨X⸩) ^ 2) sL2_ne_zero ℓ 0 (K' + 1) n (n + 1) (by norm_num)
    hℓ (by omega) c
  rw [← qi_eq] at hg
  rw [hg, sum_eq_zero, mul_zero]
  intro v _
  rw [ite_eq_right]
  intro h1
  refine h (n10_parts (K' + 1) (extDn v)) ?_
  have : ((c + 2 * n10_parts (K' + 1) (extDn v) : ℕ) : ℤ) =
      ((2 * (K' + 1) * n + ℓ - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast at h1 ⊢
    linarith
  exact_mod_cast this

/-- `H_n(k, ℓ; 0; q)` by the value of `c_{k−1}`, which is `2(k − 1)n + ℓ − 1 − 2(N₁ + ⋯)`. -/
theorem n10_H_eq_sum_Hpart {R : Type*} [CommRing R] (q : R) (ℓ K₀ n : ℕ)
    (hℓ : 1 ≤ ℓ ∧ ℓ ≤ K₀ + 1) :
    n10_H q ℓ 0 K₀ n = ∑ c ∈ range (2 * K₀ * n + ℓ), n10_Hpart q ℓ 0 K₀ n (c : ℤ) := by
  simp only [n10_H, n10_Hpart]
  rw [sum_comm]
  refine sum_congr rfl fun d _ ↦ ?_
  by_cases h : nS (extDn d) (K₀ + 1) = n
  · rw [ite_eq_left h]
    have hc := n10_cS_last ℓ 0 K₀ hℓ (extDn d)
    have h0 := n10_cS_nonneg ℓ (extDn d) K₀
    obtain ⟨c0, hc0⟩ : ∃ c0 : ℕ, cS ℓ 0 (extDn d) K₀ = c0 :=
      ⟨_, (Int.toNat_of_nonneg h0).symm⟩
    have hlt : c0 < 2 * K₀ * n + ℓ := by
      rw [hc0, h] at hc
      have h1 : (0 : ℤ) ≤ (n10_parts K₀ (fun r ↦ extDn d (r + 1)) : ℤ) := by positivity
      have h2 : (c0 : ℤ) < ((2 * K₀ * n + ℓ : ℕ) : ℤ) := by push_cast at hc ⊢; linarith
      exact_mod_cast h2
    rw [sum_eq_single c0]
    · rw [ite_eq_left ⟨h, hc0⟩]
    · intro c _ hne
      rw [ite_eq_right]
      rintro ⟨-, h2⟩
      rw [hc0] at h2
      exact hne (by exact_mod_cast h2.symm)
    · intro hn
      exact absurd (mem_range.2 hlt) hn
  · rw [ite_eq_right h]
    refine (sum_eq_zero fun c _ ↦ ?_).symm
    rw [ite_eq_right]
    exact fun h' ↦ h h'.1

lemma n10_sum_anti {M : Type*} [AddCommMonoid M] (c : ℕ) (f : ℕ → ℕ → M) :
    ∑ p ∈ antidiagonal c, f p.1 p.2 = ∑ κ ∈ range (c + 1), f (c - κ) κ := by
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f j i) c]
  exact Finset.Nat.sum_antidiagonal_swap (f := fun p ↦ f p.2 p.1)

/-- **The part `s + κ = c` of `Σ T_ℓ[s, κ]·Q^{−κn}`** is the sum of the terms of
`H_n(k, ℓ; 0; 1/Q)` with `c_{k−1} = c`. -/
theorem n10_Tgen_part (ℓ K' n c : ℕ) :
    ∑ p ∈ antidiagonal c, Tgen (K := K) ℓ 0 K' ((p.1 : ℤ) + p.2) p.2 *
        (((sL : K⸨X⸩) ^ 2) ^ (p.2 * n))⁻¹ = n10_Hpart (qi : K⸨X⸩) ℓ 0 (K' + 1) n c := by
  rw [n10_Hpart_eq, ← n10_Tgen_sum, n10_sum_anti c (fun s κ ↦
    Tgen (K := K) ℓ 0 K' ((s : ℤ) + κ) κ * (((sL : K⸨X⸩) ^ 2) ^ (κ * n))⁻¹)]
  refine sum_congr rfl fun κ hκ ↦ ?_
  rw [mem_range] at hκ
  have hq : ((qi : K⸨X⸩) ^ n) ^ κ = (((sL : K⸨X⸩) ^ 2) ^ (κ * n))⁻¹ := by
    rw [qi_eq, inv_pow, inv_pow, mul_comm κ n, pow_mul ((sL : K⸨X⸩) ^ 2) n κ]
  rw [show (((c - κ : ℕ) : ℤ) + κ) = c by omega, hq]

/-- The main identity of Corollary 138. -/
theorem n10_cor138_main (K' ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ K' + 2) (n c P : ℕ)
    (h : c + 2 * P = 2 * (K' + 1) * n + ℓ - 1) :
    ((sL : K⸨X⸩) ^ 2; (sL : K⸨X⸩) ^ 2)_c *
        n10_gordon ((sL : K⸨X⸩) ^ 2) (K' + 1) ℓ (K' + 2) (2 * n) P =
      ((sL : K⸨X⸩) ^ 2) ^ ((K' + 1) * n * (n + 1)) * ∑ p ∈ antidiagonal c,
        (-1 : K⸨X⸩) ^ p.1 * qChoose ((sL : K⸨X⸩) ^ 2) c p.1 *
          (((sL : K⸨X⸩) ^ 2) ^ (p.2 * n))⁻¹ *
          ∑ ρ ∈ (Icc (1 : ℤ) (K' + 2)).filter (fun ρ ↦ (2 : ℤ) ∣ ρ - p.2 - 1),
            sL ^ (((p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 - 2 * p.2 + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ)) / 2) *
              Xq (K' + 2) p.1 ℓ ρ * Xt (K' + 2) p.2 1 ρ := by
  have h1 := n10_Tgen_part (K := K) ℓ K' n c
  rw [n10_Hpart_gordon ℓ K' n c P ⟨hℓ, hℓk⟩ h] at h1
  have hE : ((sL : K⸨X⸩) ^ 2) ^ ((K' + 1) * n * (n + 1)) ≠ 0 := pow_ne_zero _ sL2_ne_zero
  have hg : n10_gordon ((sL : K⸨X⸩) ^ 2) (K' + 1) ℓ (K' + 2) (2 * n) P =
      ((sL : K⸨X⸩) ^ 2) ^ ((K' + 1) * n * (n + 1)) * ∑ p ∈ antidiagonal c,
        Tgen (K := K) ℓ 0 K' ((p.1 : ℤ) + p.2) p.2 * (((sL : K⸨X⸩) ^ 2) ^ (p.2 * n))⁻¹ := by
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hE, one_mul]
  rw [hg, mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hm := m29a (K := K) K' ℓ hℓ hℓk p.1 p.2
  rw [map_poch, map_poch, Qt_eq2] at hm
  have h3 := qChoose_mul_qPochhammer_mul_qPochhammer (q := (sL : K⸨X⸩) ^ 2)
    (show p.1 ≤ c by omega)
  rw [show c - p.1 = p.2 by omega] at h3
  have hneg : ((-1 : K⸨X⸩) ^ p.1) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hfil : ∑ ρ ∈ (Icc (1 : ℤ) (K' + 2)).filter (fun ρ ↦ (2 : ℤ) ∣ ρ - p.2 - 1),
      sL ^ (((p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 - 2 * p.2 + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ)) / 2) *
        Xq (K := K) (K' + 2) p.1 ℓ ρ * Xt (K' + 2) p.2 1 ρ =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
        sL ^ (((p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 - 2 * p.2 + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ)) / 2) *
          Xq (K := K) (K' + 2) p.1 ℓ ρ * Xt (K' + 2) p.2 1 ρ := by
    refine sum_filter_of_ne fun ρ _ hne ↦ ?_
    by_contra hnd
    apply hne
    rw [Xt_eq, XX_odd _ _ _ _ _ (fun hd ↦ hnd (by omega)), mul_zero]
  rw [hfil]
  linear_combination
    (-(Tgen (K := K) ℓ 0 K' ((p.1 : ℤ) + p.2) p.2 * (((sL : K⸨X⸩) ^ 2) ^ (p.2 * n))⁻¹)) * h3 +
    ((-1 : K⸨X⸩) ^ p.1 * qChoose ((sL : K⸨X⸩) ^ 2) c p.1 *
      (((sL : K⸨X⸩) ^ 2) ^ (p.2 * n))⁻¹) * hm -
    (qChoose ((sL : K⸨X⸩) ^ 2) c p.1 * ((sL : K⸨X⸩) ^ 2; (sL : K⸨X⸩) ^ 2)_p.1 *
      ((sL : K⸨X⸩) ^ 2; (sL : K⸨X⸩) ^ 2)_p.2 * Tgen (K := K) ℓ 0 K' ((p.1 : ℤ) + p.2) p.2 *
      (((sL : K⸨X⸩) ^ 2) ^ (p.2 * n))⁻¹) * hneg

/-- **Corollary 138** (v271). For `n, P ≥ 0` let `g_n(P; Q)` be the generating function, by
size, of the partitions with parts at most `2n`, exactly `P` parts, at most `ℓ − 1` parts equal
to `1`, at most `k − 1` parts equal to `2n`, and `f_j + f_{j+1} ≤ k − 1`, and put
`c = 2(k − 1)n + ℓ − 1 − 2P`. If `c < 0` then `g_n(P) = 0`, and if `c ≥ 0`:

`(Q)_c·g_n(P; Q) = Q^{(k−1)n(n+1)}·Σ_{s+κ=c} (−1)ˢ[c; s]·Q^{−κn}·
Σ_{1≤ρ≤k, ρ≡κ+1 (2)} Q^{E₁}·X_s(ℓ, ρ)·X̃_κ(1, ρ)`, `E₁ = (s² + κ² − 2κ + (ℓ − 1)(ℓ + 3 − 2ρ))/4`.

Equivalently `H_n(k, ℓ; 0; 1/Q) = Σ_{s,κ} T_ℓ[s, κ]·Q^{−κn}`, where only `s + κ = c` with
`0 ≤ c ≤ 2(k − 1)n + ℓ − 1` (and `c ≡ ℓ − 1` mod `2`) contributes and the part with `s + κ = c`
is `Q^{−(k−1)n(n+1)}·g_n(P)`.

Scope: in `K((s))`, `Q = s²` (`Q^{E₁}` is `s^{2E₁}`), over any field `K`; `k = K' + 2 ≥ 2`,
`1 ≤ ℓ ≤ k`, all `n ≥ 0`. `g_n(P; Q)` is `n10_gordon Q (k − 1) ℓ k (2n) P`, the sum of `Q^{size}`
over the tuples of frequencies `f₁, …, f_{2n}` with sum `P` (`N10W5.lean`); `X_s`, `X̃_κ` are
`Xq`, `Xt`, and `T_ℓ[s, κ]` is `Tgen ℓ 0 K' (s + κ) κ`, as in Observation M29 (a) (`M29a`);
`H_n(k, ℓ; 0; q)` is `n10_H` (`N10P366.lean`, from the definition). The five clauses: `c < 0`;
the identity for `c ≥ 0`; the part `s + κ = c` of `Σ T_ℓ[s, κ]Q^{−κn}`; the parts with
`c > 2(k − 1)n + ℓ − 1` or `c ≢ ℓ − 1` are `0`; `H_n(1/Q)` is the sum of the parts with
`c ≤ 2(k − 1)n + ℓ − 1`. Lemma P367 is proved in `N10P367.lean` (no hypothesis); Theorem 143 of
v146 enters as `m29a`.

[formalises: v271 Corollary 138] -/
theorem n10_corollary138 (K' ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ K' + 2) (n : ℕ) :
    (∀ P : ℕ, 2 * (K' + 1) * n + ℓ - 1 < 2 * P →
      n10_gordon ((sL : K⸨X⸩) ^ 2) (K' + 1) ℓ (K' + 2) (2 * n) P = 0) ∧
    (∀ c P : ℕ, c + 2 * P = 2 * (K' + 1) * n + ℓ - 1 →
      ((sL : K⸨X⸩) ^ 2; (sL : K⸨X⸩) ^ 2)_c *
          n10_gordon ((sL : K⸨X⸩) ^ 2) (K' + 1) ℓ (K' + 2) (2 * n) P =
        ((sL : K⸨X⸩) ^ 2) ^ ((K' + 1) * n * (n + 1)) * ∑ p ∈ antidiagonal c,
          (-1 : K⸨X⸩) ^ p.1 * qChoose ((sL : K⸨X⸩) ^ 2) c p.1 *
            (((sL : K⸨X⸩) ^ 2) ^ (p.2 * n))⁻¹ *
            ∑ ρ ∈ (Icc (1 : ℤ) (K' + 2)).filter (fun ρ ↦ (2 : ℤ) ∣ ρ - p.2 - 1),
              sL ^ (((p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 - 2 * p.2 +
                  ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ)) / 2) *
                Xq (K' + 2) p.1 ℓ ρ * Xt (K' + 2) p.2 1 ρ) ∧
    (∀ c P : ℕ, c + 2 * P = 2 * (K' + 1) * n + ℓ - 1 →
      ∑ p ∈ antidiagonal c, Tgen (K := K) ℓ 0 K' ((p.1 : ℤ) + p.2) p.2 *
          (((sL : K⸨X⸩) ^ 2) ^ (p.2 * n))⁻¹ =
        (((sL : K⸨X⸩) ^ 2) ^ ((K' + 1) * n * (n + 1)))⁻¹ *
          n10_gordon ((sL : K⸨X⸩) ^ 2) (K' + 1) ℓ (K' + 2) (2 * n) P) ∧
    (∀ c : ℕ, (∀ P : ℕ, c + 2 * P ≠ 2 * (K' + 1) * n + ℓ - 1) →
      ∑ p ∈ antidiagonal c, Tgen (K := K) ℓ 0 K' ((p.1 : ℤ) + p.2) p.2 *
          (((sL : K⸨X⸩) ^ 2) ^ (p.2 * n))⁻¹ = 0) ∧
    n10_H (((sL : K⸨X⸩) ^ 2)⁻¹) ℓ 0 (K' + 1) n = ∑ c ∈ range (2 * (K' + 1) * n + ℓ),
      ∑ p ∈ antidiagonal c, Tgen (K := K) ℓ 0 K' ((p.1 : ℤ) + p.2) p.2 *
        (((sL : K⸨X⸩) ^ 2) ^ (p.2 * n))⁻¹ := by
  refine ⟨fun P hP ↦ ?_, fun c P h ↦ n10_cor138_main K' ℓ hℓ hℓk n c P h, fun c P h ↦ ?_,
    fun c h ↦ ?_, ?_⟩
  · rw [n10_gordon_eq_gl _ (K' + 1) ℓ (K' + 2) (2 * n) P ⟨hℓ, by omega⟩ ⟨by omega, le_rfl⟩
      (fun _ ↦ by omega)]
    refine n10_gl_zero _ _ _ _ _ _ ?_
    have e : ((2 * (K' + 1) * n + ℓ - 1 : ℕ) : ℤ) < ((2 * P : ℕ) : ℤ) := by exact_mod_cast hP
    rw [Nat.cast_sub (by omega)] at e
    have e1 : ((K' + 1 + 1 - ℓ : ℕ) : ℤ) = (K' : ℤ) + 2 - ℓ := by omega
    have e2 : ((K' + 1 + 1 - (K' + 2) : ℕ) : ℤ) = 0 := by omega
    rw [e1, e2]
    push_cast at e ⊢
    linarith
  · rw [n10_Tgen_part, n10_Hpart_gordon ℓ K' n c P ⟨hℓ, hℓk⟩ h]
  · rw [n10_Tgen_part, n10_Hpart_zero ℓ K' n c ⟨hℓ, hℓk⟩ h]
  · rw [← qi_eq, n10_H_eq_sum_Hpart _ ℓ (K' + 1) n ⟨hℓ, hℓk⟩]
    exact sum_congr rfl fun c _ ↦ (n10_Tgen_part ℓ K' n c).symm

/-! ## (1.3) of Bringmann, Lovejoy and Rolen -/

lemma n10_parts_le (K₀ : ℕ) (v : ℕ → ℕ) : n10_parts K₀ v ≤ K₀ * nS v K₀ := by
  have h : ∀ j ∈ range K₀, n10_NN K₀ v j ≤ nS v K₀ := by
    intro j _
    rw [n10_NN, nS, range_eq_Ico]
    exact sum_le_sum_of_subset (Ico_subset_Ico_left (Nat.zero_le j))
  calc n10_parts K₀ v ≤ ∑ _j ∈ range K₀, nS v K₀ := sum_le_sum h
    _ = K₀ * nS v K₀ := by rw [sum_const, card_range, smul_eq_mul]

/-- **(1.3) of Bringmann, Lovejoy and Rolen**: `H_n(k, ℓ; b; 1/Q) = Q^{(k−1)bn−(k−1)n(n+1)}·
G_{k−1,ℓ,k;2n−b+1}(Q)`, where `G` is the generating function of the partitions with parts at
most `2n − b`, `f₁ ≤ ℓ − 1` and `f_j + f_{j+1} ≤ k − 1` (the sum of `n10_gordon` over the number
of parts `P`; partitions with more than `(k − 1)n + n` parts do not occur). Over any field,
`Q ≠ 0`, `k = K₀ + 1`, `1 ≤ ℓ ≤ k`, `b ∈ {0, 1}`, `b ≤ 2n`. From `n10_H_eq` (Lemma P366) and
`n10_lemmaP367` (so with Warnaar's Theorem 5 proved, not assumed). -/
theorem n10_H_eq_gordon {F : Type*} [Field F] (Q : F) (hQ : Q ≠ 0) (ℓ b K₀ n : ℕ) (hb : b ≤ 1)
    (hℓ : 1 ≤ ℓ ∧ ℓ ≤ K₀ + 1) (hn : b ≤ 2 * n) :
    n10_H Q⁻¹ ℓ b K₀ n = Q ^ ((K₀ : ℤ) * b * n - K₀ * n * (n + 1)) *
      ∑ P ∈ range (K₀ * n + n + 1), n10_gordon Q K₀ ℓ (K₀ + 1) (2 * n - b) P := by
  rw [n10_H_eq Q hQ ℓ b K₀ n (K₀ * n + n + 1) hb hℓ.1 (by omega)]
  congr 1
  have hP : ∀ P ∈ range (K₀ * n + n + 1), n10_gordon Q K₀ ℓ (K₀ + 1) (2 * n - b) P =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin K₀ ↦ range (K₀ * n + n + 1)),
        (if n10_parts K₀ (extDn v) = P then
          n10_w5Term Q K₀ ℓ (K₀ + 1) (((2 * n - b : ℕ) : ℤ) + 1) (extDn v) else 0) :=
    fun P hP ↦ (n10_lemmaP367 Q K₀ ℓ (K₀ + 1) (2 * n - b) P (K₀ * n + n + 1) hℓ
      ⟨by omega, le_rfl⟩ (fun _ ↦ by omega) (mem_range.1 hP)).symm
  rw [sum_congr rfl hP, sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_ite_eq (range (K₀ * n + n + 1)) (n10_parts K₀ (extDn v))
    (fun _ ↦ n10_w5Term Q K₀ ℓ (K₀ + 1) (((2 * n - b : ℕ) : ℤ) + 1) (extDn v)),
    show ((2 * n - b : ℕ) : ℤ) + 1 = 2 * (n : ℤ) - b + 1 by omega]
  split_ifs with h
  · rfl
  · refine n10_w5Term_big Q ℓ b K₀ n _ ?_
    rw [mem_range] at h
    have h1 := n10_parts_le K₀ (extDn v)
    by_contra h2
    have h3 : K₀ * nS (extDn v) K₀ ≤ K₀ * n := Nat.mul_le_mul_left _ (by omega)
    omega

end MockTheta.N10
