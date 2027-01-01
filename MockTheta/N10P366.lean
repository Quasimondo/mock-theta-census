module

public import MockTheta.N10W5
public import MockTheta.LemmaP135
import Mathlib.Tactic

/-!
# v271 Lemma P366: the dictionary between `H_n(k, ℓ; b; 1/Q)` and (W5)

`H_n(k, ℓ; b; q) = Σ_{n₁≤…≤n_{k−1}≤n_k=n} Π_{i=1}^{k−1} q^{n_i²+(1−b)n_i}·
[n_{i+1} − n_i + c_i; n_{i+1} − n_i]`, `c_i = Σ_{r≤i} (2n_r + χ_r) − bi`, of Bringmann, Lovejoy and
Rolen. A tuple is given by its increments `e 0 = n₁`, `e r = n_{r+1} − n_r` (`1 ≤ r ≤ K = k − 1`),
with `n_i = nS e i` and `c_i = cS ℓ b e i` as in `M29.lean`; `n10_hTerm` is its term and `n10_H`
the sum. With `ν_j = n_{j+1} − n_j = e j`, that is `v r = e (r + 1)` in the notation of
`N10W5.lean`:

* `n10_cS_eq_m`: `c_j = m_j`, so the binomial coefficients are those of (W5);
* `n10_cS_last`: `c_{k−1} = (k − 1)(2n − b) + ℓ − 1 − 2(N₁ + ⋯ + N_{k−1})`;
* `n10_hTerm_eq`: the term at `1/Q` is `Q^{(k−1)bn−(k−1)n(n+1)}` times the term of (W5) at `Q`;
* `n10_H_eq`: `H_n(k, ℓ; b; 1/Q)` is `Q^{(k−1)bn−(k−1)n(n+1)}` times the sum (W5);
* `n10_lemmaP366`: Lemma P366.
-/

@[expose] public section

open Finset

namespace MockTheta.N10

open MockTheta.V152 MockTheta.RS

/-! ## The terms of `H_n` -/

/-- The term of the tuple with the increments `e` in `H_n(k, ℓ; b; q)`, `k = K + 1`,
`n = nS e (K + 1)`: `Π_{i=1}^{K} q^{n_i²+(1−b)n_i}·[n_{i+1} − n_i + c_i; n_{i+1} − n_i]`. -/
noncomputable def n10_hTerm {R : Type*} [CommRing R] (q : R) (ℓ b K : ℕ) (e : ℕ → ℕ) : R :=
  ∏ r ∈ range K, (q ^ (nS e (r + 1) ^ 2 + (1 - b) * nS e (r + 1)) *
    n10_gauss q ((e (r + 1) : ℤ) + cS ℓ b e (r + 1)) (e (r + 1)))

/-- `H_n(k, ℓ; b; q)`, `k = K + 1`: the sum over the tuples `0 ≤ n₁ ≤ ⋯ ≤ n_K ≤ n`, written with
the increments `d = (n₁, n₂ − n₁, …, n − n_K)`. -/
noncomputable def n10_H {R : Type*} [CommRing R] (q : R) (ℓ b K n : ℕ) : R :=
  ∑ d ∈ Fintype.piFinset (fun _ : Fin (K + 1) ↦ range (n + 1)),
    if nS (extDn d) (K + 1) = n then n10_hTerm q ℓ b K (extDn d) else 0

/-- The terms of `H_n(k, ℓ; b; q)` with `c_{k−1} = c`. -/
noncomputable def n10_Hpart {R : Type*} [CommRing R] (q : R) (ℓ b K n : ℕ) (c : ℤ) : R :=
  ∑ d ∈ Fintype.piFinset (fun _ : Fin (K + 1) ↦ range (n + 1)),
    if nS (extDn d) (K + 1) = n ∧ cS ℓ b (extDn d) K = c then n10_hTerm q ℓ b K (extDn d) else 0

variable {F : Type*} [Field F]

/-! ## The dictionary -/

/-- `N_{j+1} = n − n_{j+1}`. -/
lemma n10_NN_add_nS (K : ℕ) (e : ℕ → ℕ) (j : ℕ) (hj : j ≤ K) :
    n10_NN K (fun r ↦ e (r + 1)) j + nS e (j + 1) = nS e (K + 1) := by
  rw [n10_NN, sum_Ico_add' (fun r ↦ e r) j K 1, nS, nS, add_comm]
  exact sum_range_add_sum_Ico _ (by omega)

lemma n10_NN_cast (K : ℕ) (e : ℕ → ℕ) (j : ℕ) (hj : j ≤ K) :
    (n10_NN K (fun r ↦ e (r + 1)) j : ℤ) = (nS e (K + 1) : ℤ) - nS e (j + 1) := by
  have := n10_NN_add_nS K e j hj
  omega

/-- `χ₁ + ⋯ + χ_j = min(j, ℓ − 1)`. -/
lemma n10_sum_chiR (ℓ j : ℕ) : ∑ r ∈ range j, chiR ℓ r = ((min j (ℓ - 1) : ℕ) : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ih, chiR]
    split_ifs with h
    · rw [show min (j + 1) (ℓ - 1) = j + 1 by omega, show min j (ℓ - 1) = j by omega]
      push_cast; ring
    · rw [show min (j + 1) (ℓ - 1) = ℓ - 1 by omega, show min j (ℓ - 1) = ℓ - 1 by omega]
      ring

lemma n10_cS_eq (ℓ b : ℕ) (e : ℕ → ℕ) (j : ℕ) :
    cS ℓ b e j = 2 * ∑ r ∈ range j, (nS e (r + 1) : ℤ) + ((min j (ℓ - 1) : ℕ) : ℤ) - b * j := by
  rw [cS, sum_add_distrib, n10_sum_chiR, mul_sum]

/-- **`c_j = m_j`**: the binomial coefficients of `H_n(k, ℓ; b)` are those of (W5) for
`K = k − 1`, `i = ℓ`, `i′ = k`, `L = 2n − b + 1`. -/
theorem n10_cS_eq_m (ℓ b K : ℕ) (e : ℕ → ℕ) (j : ℕ) (hj : j < K) :
    cS ℓ b e (j + 1) =
      n10_m K ℓ (K + 1) (2 * (nS e (K + 1) : ℤ) - b + 1) (fun r ↦ e (r + 1)) j := by
  rw [n10_cS_eq, n10_m, sum_congr rfl fun r hr ↦
    n10_NN_cast K e r (by rw [mem_range] at hr; omega), sum_sub_distrib, sum_const, card_range,
    show min (j + 1) (K + 1 - 1) = j + 1 by omega]
  push_cast
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- **`c_{k−1} = (k − 1)(2n − b) + ℓ − 1 − 2(N₁ + ⋯ + N_{k−1})`.** -/
theorem n10_cS_last (ℓ b K : ℕ) (hℓ : 1 ≤ ℓ ∧ ℓ ≤ K + 1) (e : ℕ → ℕ) :
    cS ℓ b e K = (K : ℤ) * (2 * (nS e (K + 1) : ℤ) - b) + ℓ - 1 -
      2 * (n10_parts K (fun r ↦ e (r + 1)) : ℤ) := by
  rw [n10_cS_eq, n10_parts, Nat.cast_sum, sum_congr rfl fun r hr ↦
    n10_NN_cast K e r (by rw [mem_range] at hr; omega), sum_sub_distrib, sum_const, card_range,
    show min K (ℓ - 1) = ℓ - 1 by omega, Nat.cast_sub hℓ.1]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- `[a + c; a]` at `1/Q` is `Q^{−ac}[a + c; a]` at `Q`. -/
lemma n10_gauss_inv (Q : F) (hQ : Q ≠ 0) (a : ℕ) (c : ℤ) :
    n10_gauss Q⁻¹ ((a : ℤ) + c) a = Q ^ (-((a : ℤ) * c)) * n10_gauss Q ((a : ℤ) + c) a := by
  rcases lt_or_ge c 0 with h | h
  · rw [n10_gauss_eq_zero _ _ _ (by omega), n10_gauss_eq_zero _ _ _ (by omega), mul_zero]
  · obtain ⟨c, rfl⟩ : ∃ c' : ℕ, c = c' := ⟨c.toNat, by omega⟩
    rw [n10_gauss_nat, n10_gauss_nat, ← qChoose_inv hQ (c + a) a (by omega),
      show c + a - a = c by omega, mul_left_comm, ← zpow_natCast Q (a * c), ← zpow_add₀ hQ]
    push_cast
    rw [neg_add_cancel, zpow_zero, mul_one]

lemma n10_prod_zpow (Q : F) (hQ : Q ≠ 0) (s : Finset ℕ) (z : ℕ → ℤ) :
    ∏ r ∈ s, Q ^ z r = Q ^ ∑ r ∈ s, z r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ hQ]

/-- The exponent of `Q` in the term of `H_n` at `1/Q`. -/
lemma n10_exp_dict (ℓ b K : ℕ) (hb : b ≤ 1) (hℓ : 1 ≤ ℓ) (e : ℕ → ℕ) :
    ∑ r ∈ range K, (-((nS e (r + 1) ^ 2 + (1 - b) * nS e (r + 1) : ℕ) : ℤ) -
        (e (r + 1) : ℤ) * cS ℓ b e (r + 1)) =
      (K : ℤ) * b * nS e (K + 1) - K * nS e (K + 1) * (nS e (K + 1) + 1) +
        ((∑ j ∈ range K, n10_NN K (fun r ↦ e (r + 1)) j ^ 2 +
          ∑ j ∈ Ico (ℓ - 1) K, n10_NN K (fun r ↦ e (r + 1)) j : ℕ) : ℤ) := by
  set n : ℤ := (nS e (K + 1) : ℤ) with hn
  set N : ℕ → ℕ := n10_NN K (fun r ↦ e (r + 1)) with hN
  set γ : ℕ → ℤ := fun t ↦ 2 * (nS e (t + 1) : ℤ) + chiR ℓ t - b with hγ
  have hc : ∀ r, cS ℓ b e (r + 1) = ∑ t ∈ range (r + 1), γ t := by
    intro r
    rw [cS, hγ, sum_sub_distrib, sum_const, card_range]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have habel : ∑ r ∈ range K, (e (r + 1) : ℤ) * cS ℓ b e (r + 1) =
      ∑ t ∈ range K, γ t * N t := by
    have h := sum_Ico_Ico_comm 0 K (fun t r ↦ γ t * (e (r + 1) : ℤ))
    simp only [← range_eq_Ico] at h
    rw [sum_congr rfl fun r _ ↦ by rw [hc r, mul_sum],
      sum_congr rfl fun r _ ↦ sum_congr rfl fun t _ ↦ mul_comm _ _, ← h]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [hN, n10_NN, Nat.cast_sum, mul_sum]
  have hpt : ∀ t ∈ range K, -((nS e (t + 1) ^ 2 + (1 - b) * nS e (t + 1) : ℕ) : ℤ) -
      γ t * N t = (b : ℤ) * n - n * (n + 1) + (N t : ℤ) ^ 2 +
        (if ℓ - 1 ≤ t then (N t : ℤ) else 0) := by
    intro t ht
    rw [mem_range] at ht
    have h1 : (nS e (t + 1) : ℤ) = n - N t := by
      have := n10_NN_cast K e t (by omega)
      rw [hn, hN]; omega
    have h2 : ((1 - b : ℕ) : ℤ) = 1 - b := by omega
    rw [hγ]
    simp only []
    push_cast
    rw [h1, h2, chiR]
    split_ifs with h3 h4 h4
    · omega
    · ring
    · ring
    · omega
  have hfil : ∑ t ∈ range K, (if ℓ - 1 ≤ t then (N t : ℤ) else 0) =
      ∑ t ∈ Ico (ℓ - 1) K, (N t : ℤ) := by
    rw [← sum_filter]
    congr 1
    ext t
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [sum_sub_distrib, habel, ← sum_sub_distrib, sum_congr rfl hpt, sum_add_distrib,
    sum_add_distrib, sum_const, card_range, hfil]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- **The term of a tuple of `H_n(k, ℓ; b; 1/Q)`** is `Q^{(k−1)bn−(k−1)n(n+1)}` times the term of
`ν_j = n_{j+1} − n_j` in (W5) for `K = k − 1`, `i = ℓ`, `i′ = k`, `L = 2n − b + 1`. -/
theorem n10_hTerm_eq (Q : F) (hQ : Q ≠ 0) (ℓ b K : ℕ) (hb : b ≤ 1) (hℓ : 1 ≤ ℓ) (e : ℕ → ℕ) :
    n10_hTerm Q⁻¹ ℓ b K e =
      Q ^ ((K : ℤ) * b * nS e (K + 1) - K * nS e (K + 1) * (nS e (K + 1) + 1)) *
        n10_w5Term Q K ℓ (K + 1) (2 * (nS e (K + 1) : ℤ) - b + 1) (fun r ↦ e (r + 1)) := by
  have hg : ∀ r ∈ range K, Q⁻¹ ^ (nS e (r + 1) ^ 2 + (1 - b) * nS e (r + 1)) *
      n10_gauss Q⁻¹ ((e (r + 1) : ℤ) + cS ℓ b e (r + 1)) (e (r + 1)) =
      Q ^ (-((nS e (r + 1) ^ 2 + (1 - b) * nS e (r + 1) : ℕ) : ℤ) -
        (e (r + 1) : ℤ) * cS ℓ b e (r + 1)) *
      n10_gauss Q ((e (r + 1) : ℤ) + n10_m K ℓ (K + 1) (2 * (nS e (K + 1) : ℤ) - b + 1)
        (fun r ↦ e (r + 1)) r) (e (r + 1)) := by
    intro r hr
    rw [n10_gauss_inv Q hQ, ← n10_cS_eq_m ℓ b K e r (mem_range.1 hr), inv_pow, ← zpow_natCast,
      ← zpow_neg, ← mul_assoc, ← zpow_add₀ hQ, sub_eq_add_neg]
  rw [n10_hTerm, n10_w5Term, prod_congr rfl hg, prod_mul_distrib, n10_prod_zpow Q hQ,
    n10_exp_dict ℓ b K hb hℓ e, zpow_add₀ hQ, zpow_natCast]
  ring

/-! ## The sum over the tuples -/

lemma n10_extDn_tail {K : ℕ} (d : Fin (K + 1) → ℕ) :
    extDn (Fin.tail d) = fun r ↦ extDn d (r + 1) := by
  funext r
  simp only [extDn]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · rfl

lemma n10_nS_extDn {M : ℕ} (d : Fin M → ℕ) : nS (extDn d) M = ∑ j, d j := by
  rw [nS, ← Fin.sum_univ_eq_sum_range (fun r ↦ extDn d r) M]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [extDn]

lemma n10_nS_succ_tail {K : ℕ} (d : Fin (K + 1) → ℕ) :
    nS (extDn d) (K + 1) = d 0 + nS (extDn (Fin.tail d)) K := by
  rw [n10_nS_extDn, n10_nS_extDn, Fin.sum_univ_succ]
  rfl

/-- The tuples `n₁ ≤ ⋯ ≤ n_K ≤ n` are the `ν = (n₂ − n₁, …, n − n_K)` with `N₁ ≤ n`. -/
lemma n10_sum_tail {M : Type*} [AddCommMonoid M] (n K B : ℕ) (hB : n < B)
    (g : (Fin K → ℕ) → M) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin (K + 1) ↦ range (n + 1)),
        (if nS (extDn d) (K + 1) = n then g (Fin.tail d) else 0) =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin K ↦ range B),
        (if nS (extDn v) K ≤ n then g v else 0) := by
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun d ↦ Fin.tail d) (fun v ↦ Fin.cons (n - nS (extDn v) K) v)
    ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [mem_filter, Fintype.mem_piFinset] at hd ⊢
    refine ⟨fun j ↦ mem_range.2 ?_, ?_⟩
    · have := mem_range.1 (hd.1 j.succ)
      change d j.succ < B
      omega
    · have := n10_nS_succ_tail d
      omega
  · intro v hv
    rw [mem_filter, Fintype.mem_piFinset] at hv ⊢
    refine ⟨fun j ↦ mem_range.2 ?_, ?_⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) j
      · rw [Fin.cons_zero]; omega
      · rw [Fin.cons_succ]
        have : v j ≤ nS (extDn v) K := by
          rw [n10_nS_extDn]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
        omega
    · rw [n10_nS_succ_tail, Fin.cons_zero, Fin.tail_cons]
      omega
  · intro d hd
    rw [mem_filter] at hd
    have := n10_nS_succ_tail d
    change Fin.cons (n - nS (extDn (Fin.tail d)) K) (Fin.tail d) = d
    rw [show n - nS (extDn (Fin.tail d)) K = d 0 by omega, Fin.cons_self_tail]
  · intro v _
    exact Fin.tail_cons _ _
  · intro d _
    rfl

/-- A term of (W5) for `L = 2n − b + 1` with `N₁ > n` is `0` (`m₁ < 0`). -/
lemma n10_w5Term_big (Q : F) (ℓ b K : ℕ) (n : ℕ) (v : ℕ → ℕ) (h : n < nS v K) :
    n10_w5Term Q K ℓ (K + 1) (2 * (n : ℤ) - b + 1) v = 0 := by
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | h0
    · simp [nS] at h
    · exact h0
  rw [n10_w5Term, prod_eq_zero (mem_range.2 hK), mul_zero]
  refine n10_gauss_eq_zero _ _ _ ?_
  have h1 : n10_NN K v 0 = nS v K := by rw [n10_NN, nS, range_eq_Ico]
  rw [n10_m, sum_range_one, h1]
  have h2 : (((min (0 + 1) (ℓ - 1) : ℕ) : ℤ)) ≤ 1 := by omega
  have h3 : (((min (0 + 1) (K + 1 - 1) : ℕ) : ℤ)) ≤ 1 := by omega
  have h4 : (n : ℤ) + 1 ≤ nS v K := by omega
  have h5 : (0 : ℤ) ≤ b := by positivity
  push_cast at h2 h3 ⊢
  linarith

/-- **`H_n(k, ℓ; b; 1/Q) = Q^{(k−1)bn−(k−1)n(n+1)}·(W5)`** for `K = k − 1`, `i = ℓ`, `i′ = k`,
`L = 2n − b + 1`: the sum of all terms of (W5) (those with some `ν_j ≥ B > n` are `0`). -/
theorem n10_H_eq (Q : F) (hQ : Q ≠ 0) (ℓ b K n B : ℕ) (hb : b ≤ 1) (hℓ : 1 ≤ ℓ) (hB : n < B) :
    n10_H Q⁻¹ ℓ b K n = Q ^ ((K : ℤ) * b * n - K * n * (n + 1)) *
      ∑ v ∈ Fintype.piFinset (fun _ : Fin K ↦ range B),
        n10_w5Term Q K ℓ (K + 1) (2 * (n : ℤ) - b + 1) (extDn v) := by
  rw [n10_H, mul_sum]
  have h1 : ∀ d ∈ Fintype.piFinset (fun _ : Fin (K + 1) ↦ range (n + 1)),
      (if nS (extDn d) (K + 1) = n then n10_hTerm Q⁻¹ ℓ b K (extDn d) else 0) =
      if nS (extDn d) (K + 1) = n then Q ^ ((K : ℤ) * b * n - K * n * (n + 1)) *
        n10_w5Term Q K ℓ (K + 1) (2 * (n : ℤ) - b + 1) (extDn (Fin.tail d)) else 0 := by
    intro d _
    split_ifs with h
    · rw [n10_hTerm_eq Q hQ ℓ b K hb hℓ, h, n10_extDn_tail]
    · rfl
  rw [sum_congr rfl h1, n10_sum_tail n K B hB (fun v ↦ Q ^ ((K : ℤ) * b * n - K * n * (n + 1)) *
    n10_w5Term Q K ℓ (K + 1) (2 * (n : ℤ) - b + 1) (extDn v))]
  refine sum_congr rfl fun v _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [n10_w5Term_big Q ℓ b K n _ (by omega), mul_zero]

/-- The terms of `H_n(k, ℓ; b; 1/Q)` with `c_{k−1} = c` are `Q^{(k−1)bn−(k−1)n(n+1)}` times the
terms of (W5) with `(k − 1)(2n − b) + ℓ − 1 − 2(N₁ + ⋯ + N_{k−1}) = c`. -/
theorem n10_H_graded (Q : F) (hQ : Q ≠ 0) (ℓ b K n B : ℕ) (hb : b ≤ 1)
    (hℓ : 1 ≤ ℓ ∧ ℓ ≤ K + 1) (hB : n < B) (c : ℤ) :
    n10_Hpart Q⁻¹ ℓ b K n c =
      Q ^ ((K : ℤ) * b * n - K * n * (n + 1)) *
        ∑ v ∈ Fintype.piFinset (fun _ : Fin K ↦ range B),
          (if (K : ℤ) * (2 * (n : ℤ) - b) + ℓ - 1 - 2 * (n10_parts K (extDn v) : ℤ) = c then
            n10_w5Term Q K ℓ (K + 1) (2 * (n : ℤ) - b + 1) (extDn v) else 0) := by
  rw [n10_Hpart, mul_sum]
  have h1 : ∀ d ∈ Fintype.piFinset (fun _ : Fin (K + 1) ↦ range (n + 1)),
      (if nS (extDn d) (K + 1) = n ∧ cS ℓ b (extDn d) K = c then
        n10_hTerm Q⁻¹ ℓ b K (extDn d) else 0) =
      if nS (extDn d) (K + 1) = n then
        (if (K : ℤ) * (2 * (n : ℤ) - b) + ℓ - 1 -
            2 * (n10_parts K (extDn (Fin.tail d)) : ℤ) = c then
          Q ^ ((K : ℤ) * b * n - K * n * (n + 1)) *
            n10_w5Term Q K ℓ (K + 1) (2 * (n : ℤ) - b + 1) (extDn (Fin.tail d)) else 0)
      else 0 := by
    intro d _
    by_cases h : nS (extDn d) (K + 1) = n
    · rw [ite_eq_left h]
      have hc := n10_cS_last ℓ b K hℓ (extDn d)
      rw [h, ← n10_extDn_tail] at hc
      by_cases h2 : cS ℓ b (extDn d) K = c
      · rw [ite_eq_left ⟨h, h2⟩, ite_eq_left (by rw [← hc]; exact h2),
          n10_hTerm_eq Q hQ ℓ b K hb hℓ.1, h, n10_extDn_tail]
      · rw [ite_eq_right (fun h' ↦ h2 h'.2), ite_eq_right (by rw [← hc]; exact h2)]
    · rw [ite_eq_right (fun h' ↦ h h'.1), ite_eq_right h]
  rw [sum_congr rfl h1, n10_sum_tail n K B hB (fun v ↦
    if (K : ℤ) * (2 * (n : ℤ) - b) + ℓ - 1 - 2 * (n10_parts K (extDn v) : ℤ) = c then
      Q ^ ((K : ℤ) * b * n - K * n * (n + 1)) *
        n10_w5Term Q K ℓ (K + 1) (2 * (n : ℤ) - b + 1) (extDn v) else 0)]
  refine sum_congr rfl fun v _ ↦ ?_
  by_cases h : nS (extDn v) K ≤ n
  · rw [ite_eq_left h]
    split_ifs
    · rfl
    · rw [mul_zero]
  · rw [ite_eq_right h, n10_w5Term_big Q ℓ b K n _ (by omega)]
    simp

/-- **Lemma P366** (v271), the dictionary: for a tuple `n₁ ≤ ⋯ ≤ n_{k−1} ≤ n_k = n` with the
increments `e` (`n_i = nS e i`, `c_i = cS ℓ b e i`), `N_t = n − n_t` and `ν_j = n_{j+1} − n_j`
(`v r = e (r + 1)`): the term of the tuple in `H_n(k, ℓ; b; 1/Q)` is
`Q^{(k−1)bn−(k−1)n(n+1)}` times the term of `ν` in (W5) for `K = k − 1`, `i = ℓ`, `i′ = k`,
`L = 2n − b + 1`; `c_j = m_j` for `1 ≤ j ≤ k − 1` (the binomial coefficients are the same);
`c_{k−1} = (k − 1)(2n − b) + ℓ − 1 − 2(N₁ + ⋯ + N_{k−1})`; and
`H_n(k, ℓ; b; 1/Q) = Q^{(k−1)bn−(k−1)n(n+1)}·Σ_ν (term of ν in (W5))`.

Scope: any field and `Q ≠ 0`; `k = K + 1 ≥ 1`, `1 ≤ ℓ ≤ k`, `b ∈ {0, 1}`, `n ≥ 0`. `H_n` is
`n10_H` (the sum over the increments, from the definition) and its term `n10_hTerm`; the term of
(W5) is `n10_w5Term` of `N10W5.lean`. In the last identity the sum is over the `ν` with all
`ν_j < B`, any `B > n`: the terms with `N₁ > n` are `0` (`n10_w5Term_big`), so it is the sum
over all `ν`. That this sum is the generating function `G_{k−1,ℓ,k;2n−b+1}` of the partitions
((1.3) of Bringmann, Lovejoy and Rolen) is Warnaar's theorem; it is not part of this
statement, and is proved from `n10_lemmaP367` as `n10_H_eq_gordon` in `N10Cor138.lean`.

[formalises: v271 Lemma P366] -/
theorem n10_lemmaP366 (Q : F) (hQ : Q ≠ 0) (ℓ b K : ℕ) (hb : b ≤ 1) (hℓ : 1 ≤ ℓ ∧ ℓ ≤ K + 1) :
    (∀ e : ℕ → ℕ, n10_hTerm Q⁻¹ ℓ b K e =
      Q ^ ((K : ℤ) * b * nS e (K + 1) - K * nS e (K + 1) * (nS e (K + 1) + 1)) *
        n10_w5Term Q K ℓ (K + 1) (2 * (nS e (K + 1) : ℤ) - b + 1) (fun r ↦ e (r + 1))) ∧
    (∀ (e : ℕ → ℕ) (j : ℕ), j < K → cS ℓ b e (j + 1) =
      n10_m K ℓ (K + 1) (2 * (nS e (K + 1) : ℤ) - b + 1) (fun r ↦ e (r + 1)) j) ∧
    (∀ e : ℕ → ℕ, cS ℓ b e K = (K : ℤ) * (2 * (nS e (K + 1) : ℤ) - b) + ℓ - 1 -
      2 * (n10_parts K (fun r ↦ e (r + 1)) : ℤ)) ∧
    ∀ n B : ℕ, n < B → n10_H Q⁻¹ ℓ b K n = Q ^ ((K : ℤ) * b * n - K * n * (n + 1)) *
      ∑ v ∈ Fintype.piFinset (fun _ : Fin K ↦ range B),
        n10_w5Term Q K ℓ (K + 1) (2 * (n : ℤ) - b + 1) (extDn v) :=
  ⟨fun e ↦ n10_hTerm_eq Q hQ ℓ b K hb hℓ.1 e, fun e j hj ↦ n10_cS_eq_m ℓ b K e j hj,
    fun e ↦ n10_cS_last ℓ b K hℓ e, fun n B hB ↦ n10_H_eq Q hQ ℓ b K n B hb hℓ.1 hB⟩

end MockTheta.N10
