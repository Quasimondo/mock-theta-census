module

public import MockTheta.T244
import Mathlib.Tactic

/-!
# v245 Lemma P332: the two Bailey pairs for `φ₁₀`, `ψ₁₀`

Over a field `F` with `q ≠ 0` and `(q; q)_k ≠ 0`, relative to `a = q`:

  `β^{(φ)}_n = (q; q)_n/(q; q)_{2n+1}`,
  `(1 − q)α^{(φ)}_r = (−1)^r q^{r(r+1)/2}(U_r + q^r U_{r−1})`,
  `β^{(ψ)}_n = qⁿβ^{(φ)}_n`,
  `(1 − q)α^{(ψ)}_r = (−1)^r q^{r(r+1)/2}(q^r U_r + q^{−1}U_{r−1})`,

`U_r = Σ_{k=0}^{r} q^{k(r−k)}`, `U_{−1} = 0` (`n25_a_pair_phi`, `n25_a_pair_psi`,
`n25_a_baileyPairs`). With Gaussian binomials the two pairs say (`n25_a_sum_phi`, `n25_a_sum_psi`)

  `Σ_{r≤n} (−1)^r q^{C(r+1,2)}(U_r + q^r U_{r−1})[2n+1; n−r] = (q; q)_n`,
  `Σ_{r≤n} (−1)^r q^{C(r+1,2)}(q^r U_r + q^{−1}U_{r−1})[2n+1; n−r] = qⁿ(q; q)_n`.

Proof (the text cites Choi 1999). For `s ∈ ℤ` let `Y_s = U_s` (`s ≥ −1`),
`Y_{−1−r} = −q^r U_{r−1}` (`r ≥ 0`); then (R) `Y_s = 2 + q^{s−1}Y_{s−2}` and
(S) `Y_{−2−s} = −q^{s+1}Y_s` for all `s`. For the finite bilateral sums

  `T_k(N, M) = Σ_{s∈ℤ} (−1)^s q^{s(s+1)/2} Y_{s−k} [N; M − s]`

the two Pascal rules give (P1) `T_k(N+1, M) = T_k(N, M) − q^{N−M}T_{k+1}(N, M)` and
(P2) `T_k(N+1, M) = T_k(N, M−1) − q^M T_{k−1}(N, M−1)`; (S) gives
`T_k(N, M) = −q^{k−1}T_{2−k}(N, N−M)` and `T_1(2m, m) = 0`; (R) gives
`T_k(N, M) = 2Z(N, M) − q^{−k−2}T_{k+3}(N, M+1)` with `Z(N, M) = Σ_s (−1)^s q^{s(s+1)/2}[N; M−s]`,
which vanishes for `0 ≤ M < N`. Hence `T_0(2n, n) = T_0(2n+1, n) = (q; q)_n` and
`T_1(2n+1, n+1) = −q^{n+1}(q; q)_n` by induction, and folding `s ↔ −1 − s` turns these into the
two sums above.
-/

@[expose] public section

open Finset
open scoped QTheory

namespace MockTheta.N25

variable {F : Type*} [Field F]

/-! ## The polynomials `U_r` -/

/-- `U_r(q) = Σ_{k=0}^{r} q^{k(r−k)}`. -/
def n25_aU (q : F) (r : ℕ) : F := ∑ k ∈ range (r + 1), q ^ (k * (r - k))

/-- `U_{r−1}(q) = Σ_{k=0}^{r−1} q^{k(r−1−k)}` (so `U_{−1} = 0` for `r = 0`). -/
def n25_aUp (q : F) (r : ℕ) : F := ∑ k ∈ range r, q ^ (k * (r - 1 - k))

lemma n25_aUp_succ (q : F) (r : ℕ) : n25_aUp q (r + 1) = n25_aU q r := by
  simp only [n25_aUp, n25_aU, Nat.add_sub_cancel]

lemma n25_aUp_zero (q : F) : n25_aUp q 0 = 0 := by simp [n25_aUp]

lemma n25_aUp_one (q : F) : n25_aUp q 1 = 1 := by simp [n25_aUp]

/-- `U_{r+1} = 2 + q^r U_{r−1}`. -/
lemma n25_aUp_rec (q : F) (r : ℕ) : n25_aUp q (r + 2) = 2 + q ^ r * n25_aUp q r := by
  have key : ∀ k ∈ range r,
      q ^ ((k + 1) * (r + 2 - 1 - (k + 1))) = q ^ r * q ^ (k * (r - 1 - k)) := by
    intro k hk
    have hk' := mem_range.1 hk
    obtain ⟨d, rfl⟩ : ∃ d, r = k + 1 + d := ⟨r - k - 1, by omega⟩
    rw [← pow_add, show k + 1 + d + 2 - 1 - (k + 1) = d + 1 by omega,
      show k + 1 + d - 1 - k = d by omega]
    congr 1
    ring
  rw [n25_aUp, sum_range_succ, sum_range_succ', sum_congr rfl key, n25_aUp, mul_sum, zero_mul,
    pow_zero, show r + 2 - 1 - (r + 1) = 0 by omega, mul_zero, pow_zero]
  ring

/-! ## Integer indices: `s(s+1)/2`, `Y_s`, `[N; j]` -/

/-- `s(s + 1)/2` for `s ∈ ℤ`. -/
def n25_ac2 (s : ℤ) : ℤ := s * (s + 1) / 2

lemma n25_ac2_two (s : ℤ) : 2 * n25_ac2 s = s * (s + 1) :=
  Int.mul_ediv_cancel' (even_iff_two_dvd.1 (Int.even_mul_succ_self s))

lemma n25_ac2_succ (s : ℤ) : n25_ac2 (s + 1) = n25_ac2 s + (s + 1) := by
  have h1 := n25_ac2_two s
  have h2 := n25_ac2_two (s + 1)
  have : 2 * n25_ac2 (s + 1) = 2 * (n25_ac2 s + (s + 1)) := by linear_combination h2 - h1
  omega

lemma n25_ac2_neg (s : ℤ) : n25_ac2 (-s) = n25_ac2 s - s := by
  have h1 := n25_ac2_two s
  have h2 := n25_ac2_two (-s)
  have : 2 * n25_ac2 (-s) = 2 * (n25_ac2 s - s) := by linear_combination h2 - h1
  omega

lemma n25_ac2_nat (r : ℕ) : n25_ac2 r = ((r + 1).choose 2 : ℕ) := by
  have h1 := n25_ac2_two r
  have h2 := T2.t2_two_choose (r + 1)
  push_cast at h2
  have : 2 * n25_ac2 r = 2 * (((r + 1).choose 2 : ℕ) : ℤ) := by linear_combination h1 - h2
  omega

/-- `Y_s = U_s` for `s ≥ −1` and `Y_{−1−r} = −q^r U_{r−1}` for `r ≥ 0`. -/
def n25_aY (q : F) (s : ℤ) : F :=
  if 0 ≤ s + 1 then n25_aUp q (s + 1).toNat else -(q ^ (-(s + 1)) * n25_aUp q (-(s + 1)).toNat)

lemma n25_aY_nat (q : F) (r : ℕ) : n25_aY q ((r : ℤ) - 1) = n25_aUp q r := by
  simp [n25_aY]

lemma n25_aY_neg (q : F) (r : ℕ) : n25_aY q (-(r : ℤ) - 1) = -(q ^ r * n25_aUp q r) := by
  rcases r with _ | r
  · simp [n25_aY, n25_aUp]
  · have h : ¬ (0 : ℤ) ≤ -((r + 1 : ℕ) : ℤ) - 1 + 1 := by push_cast; omega
    rw [n25_aY, ite_eq_right h, show -(-((r + 1 : ℕ) : ℤ) - 1 + 1) = ((r + 1 : ℕ) : ℤ) by ring,
      zpow_natCast, Int.toNat_natCast]

lemma n25_aY_cases (s : ℤ) : (∃ r : ℕ, s = (r : ℤ) - 1) ∨ ∃ r : ℕ, s = -(r : ℤ) - 1 := by
  rcases le_or_gt 0 (s + 1) with h | h
  · exact Or.inl ⟨(s + 1).toNat, by omega⟩
  · exact Or.inr ⟨(-(s + 1)).toNat, by omega⟩

/-- (S): `Y_{−2−s} = −q^{s+1} Y_s`. -/
lemma n25_aY_S {q : F} (hq : q ≠ 0) (s : ℤ) :
    n25_aY q (-2 - s) = -(q ^ (s + 1) * n25_aY q s) := by
  rcases n25_aY_cases s with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [show -2 - ((r : ℤ) - 1) = -(r : ℤ) - 1 by ring, n25_aY_neg, n25_aY_nat, sub_add_cancel,
      zpow_natCast]
  · rw [show -2 - (-(r : ℤ) - 1) = (r : ℤ) - 1 by ring, n25_aY_neg, n25_aY_nat, sub_add_cancel,
      zpow_neg, zpow_natCast]
    field_simp

/-- (R): `Y_s = 2 + q^{s−1} Y_{s−2}`. -/
lemma n25_aY_R {q : F} (hq : q ≠ 0) (s : ℤ) :
    n25_aY q s = 2 + q ^ (s - 1) * n25_aY q (s - 2) := by
  rcases n25_aY_cases s with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rcases r with _ | _ | r
    · rw [show ((0 : ℕ) : ℤ) - 1 - 2 = -((2 : ℕ) : ℤ) - 1 by norm_num, n25_aY_neg, n25_aY_nat,
        n25_aUp_rec, n25_aUp_zero, show ((0 : ℕ) : ℤ) - 1 - 1 = -2 by norm_num, zpow_neg]
      field_simp
      ring
    · rw [show ((0 + 1 : ℕ) : ℤ) - 1 - 2 = -((1 : ℕ) : ℤ) - 1 by norm_num, n25_aY_neg, n25_aY_nat,
        n25_aUp_one, show ((0 + 1 : ℕ) : ℤ) - 1 - 1 = -1 by norm_num, zpow_neg]
      field_simp
      ring
    · rw [show ((r + 1 + 1 : ℕ) : ℤ) - 1 - 2 = (r : ℤ) - 1 by push_cast; ring, n25_aY_nat,
        n25_aY_nat, n25_aUp_rec, show ((r + 1 + 1 : ℕ) : ℤ) - 1 - 1 = (r : ℤ) by push_cast; ring,
        zpow_natCast]
  · rw [show -(r : ℤ) - 1 - 2 = -((r + 2 : ℕ) : ℤ) - 1 by push_cast; ring, n25_aY_neg, n25_aY_neg,
      n25_aUp_rec, show -(r : ℤ) - 1 - 1 = -((r + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast]
    field_simp
    ring

/-- The Gaussian binomial `[N; j]` for `j ∈ ℤ` (`0` unless `0 ≤ j ≤ N`). -/
def n25_aG (q : F) (N : ℕ) (j : ℤ) : F := if 0 ≤ j then qChoose q N j.toNat else 0

lemma n25_aG_nat (q : F) (N j : ℕ) : n25_aG q N j = qChoose q N j := by simp [n25_aG]

lemma n25_aG_neg (q : F) (N : ℕ) {j : ℤ} (h : j < 0) : n25_aG q N j = 0 := by
  simp [n25_aG, not_le.2 h]

lemma n25_aG_gt (q : F) (N : ℕ) {j : ℤ} (h : (N : ℤ) < j) : n25_aG q N j = 0 := by
  rw [n25_aG, ite_eq_left (by omega)]
  exact qChoose_eq_zero_of_lt (by omega)

lemma n25_aG_supp {q : F} {N : ℕ} {j : ℤ} (h : n25_aG q N j ≠ 0) : 0 ≤ j ∧ j ≤ N := by
  by_contra hc
  rcases lt_or_ge j 0 with h1 | h1
  · exact h (n25_aG_neg q N h1)
  · exact h (n25_aG_gt q N (by omega))

lemma n25_aG_one (q : F) (N : ℕ) (j : ℤ) :
    n25_aG q (N + 1) j = n25_aG q N j + q ^ ((N : ℤ) + 1 - j) * n25_aG q N (j - 1) := by
  rcases lt_trichotomy j 0 with h | rfl | h
  · rw [n25_aG_neg q _ h, n25_aG_neg q _ h, n25_aG_neg q _ (by omega : j - 1 < 0)]; simp
  · rw [n25_aG_neg q N (by norm_num : (0 : ℤ) - 1 < 0)]; simp [n25_aG]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = ((k + 1 : ℕ) : ℤ) := ⟨(j - 1).toNat, by omega⟩
    rw [n25_aG_nat, n25_aG_nat, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) by push_cast; ring,
      n25_aG_nat, qChoose_succ_succ']
    rcases le_or_gt k N with hk | hk
    · rw [show (N : ℤ) + 1 - ((k + 1 : ℕ) : ℤ) = ((N - k : ℕ) : ℤ) by push_cast [hk]; ring,
        zpow_natCast]
      ring
    · rw [qChoose_eq_zero_of_lt hk]; ring

lemma n25_aG_two (q : F) (N : ℕ) (j : ℤ) :
    n25_aG q (N + 1) j = n25_aG q N (j - 1) + q ^ j * n25_aG q N j := by
  rcases lt_trichotomy j 0 with h | rfl | h
  · rw [n25_aG_neg q _ h, n25_aG_neg q _ h, n25_aG_neg q _ (by omega : j - 1 < 0)]; simp
  · rw [n25_aG_neg q N (by norm_num : (0 : ℤ) - 1 < 0)]; simp [n25_aG]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = ((k + 1 : ℕ) : ℤ) := ⟨(j - 1).toNat, by omega⟩
    rw [n25_aG_nat, n25_aG_nat, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) by push_cast; ring,
      n25_aG_nat, qChoose_succ_succ, zpow_natCast]

lemma n25_aG_symm (q : F) (N : ℕ) (j : ℤ) : n25_aG q N ((N : ℤ) - j) = n25_aG q N j := by
  rcases lt_or_ge j 0 with h | h
  · rw [n25_aG_neg q _ h, n25_aG_gt q N (by omega)]
  rcases lt_or_ge (N : ℤ) j with h' | h'
  · rw [n25_aG_gt q _ h', n25_aG_neg q N (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k : ℤ) := ⟨j.toNat, by omega⟩
  have hk : k ≤ N := by omega
  rw [show (N : ℤ) - (k : ℤ) = ((N - k : ℕ) : ℤ) by push_cast [hk]; ring, n25_aG_nat, n25_aG_nat,
    qChoose_symm hk]

/-! ## The sums `T_k(N, M)` and `Z(N, M)` -/

/-- The term `(−1)^s q^{s(s+1)/2} Y_{s−k} [N; M − s]` of `T_k(N, M)`. -/
def n25_at (q : F) (k : ℤ) (N : ℕ) (M s : ℤ) : F :=
  (-1) ^ s * q ^ n25_ac2 s * n25_aY q (s - k) * n25_aG q N (M - s)

/-- `T_k(N, M) = Σ_{s∈ℤ} (−1)^s q^{s(s+1)/2} Y_{s−k} [N; M − s]` (a finite sum). -/
noncomputable def n25_aT (q : F) (k : ℤ) (N : ℕ) (M : ℤ) : F := ∑ᶠ s : ℤ, n25_at q k N M s

/-- The term of `Z(N, M)`. -/
def n25_az (q : F) (N : ℕ) (M s : ℤ) : F := (-1) ^ s * q ^ n25_ac2 s * n25_aG q N (M - s)

/-- `Z(N, M) = Σ_{s∈ℤ} (−1)^s q^{s(s+1)/2} [N; M − s]`. -/
noncomputable def n25_aZ (q : F) (N : ℕ) (M : ℤ) : F := ∑ᶠ s : ℤ, n25_az q N M s

lemma n25_at_supp {q : F} {k : ℤ} {N : ℕ} {M s : ℤ} (h : n25_at q k N M s ≠ 0) :
    M - N ≤ s ∧ s ≤ M := by
  have := n25_aG_supp (right_ne_zero_of_mul h)
  omega

lemma n25_at_fin (q : F) (k : ℤ) (N : ℕ) (M : ℤ) : (Function.support (n25_at q k N M)).Finite :=
  (Set.finite_Icc (M - N) M).subset fun _ hs ↦ n25_at_supp hs

lemma n25_az_fin (q : F) (N : ℕ) (M : ℤ) : (Function.support (n25_az q N M)).Finite :=
  (Set.finite_Icc (M - N) M).subset fun s hs ↦ by
    have := n25_aG_supp (right_ne_zero_of_mul hs)
    exact ⟨by omega, by omega⟩

lemma n25_a_fin_shift {f : ℤ → F} (hf : (Function.support f).Finite) (c : F) (d : ℤ) :
    (Function.support fun s ↦ c * f (s + d)).Finite :=
  (hf.preimage (add_left_injective d).injOn).subset fun _ hs ↦ right_ne_zero_of_mul hs

lemma n25_a_finsum_shift (f : ℤ → F) (c : ℤ) : ∑ᶠ s, f (s + c) = ∑ᶠ s, f s :=
  finsum_comp_equiv (Equiv.addRight c)

lemma n25_a_finsum_neg (f : ℤ → F) : ∑ᶠ s, f (-s) = ∑ᶠ s, f s :=
  finsum_comp_equiv (Equiv.neg ℤ)

lemma n25_a_neg_one_zpow_succ (s : ℤ) : (-1 : F) ^ (s + 1) = -(-1) ^ s := by
  rw [zpow_add₀ (by norm_num : (-1 : F) ≠ 0), zpow_one, mul_neg_one]

lemma n25_a_neg_one_zpow_neg (s : ℤ) : (-1 : F) ^ (-s) = (-1) ^ s := by
  rw [zpow_neg, ← inv_zpow, inv_neg_one]

/-- The first Pascal rule, termwise. -/
lemma n25_at_P1 {q : F} (hq : q ≠ 0) (k : ℤ) (N : ℕ) (M s : ℤ) :
    n25_at q k (N + 1) M s =
      n25_at q k N M s - q ^ ((N : ℤ) - M) * n25_at q (k + 1) N M (s + 1) := by
  have e1 : q ^ ((N : ℤ) + 1 - (M - s)) = q ^ ((N : ℤ) - M) * q ^ (s + 1) := by
    rw [← zpow_add₀ hq]; congr 1; ring
  have e2 : q ^ n25_ac2 (s + 1) = q ^ n25_ac2 s * q ^ (s + 1) := by
    rw [n25_ac2_succ, zpow_add₀ hq]
  simp only [n25_at]
  rw [n25_aG_one, e1, e2, show s + 1 - (k + 1) = s - k by ring,
    show M - (s + 1) = M - s - 1 by ring, n25_a_neg_one_zpow_succ]
  ring

/-- (P1): `T_k(N + 1, M) = T_k(N, M) − q^{N−M} T_{k+1}(N, M)`. -/
lemma n25_aT_P1 {q : F} (hq : q ≠ 0) (k : ℤ) (N : ℕ) (M : ℤ) :
    n25_aT q k (N + 1) M = n25_aT q k N M - q ^ ((N : ℤ) - M) * n25_aT q (k + 1) N M := by
  simp only [n25_aT]
  rw [finsum_congr (n25_at_P1 hq k N M), finsum_sub_distrib (n25_at_fin q k N M)
    (n25_a_fin_shift (n25_at_fin q (k + 1) N M) _ 1), ← mul_finsum,
    n25_a_finsum_shift (n25_at q (k + 1) N M) 1]

/-- The second Pascal rule, termwise. -/
lemma n25_at_P2 {q : F} (hq : q ≠ 0) (k : ℤ) (N : ℕ) (M s : ℤ) :
    n25_at q k (N + 1) M s =
      n25_at q k N (M - 1) s - q ^ M * n25_at q (k - 1) N (M - 1) (s + -1) := by
  have e1 : q ^ (M - s) * q ^ n25_ac2 s = q ^ M * q ^ n25_ac2 (s + -1) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq]
    congr 1
    have h := n25_ac2_succ (s + -1)
    rw [neg_add_cancel_right] at h
    omega
  have e2 : (-1 : F) ^ (s + -1) = -(-1) ^ s := by
    have h := n25_a_neg_one_zpow_succ (F := F) (s + -1)
    rw [neg_add_cancel_right] at h
    rw [h, neg_neg]
  simp only [n25_at]
  rw [n25_aG_two, e2, show s + -1 - (k - 1) = s - k by ring,
    show M - 1 - (s + -1) = M - s by ring, show M - 1 - s = M - s - 1 by ring]
  linear_combination ((-1) ^ s * n25_aY q (s - k) * n25_aG q N (M - s)) * e1

/-- (P2): `T_k(N + 1, M) = T_k(N, M − 1) − q^M T_{k−1}(N, M − 1)`. -/
lemma n25_aT_P2 {q : F} (hq : q ≠ 0) (k : ℤ) (N : ℕ) (M : ℤ) :
    n25_aT q k (N + 1) M = n25_aT q k N (M - 1) - q ^ M * n25_aT q (k - 1) N (M - 1) := by
  simp only [n25_aT]
  rw [finsum_congr (n25_at_P2 hq k N M), finsum_sub_distrib (n25_at_fin q k N (M - 1))
    (n25_a_fin_shift (n25_at_fin q (k - 1) N (M - 1)) _ (-1)), ← mul_finsum,
    n25_a_finsum_shift (n25_at q (k - 1) N (M - 1)) (-1)]

/-! ## `Z(N, M) = 0` for `0 ≤ M < N`, the rule (R) and the symmetry -/

lemma n25_az_rec {q : F} (hq : q ≠ 0) (N : ℕ) (M s : ℤ) :
    n25_az q (N + 1) M s = n25_az q N M s - q ^ ((N : ℤ) - M) * n25_az q N M (s + 1) := by
  have e1 : q ^ ((N : ℤ) + 1 - (M - s)) = q ^ ((N : ℤ) - M) * q ^ (s + 1) := by
    rw [← zpow_add₀ hq]; congr 1; ring
  have e2 : q ^ n25_ac2 (s + 1) = q ^ n25_ac2 s * q ^ (s + 1) := by
    rw [n25_ac2_succ, zpow_add₀ hq]
  simp only [n25_az]
  rw [n25_aG_one, e1, e2, show M - (s + 1) = M - s - 1 by ring, n25_a_neg_one_zpow_succ]
  ring

lemma n25_aZ_rec {q : F} (hq : q ≠ 0) (N : ℕ) (M : ℤ) :
    n25_aZ q (N + 1) M = (1 - q ^ ((N : ℤ) - M)) * n25_aZ q N M := by
  simp only [n25_aZ]
  rw [finsum_congr (n25_az_rec hq N M), finsum_sub_distrib (n25_az_fin q N M)
    (n25_a_fin_shift (n25_az_fin q N M) _ 1), ← mul_finsum,
    n25_a_finsum_shift (n25_az q N M) 1]
  ring

/-- `Z(N, M) = 0` for `0 ≤ M < N` (the `q`-binomial theorem at `z = q^{−M}`). -/
lemma n25_aZ_zero {q : F} (hq : q ≠ 0) (M d : ℕ) : n25_aZ q (M + 1 + d) M = 0 := by
  induction d with
  | zero => rw [add_zero, n25_aZ_rec hq, sub_self, zpow_zero, sub_self, zero_mul]
  | succ d ih => rw [← add_assoc, n25_aZ_rec hq, ih, mul_zero]

/-- The rule (R), termwise. -/
lemma n25_at_R {q : F} (hq : q ≠ 0) (k : ℤ) (N : ℕ) (M s : ℤ) :
    n25_at q k N M s =
      2 * n25_az q N M s - q ^ (-k - 2) * n25_at q (k + 3) N (M + 1) (s + 1) := by
  have e1 : q ^ (s - k - 1) = q ^ (-k - 2) * q ^ (s + 1) := by
    rw [← zpow_add₀ hq]; congr 1; ring
  have e2 : q ^ n25_ac2 (s + 1) = q ^ n25_ac2 s * q ^ (s + 1) := by
    rw [n25_ac2_succ, zpow_add₀ hq]
  simp only [n25_at, n25_az]
  rw [n25_aY_R hq (s - k), e1, e2, show s + 1 - (k + 3) = s - k - 2 by ring,
    show M + 1 - (s + 1) = M - s by ring, n25_a_neg_one_zpow_succ]
  ring

/-- (R): `T_k(N, M) = 2Z(N, M) − q^{−k−2} T_{k+3}(N, M + 1)`. -/
lemma n25_aT_R {q : F} (hq : q ≠ 0) (k : ℤ) (N : ℕ) (M : ℤ) :
    n25_aT q k N M = 2 * n25_aZ q N M - q ^ (-k - 2) * n25_aT q (k + 3) N (M + 1) := by
  simp only [n25_aT, n25_aZ]
  rw [finsum_congr (n25_at_R hq k N M), finsum_sub_distrib ?_
    (n25_a_fin_shift (n25_at_fin q (k + 3) N (M + 1)) _ 1), ← mul_finsum, ← mul_finsum,
    n25_a_finsum_shift (n25_at q (k + 3) N (M + 1)) 1]
  exact (n25_az_fin q N M).subset fun _ hs ↦ right_ne_zero_of_mul hs

/-- The symmetry, termwise. -/
lemma n25_at_symm {q : F} (hq : q ≠ 0) (k : ℤ) (N : ℕ) (M s : ℤ) :
    n25_at q k N M s = -(q ^ (k - 1) * n25_at q (2 - k) N ((N : ℤ) - M) (-s)) := by
  have e1 : q ^ (k - 1) * q ^ n25_ac2 (-s) * q ^ (s - k + 1) = q ^ n25_ac2 s := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq, n25_ac2_neg]; congr 1; ring
  simp only [n25_at]
  rw [show -s - (2 - k) = -2 - (s - k) by ring, n25_aY_S hq,
    show (N : ℤ) - M - -s = (N : ℤ) - (M - s) by ring, n25_aG_symm, n25_a_neg_one_zpow_neg]
  linear_combination (-((-1) ^ s * n25_aY q (s - k) * n25_aG q N (M - s))) * e1

/-- The symmetry `T_k(N, M) = −q^{k−1} T_{2−k}(N, N − M)`. -/
lemma n25_aT_symm {q : F} (hq : q ≠ 0) (k : ℤ) (N : ℕ) (M : ℤ) :
    n25_aT q k N M = -(q ^ (k - 1) * n25_aT q (2 - k) N ((N : ℤ) - M)) := by
  simp only [n25_aT]
  rw [finsum_congr (n25_at_symm hq k N M), finsum_neg_distrib, ← mul_finsum,
    n25_a_finsum_neg (n25_at q (2 - k) N ((N : ℤ) - M))]

/-- `T_1(2m, m) = 0`: the terms `s` and `−s` cancel and the term `s = 0` vanishes. -/
lemma n25_aT_one {q : F} (hq : q ≠ 0) (m : ℕ) : n25_aT q 1 (2 * m) m = 0 := by
  have hsub : Function.support (n25_at q 1 (2 * m) m) ⊆ ↑(Icc (-(m : ℤ)) m) := fun s hs ↦ by
    have := n25_at_supp hs
    push_cast at this
    exact mem_coe.2 (mem_Icc.2 ⟨by omega, by omega⟩)
  rw [n25_aT, finsum_eq_sum_of_support_subset _ hsub]
  have h0 : n25_at q 1 (2 * m) m 0 = 0 := by
    have := n25_aY_nat q 0
    simp only [Nat.cast_zero, zero_sub] at this
    simp [n25_at, this, n25_aUp_zero]
  refine sum_involution (fun s _ ↦ -s) (fun s _ ↦ ?_) (fun s _ hs h ↦ ?_) (fun s hs ↦ ?_)
    (fun s _ ↦ neg_neg s)
  · have h := n25_at_symm hq 1 (2 * m) m s
    rw [sub_self, zpow_zero, one_mul, show (2 : ℤ) - 1 = 1 by norm_num,
      show ((2 * m : ℕ) : ℤ) - m = m by push_cast; ring] at h
    rw [h, neg_add_cancel]
  · have : s = 0 := by omega
    rw [this] at hs
    exact hs h0
  · rw [mem_Icc] at hs ⊢
    omega

/-! ## The closed forms -/

lemma n25_aT_zero_zero (q : F) : n25_aT q 0 0 0 = 1 := by
  rw [n25_aT, finsum_eq_single _ 0 fun s hs ↦ ?_]
  · have := n25_aY_nat q 1
    simp only [Nat.cast_one, sub_self] at this
    simp [n25_at, this, n25_aUp_one, n25_ac2, n25_aG]
  · rw [n25_at]
    rcases lt_or_gt_of_ne hs with h | h
    · rw [n25_aG_gt q 0 (by push_cast; omega), mul_zero]
    · rw [n25_aG_neg q 0 (by omega), mul_zero]

/-- `T_{−1}(2n + 1, n) = T_0(2n + 1, n)`. -/
lemma n25_aT_neg_one {q : F} (hq : q ≠ 0) (n : ℕ) :
    n25_aT q (-1) (2 * n + 1) n = n25_aT q 0 (2 * n + 1) n := by
  have h1 := n25_aT_R hq (-1) (2 * n + 1) n
  have h2 := n25_aT_symm hq 2 (2 * n + 1) ((n : ℤ) + 1)
  have h3 := n25_aZ_zero hq n n
  rw [show n + 1 + n = 2 * n + 1 by ring] at h3
  rw [show (-1 : ℤ) + 3 = 2 by norm_num, h3, show -(-1 : ℤ) - 2 = -1 by norm_num, zpow_neg,
    zpow_one] at h1
  rw [show (2 : ℤ) - 1 = 1 by norm_num, zpow_one, show (2 : ℤ) - 2 = 0 by norm_num,
    show ((2 * n + 1 : ℕ) : ℤ) - ((n : ℤ) + 1) = n by push_cast; ring] at h2
  rw [h1, h2]
  field_simp
  ring

/-- `T_0(2n, n) = T_0(2n + 1, n) = (q; q)_n`. -/
lemma n25_aT_zero {q : F} (hq : q ≠ 0) (n : ℕ) :
    n25_aT q 0 (2 * n) n = (q; q)_n ∧ n25_aT q 0 (2 * n + 1) n = (q; q)_n := by
  have step : ∀ n : ℕ, n25_aT q 0 (2 * n) n = (q; q)_n → n25_aT q 0 (2 * n + 1) n = (q; q)_n := by
    intro n h
    rw [n25_aT_P1 hq, zero_add, n25_aT_one hq, mul_zero, sub_zero, h]
  induction n with
  | zero =>
    have h : n25_aT q 0 (2 * 0) ((0 : ℕ) : ℤ) = (q; q)_0 := by
      rw [qPochhammer_zero, mul_zero, Nat.cast_zero, n25_aT_zero_zero]
    exact ⟨h, step 0 h⟩
  | succ n ih =>
    have h : n25_aT q 0 (2 * (n + 1)) ((n + 1 : ℕ) : ℤ) = (q; q)_(n + 1) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, n25_aT_P2 hq, zero_sub,
        show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring, n25_aT_neg_one hq, ih.2,
        qPochhammer_succ', zpow_natCast]
      ring
    exact ⟨h, step _ h⟩

/-- `T_1(2n + 1, n + 1) = −q^{n+1}(q; q)_n`. -/
lemma n25_aT_psi {q : F} (hq : q ≠ 0) (n : ℕ) :
    n25_aT q 1 (2 * n + 1) ((n : ℤ) + 1) = -(q ^ (n + 1) * (q; q)_n) := by
  have hqn : ∀ m : ℕ, q ^ m ≠ 0 := fun m ↦ pow_ne_zero m hq
  -- `(q; q)_{n+1} = T_0(2n + 1, n + 1) − qⁿ T_1(2n + 1, n + 1)`
  have hA : ∀ n : ℕ, (q; q)_(n + 1) =
      n25_aT q 0 (2 * n + 1) ((n : ℤ) + 1) - q ^ n * n25_aT q 1 (2 * n + 1) ((n : ℤ) + 1) := by
    intro n
    have h := n25_aT_P1 hq 0 (2 * n + 1) ((n : ℤ) + 1)
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring] at h
    have h' := (n25_aT_zero hq (n + 1)).1
    push_cast at h'
    rw [h', zero_add, show ((2 * n + 1 : ℕ) : ℤ) - ((n : ℤ) + 1) = n by push_cast; ring,
      zpow_natCast] at h
    exact h
  -- `T_0(2n + 1, n + 1) = (q; q)_n − q^{n+1} T_{−1}(2n, n)`
  have hB : ∀ n : ℕ, n25_aT q 0 (2 * n + 1) ((n : ℤ) + 1) =
      (q; q)_n - q ^ (n + 1) * n25_aT q (-1) (2 * n) n := by
    intro n
    rw [n25_aT_P2 hq, add_sub_cancel_right, (n25_aT_zero hq n).1, zero_sub,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  induction n with
  | zero =>
    have hT : n25_aT q (-1) (2 * 0) ((0 : ℕ) : ℤ) = 2 := by
      rw [n25_aT, mul_zero, Nat.cast_zero, finsum_eq_single _ 0 fun s hs ↦ ?_]
      · have := n25_aY_nat q 2
        rw [show ((2 : ℕ) : ℤ) - 1 = 1 by norm_num, n25_aUp_rec, n25_aUp_zero] at this
        simp [n25_at, this, n25_ac2, n25_aG]
      · rw [n25_at]
        rcases lt_or_gt_of_ne hs with h | h
        · rw [n25_aG_gt q 0 (by push_cast; omega), mul_zero]
        · rw [n25_aG_neg q 0 (by omega), mul_zero]
    have h1 := hA 0
    have h2 := hB 0
    rw [hT] at h2
    rw [h2] at h1
    simp only [qPochhammer_succ', qPochhammer_zero, pow_zero, Nat.cast_zero, zero_add, mul_one,
      one_mul, pow_one, mul_zero] at h1 ⊢
    linear_combination h1
  | succ n ih =>
    have h1 := hA (n + 1)
    have h2 := hB (n + 1)
    -- `T_{−1}(2n + 2, n + 1) = T_{−1}(2n + 1, n) − q^{n+1} T_{−2}(2n + 1, n)`
    have h3 := n25_aT_P2 hq (-1) (2 * n + 1) ((n : ℤ) + 1)
    rw [add_sub_cancel_right, n25_aT_neg_one hq, (n25_aT_zero hq n).2,
      show (-1 : ℤ) - 1 = -2 by norm_num,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at h3
    -- `T_{−2}(2n + 1, n) = −T_1(2n + 1, n + 1)`
    have h4 := n25_aT_R hq (-2) (2 * n + 1) n
    have h5 := n25_aZ_zero hq n n
    rw [show n + 1 + n = 2 * n + 1 by ring] at h5
    rw [h5, show -(-2 : ℤ) - 2 = 0 by norm_num, zpow_zero, one_mul, mul_zero, zero_sub,
      show (-2 : ℤ) + 3 = 1 by norm_num, ih] at h4
    rw [h4] at h3
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring] at h3
    rw [h3] at h2
    rw [h2] at h1
    have h6 : q ^ (n + 1) * n25_aT q 1 (2 * (n + 1) + 1) (((n + 1 : ℕ) : ℤ) + 1) =
        q ^ (n + 1) * -(q ^ (n + 1 + 1) * (q; q)_(n + 1)) := by
      rw [qPochhammer_succ' (n := n + 1)] at h1
      rw [qPochhammer_succ' (n := n)] at h1 ⊢
      linear_combination h1
    exact mul_left_cancel₀ (hqn (n + 1)) h6

/-! ## Folding the bilateral sums -/

lemma n25_a_fold (f : ℤ → F) (m : ℕ) (h : ∀ s, f s ≠ 0 → -(m : ℤ) ≤ s ∧ s < m) :
    ∑ᶠ s, f s = ∑ r ∈ range m, (f r + f (-1 - r)) := by
  classical
  set A := (range m).map ⟨fun r : ℕ ↦ (r : ℤ), Nat.cast_injective⟩ with hA
  set B := (range m).map ⟨fun r : ℕ ↦ -1 - (r : ℤ), fun a b hab ↦ by simpa using hab⟩ with hB
  have hd : Disjoint A B := by
    rw [disjoint_left]
    intro s h1 h2
    simp only [hA, hB, mem_map, Function.Embedding.coeFn_mk] at h1 h2
    obtain ⟨a, -, rfl⟩ := h1
    obtain ⟨b, -, hb⟩ := h2
    have hb' : -1 - (b : ℤ) = (a : ℤ) := hb
    omega
  have hsub : Function.support f ⊆ ↑(A ∪ B) := by
    intro s hs
    obtain ⟨h1, h2⟩ := h s hs
    rw [coe_union, Set.mem_union, mem_coe, mem_coe, hA, hB, mem_map, mem_map]
    rcases le_or_gt 0 s with h0 | h0
    · exact Or.inl ⟨s.toNat, mem_range.2 (by omega), by simp [h0]⟩
    · refine Or.inr ⟨(-1 - s).toNat, mem_range.2 (by omega), ?_⟩
      change -1 - (((-1 - s).toNat : ℕ) : ℤ) = s
      omega
  rw [finsum_eq_sum_of_support_subset f hsub, sum_union hd, sum_map, sum_map, sum_add_distrib]
  rfl

lemma n25_a_neg_one_zpow_nat (r : ℕ) : (-1 : F) ^ (-1 - (r : ℤ)) = -(-1) ^ r := by
  rw [show -1 - (r : ℤ) = -((r + 1 : ℕ) : ℤ) by push_cast; ring, n25_a_neg_one_zpow_neg,
    zpow_natCast, pow_succ, mul_neg_one]

lemma n25_aG_fold (q : F) {n r : ℕ} (hr : r ≤ n) :
    n25_aG q (2 * n + 1) ((n : ℤ) + 1 + r) = qChoose q (2 * n + 1) (n - r) := by
  rw [show (n : ℤ) + 1 + r = ((2 * n + 1 : ℕ) : ℤ) - ((n - r : ℕ) : ℤ) by push_cast [hr]; ring,
    n25_aG_symm, n25_aG_nat]

/-- The pair for `φ₁₀` with Gaussian binomials:
`Σ_{r≤n} (−1)^r q^{C(r+1,2)}(U_r + q^r U_{r−1})[2n+1; n−r] = (q; q)_n`. -/
theorem n25_a_sum_phi {q : F} (hq : q ≠ 0) (n : ℕ) :
    ∑ r ∈ range (n + 1), (-1) ^ r * q ^ (r + 1).choose 2 *
      (n25_aU q r + q ^ r * n25_aUp q r) * qChoose q (2 * n + 1) (n - r) = (q; q)_n := by
  rw [← (n25_aT_zero hq n).2, n25_aT, n25_a_fold _ (n + 1) fun s hs ↦ ?_]
  · refine sum_congr rfl fun r hr ↦ ?_
    have hr' : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
    have hY := n25_aY_nat q (r + 1)
    rw [show ((r + 1 : ℕ) : ℤ) - 1 = r by push_cast; ring, n25_aUp_succ] at hY
    have hc : n25_ac2 (-1 - (r : ℤ)) = ((r + 1).choose 2 : ℕ) := by
      rw [show -1 - (r : ℤ) = -(((r + 1 : ℕ) : ℤ)) by push_cast; ring, n25_ac2_neg,
        ← n25_ac2_nat, show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; ring, n25_ac2_succ]
      ring
    have e1 : n25_at q 0 (2 * n + 1) n r =
        (-1) ^ r * q ^ (r + 1).choose 2 * n25_aU q r * qChoose q (2 * n + 1) (n - r) := by
      rw [n25_at, sub_zero, n25_ac2_nat, zpow_natCast, zpow_natCast, hY,
        show (n : ℤ) - r = ((n - r : ℕ) : ℤ) by push_cast [hr']; ring, n25_aG_nat]
    have e2 : n25_at q 0 (2 * n + 1) n (-1 - r) =
        (-1) ^ r * q ^ (r + 1).choose 2 * (q ^ r * n25_aUp q r) *
          qChoose q (2 * n + 1) (n - r) := by
      rw [n25_at, sub_zero, hc, zpow_natCast, n25_a_neg_one_zpow_nat,
        show -1 - (r : ℤ) = -(r : ℤ) - 1 by ring, n25_aY_neg,
        show (n : ℤ) - (-(r : ℤ) - 1) = (n : ℤ) + 1 + r by ring, n25_aG_fold q hr']
      ring
    rw [e1, e2]
    ring
  · have := n25_at_supp hs
    push_cast at this ⊢
    omega

/-- The pair for `ψ₁₀` with Gaussian binomials:
`Σ_{r≤n} (−1)^r q^{C(r+1,2)}(q^r U_r + q^{−1} U_{r−1})[2n+1; n−r] = qⁿ(q; q)_n`. -/
theorem n25_a_sum_psi {q : F} (hq : q ≠ 0) (n : ℕ) :
    ∑ r ∈ range (n + 1), (-1) ^ r * q ^ (r + 1).choose 2 *
      (q ^ r * n25_aU q r + q⁻¹ * n25_aUp q r) * qChoose q (2 * n + 1) (n - r) =
      q ^ n * (q; q)_n := by
  have hT := n25_aT_psi hq n
  rw [n25_aT, ← n25_a_finsum_shift _ 1, n25_a_fold _ (n + 1) fun s hs ↦ ?_] at hT
  · have e : ∀ r ∈ range (n + 1), n25_at q 1 (2 * n + 1) ((n : ℤ) + 1) ((r : ℤ) + 1) +
        n25_at q 1 (2 * n + 1) ((n : ℤ) + 1) (-1 - (r : ℤ) + 1) =
        -q * ((-1) ^ r * q ^ (r + 1).choose 2 * (q ^ r * n25_aU q r + q⁻¹ * n25_aUp q r) *
          qChoose q (2 * n + 1) (n - r)) := by
      intro r hr
      have hr' : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
      have hY := n25_aY_nat q (r + 1)
      rw [show ((r + 1 : ℕ) : ℤ) - 1 = r by push_cast; ring, n25_aUp_succ] at hY
      have hc : q ^ n25_ac2 (-(r : ℤ)) * q ^ r = q ^ (r + 1).choose 2 := by
        rw [← zpow_natCast q r, ← zpow_natCast q ((r + 1).choose 2), ← zpow_add₀ hq, n25_ac2_neg,
          n25_ac2_nat, sub_add_cancel]
      have e1 : n25_at q 1 (2 * n + 1) ((n : ℤ) + 1) ((r : ℤ) + 1) =
          -((-1) ^ r * q ^ (r + 1).choose 2 * q ^ (r + 1) * n25_aU q r *
            qChoose q (2 * n + 1) (n - r)) := by
        rw [n25_at, add_sub_cancel_right, n25_ac2_succ, zpow_add₀ hq, n25_ac2_nat, zpow_natCast,
          n25_a_neg_one_zpow_succ, zpow_natCast, hY,
          show (n : ℤ) + 1 - ((r : ℤ) + 1) = ((n - r : ℕ) : ℤ) by push_cast [hr']; ring, n25_aG_nat,
          show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
        ring
      have e2 : n25_at q 1 (2 * n + 1) ((n : ℤ) + 1) (-1 - (r : ℤ) + 1) =
          -((-1) ^ r * q ^ (r + 1).choose 2 * n25_aUp q r * qChoose q (2 * n + 1) (n - r)) := by
        rw [n25_at, show -1 - (r : ℤ) + 1 = -(r : ℤ) by ring, n25_a_neg_one_zpow_neg, zpow_natCast,
          n25_aY_neg, show (n : ℤ) + 1 - -(r : ℤ) = (n : ℤ) + 1 + r by ring, n25_aG_fold q hr']
        linear_combination (-((-1) ^ r * n25_aUp q r * qChoose q (2 * n + 1) (n - r))) * hc
      rw [e1, e2]
      field_simp
      ring
    rw [sum_congr rfl e, ← mul_sum] at hT
    refine mul_left_cancel₀ (neg_ne_zero.2 hq) ?_
    rw [hT]
    ring
  · have := n25_at_supp hs
    push_cast at this ⊢
    omega

/-! ## The Bailey pairs -/

/-- `α^{(φ)}_r = (−1)^r q^{r(r+1)/2}(U_r + q^r U_{r−1})/(1 − q)`. -/
noncomputable def n25_aαφ (q : F) (r : ℕ) : F :=
  (-1) ^ r * q ^ (r + 1).choose 2 * (n25_aU q r + q ^ r * n25_aUp q r) / (1 - q)

/-- `α^{(ψ)}_r = (−1)^r q^{r(r+1)/2}(q^r U_r + q^{−1} U_{r−1})/(1 − q)`. -/
noncomputable def n25_aαψ (q : F) (r : ℕ) : F :=
  (-1) ^ r * q ^ (r + 1).choose 2 * (q ^ r * n25_aU q r + q⁻¹ * n25_aUp q r) / (1 - q)

/-- `β^{(φ)}_n = (q; q)_n/(q; q)_{2n+1}`. -/
noncomputable def n25_aβφ (q : F) (n : ℕ) : F := (q; q)_n / (q; q)_(2 * n + 1)

/-- `β^{(ψ)}_n = qⁿ(q; q)_n/(q; q)_{2n+1}`. -/
noncomputable def n25_aβψ (q : F) (n : ℕ) : F := q ^ n * (q; q)_n / (q; q)_(2 * n + 1)

lemma n25_a_pair_term {q : F} (hq : ∀ k, (q; q)_k ≠ 0) (A : F) {n r : ℕ} (hr : r ≤ n) :
    A / (1 - q) * (1 / (q; q)_(n - r)) * ((1 - q) / (q; q)_(n + r + 1)) =
      A * qChoose q (2 * n + 1) (n - r) / (q; q)_(2 * n + 1) := by
  have h1 : (1 : F) - q ≠ 0 := by simpa using hq 1
  have h := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) (n := 2 * n + 1) (k := n - r)
    (by omega)
  rw [show 2 * n + 1 - (n - r) = n + r + 1 by omega] at h
  have := hq (n - r)
  have := hq (n + r + 1)
  have h2 := hq (2 * n + 1)
  have hc : qChoose q (2 * n + 1) (n - r) ≠ 0 := fun h0 ↦ h2 (by rw [← h, h0]; ring)
  rw [← h]
  field_simp

/-- The pair `(α^{(φ)}, β^{(φ)})` relative to `a = q`, in the form used by `V105.transfer`:
`Σ_{r≤n} α_r/((q; q)_{n−r}(q²; q)_{n+r}) = β_n`, `(q²; q)_m = (q; q)_{m+1}/(1 − q)`. -/
theorem n25_a_pair_phi {q : F} (hq0 : q ≠ 0) (hq : ∀ k, (q; q)_k ≠ 0) (n : ℕ) :
    ∑ r ∈ range (n + 1), n25_aαφ q r * (1 / (q; q)_(n - r)) *
      ((1 - q) / (q; q)_(n + r + 1)) = n25_aβφ q n := by
  rw [n25_aβφ, ← n25_a_sum_phi hq0 n, sum_div]
  exact sum_congr rfl fun r hr ↦ n25_a_pair_term hq _ (Nat.lt_succ_iff.1 (mem_range.1 hr))

/-- The pair `(α^{(ψ)}, β^{(ψ)})` relative to `a = q`, in the form used by `V105.transfer`. -/
theorem n25_a_pair_psi {q : F} (hq0 : q ≠ 0) (hq : ∀ k, (q; q)_k ≠ 0) (n : ℕ) :
    ∑ r ∈ range (n + 1), n25_aαψ q r * (1 / (q; q)_(n - r)) *
      ((1 - q) / (q; q)_(n + r + 1)) = n25_aβψ q n := by
  rw [n25_aβψ, ← n25_a_sum_psi hq0 n, sum_div]
  exact sum_congr rfl fun r hr ↦ n25_a_pair_term hq _ (Nat.lt_succ_iff.1 (mem_range.1 hr))

/-- The two Bailey pairs of v245 Lemma P332 relative to `a = q`:
`β^{(φ)}_n = (q; q)_n/(q; q)_{2n+1}`, `(1 − q)α^{(φ)}_r = (−1)^r q^{r(r+1)/2}(U_r + q^r U_{r−1})`
and `β^{(ψ)}_n = qⁿβ^{(φ)}_n`, `(1 − q)α^{(ψ)}_r = (−1)^r q^{r(r+1)/2}(q^r U_r + q^{−1}U_{r−1})`,
`U_r = Σ_{k=0}^{r} q^{k(r−k)}`, `U_{−1} = 0`.

Scope: over any field `F` with `q ≠ 0` not a root of unity (`Lovejoy.Gen q`; e.g. `q = X` in
`K⸨X⸩`), Bailey pairs as `Bailey.IsBaileyPair` of the RogersRamanujan library (spelled out with
field division in `Lovejoy.isBaileyPair_iff`); `U_r` is `n25_aU q r` and `U_{r−1}` is
`n25_aUp q r` (`0` for `r = 0`). The text takes the pairs from Choi (1999) and from a polynomial
identity checked for `r ≤ 10`; here they are proved for all `n`, by the two Pascal rules for the
bilateral sums `T_k(N, M) = Σ_s (−1)^s q^{s(s+1)/2} Y_{s−k} [N; M − s]` (`n25_aT`).

[formalises: v245 Lemma P332 (the two Bailey pairs)] -/
theorem n25_a_baileyPairs {q : F} (hq : Lovejoy.Gen q) :
    Bailey.IsBaileyPair q q (n25_aαφ q) (n25_aβφ q) ∧
    Bailey.IsBaileyPair q q (n25_aαψ q) (n25_aβψ q) := by
  have h1 : (1 : F) - q ≠ 0 := by simpa using hq.poch_q 1
  have hqq : ∀ m, (q * q; q)_m = (q; q)_(m + 1) / (1 - q) := fun m ↦ by
    rw [qPochhammer_succ, eq_div_iff h1]; ring
  have key : ∀ (α : ℕ → F) (n r : ℕ), α r / ((q; q)_(n - r) * (q * q; q)_(n + r)) =
      α r * (1 / (q; q)_(n - r)) * ((1 - q) / (q; q)_(n + r + 1)) := fun α n r ↦ by
    have := hq.poch_q (n - r)
    have := hq.poch_q (n + r + 1)
    rw [hqq]
    field_simp
  constructor
  · rw [Lovejoy.isBaileyPair_iff hq hq.poch_qq]
    intro n
    rw [← n25_a_pair_phi hq.ne_zero hq.poch_q n]
    exact (sum_congr rfl fun r _ ↦ key _ n r).symm
  · rw [Lovejoy.isBaileyPair_iff hq hq.poch_qq]
    intro n
    rw [← n25_a_pair_psi hq.ne_zero hq.poch_q n]
    exact (sum_congr rfl fun r _ ↦ key _ n r).symm

end MockTheta.N25
