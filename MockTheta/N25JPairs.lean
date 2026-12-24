module

public import MockTheta.N25JDefs
import Mathlib.Tactic

/-!
# Two Slater-type Bailey pairs relative to `a = q` and their chain relations

Auxiliary results for v235 Lemma P311 (b) (`docs/addendum-v235.md` §1). Over a field `F` with
`q ≠ 0` not a root of unity, for `t ∈ ℤ` and `j = ι(r)` (`ι(2k) = k`, `ι(2k + 1) = −k − 1`,
`n25_jι`):

  `α^{(t)}_r = (−1)^j q^{−j²−tj}/(1 − q)`,
  `β^{(t)}_n = Σ_{r≤n} α^{(t)}_r/((q; q)_{n−r}(q²; q)_{n+r})`

is a Bailey pair relative to `a = q` (`n25_j_pair`; this is the definition of `β`), and one step
of the Bailey chain (`Lovejoy.chain`) gives

  `Σ_{j≤N} q^{j²+j} β^{(1)}_j/(q; q)_{N−j} = (−q; q)_N/(q; q)_{2N+1}` (`n25_j_chain_one`),
  `Σ_{j≤N} q^{j²+j} β^{(−1)}_j/(q; q)_{N−j} = q^N(−q; q)_N/(q; q)_{2N+1}` (`n25_j_chain_neg`).

Proof. The chain turns `(α, β)` into the pair `(q^{r²+r}α_r, Σ_{j≤n} q^{j²+j}β_j/(q; q)_{n−j})`,
and `r² + r = 4j² + 2j` for `j = ι(r)`, `1/((q; q)_{N−r}(q²; q)_{N+r}) =
(1 − q)[2N+1; N−r]/(q; q)_{2N+1}`; so with `e = 2 − t` the claims are (`n25_ja_chain`)

  `(A_e)  Σ_{r≤N} (−1)^{ι r} q^{3(ι r)²+e·ι r}[2N+1; N−r] = (−q; q)_N` (`e = 1`),
  `= q^N(−q; q)_N` (`e = 3`).

With the Gaussian binomial `G(M, j) = [M; j]` extended by `0` to `j ∈ ℤ` (`n25_aG`) put

  `D_e(M, c) = Σ_{i∈ℤ} (−1)^i q^{3i²+ei} G(M, c − 2i)` (`n25_ja_D`, a finite sum);

the left side of `(A_e)` is `D_e(2N+1, N)` (`n25_ja_fold`: `r ↦ ι(r)` is a bijection `ℕ → ℤ` and
`[2N+1; N−r] = G(2N+1, N − 2ι(r))` for `r ≤ N`). The two Pascal rules, the shift `i ↦ i + 1` and
the reflection `i ↦ −i` give

* (P1) `D_e(M+1, c) = D_e(M, c−1) + q^c D_{e−2}(M, c)` (`n25_ja_D_P1`),
* (P2) `D_e(M+1, c) = D_e(M, c) + q^{M+1−c} D_{e+2}(M, c−1)` (`n25_ja_D_P2`),
* (Sh) `D_e(M, c) = −q^{3+e} D_{e+6}(M, c−2)` (`n25_ja_D_shift`),
* (Sy) `D_e(M, c) = D_{−e}(M, M−c)` (`n25_ja_D_symm`),

and `D_3(2N, N−1) = 0` because its terms `i` and `−1−i` cancel (`n25_ja_Z`). With
`U_N = D_1(2N+1, N)`, `E_N = D_1(2N, N)`, `V_N = D_1(2N, N−1)`, `X_N = D_3(2N+1, N−1)`:

* `U_N = V_N + q^N E_N` (P1, Sy), `E_{N+1} = (1 + q^{N+1})U_N` (P1, Sy),
* `X_N = D_3(2N, N−1) + q^{N+2}D_5(2N, N−2) = −q^N E_N` (P2, Sh at `e = −1`, Sy; `n25_ja_X`),
* `V_{N+1} = U_N + q^{N+2}X_N = U_N − q^{2N+2}E_N` (P2),

so `U_N = E_N = (−q; q)_N` by induction (`n25_ja_UE`), which is `(A_1)`; and
`D_3(2N+1, N) = −X_N = q^N(−q; q)_N` by (Sy) and (Sh) at `e = −3` (`n25_ja_D_three`), which is
`(A_3)`.
-/

@[expose] public section

open Finset
open scoped QTheory

namespace MockTheta.N25

variable {F : Type*} [Field F]

/-! ## The bilateral index -/

lemma n25_ja_ι_even (k : ℕ) : n25_jι (2 * k) = k := by simp [n25_jι]

lemma n25_ja_ι_odd (k : ℕ) : n25_jι (2 * k + 1) = -(k : ℤ) - 1 := by
  rw [n25_jι, ite_eq_right (by omega), show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  push_cast
  ring

lemma n25_ja_ι_inj : Function.Injective n25_jι := by
  intro a b h
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' b with ⟨l, rfl | rfl⟩ <;>
    simp only [n25_ja_ι_even, n25_ja_ι_odd] at h <;> omega

/-- `r² + r = 4j² + 2j` for `j = ι(r)`. -/
lemma n25_ja_ι_sq (r : ℕ) : (r : ℤ) ^ 2 + r = 4 * n25_jι r ^ 2 + 2 * n25_jι r := by
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · rw [n25_ja_ι_even]
    push_cast
    ring
  · rw [n25_ja_ι_odd]
    push_cast
    ring

/-! ## The sums `D_e(M, c)` -/

/-- The term `(−1)^i q^{3i²+ei} [M; c − 2i]` of `D_e(M, c)`. -/
def n25_ja_d (q : F) (e : ℤ) (M : ℕ) (c i : ℤ) : F :=
  (-1) ^ i * q ^ (3 * i ^ 2 + e * i) * n25_aG q M (c - 2 * i)

/-- `D_e(M, c) = Σ_{i∈ℤ} (−1)^i q^{3i²+ei} [M; c − 2i]` (a finite sum). -/
noncomputable def n25_ja_D (q : F) (e : ℤ) (M : ℕ) (c : ℤ) : F := ∑ᶠ i : ℤ, n25_ja_d q e M c i

lemma n25_ja_d_supp {q : F} {e : ℤ} {M : ℕ} {c i : ℤ} (h : n25_ja_d q e M c i ≠ 0) :
    0 ≤ c - 2 * i ∧ c - 2 * i ≤ M :=
  n25_aG_supp (right_ne_zero_of_mul h)

lemma n25_ja_d_fin (q : F) (e : ℤ) (M : ℕ) (c : ℤ) :
    (Function.support (n25_ja_d q e M c)).Finite := by
  have hinj : Set.InjOn (fun i : ℤ ↦ c - 2 * i) ((fun i : ℤ ↦ c - 2 * i) ⁻¹' Set.Icc 0 (M : ℤ)) :=
    fun a _ b _ hab ↦ by
      have : c - 2 * a = c - 2 * b := hab
      omega
  exact ((Set.finite_Icc (0 : ℤ) M).preimage hinj).subset fun i hi ↦ n25_ja_d_supp hi

/-- The first Pascal rule, termwise. -/
lemma n25_ja_d_P1 {q : F} (hq : q ≠ 0) (e : ℤ) (M : ℕ) (c i : ℤ) :
    n25_ja_d q e (M + 1) c i =
      n25_ja_d q e M (c - 1) i + q ^ c * n25_ja_d q (e - 2) M c i := by
  have e1 : q ^ (3 * i ^ 2 + e * i) * q ^ (c - 2 * i) =
      q ^ c * q ^ (3 * i ^ 2 + (e - 2) * i) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq]
    congr 1
    ring
  simp only [n25_ja_d]
  rw [n25_aG_two, show c - 1 - 2 * i = c - 2 * i - 1 by ring]
  linear_combination ((-1) ^ i * n25_aG q M (c - 2 * i)) * e1

/-- (P1): `D_e(M + 1, c) = D_e(M, c − 1) + q^c D_{e−2}(M, c)`. -/
lemma n25_ja_D_P1 {q : F} (hq : q ≠ 0) (e : ℤ) (M : ℕ) (c : ℤ) :
    n25_ja_D q e (M + 1) c = n25_ja_D q e M (c - 1) + q ^ c * n25_ja_D q (e - 2) M c := by
  simp only [n25_ja_D]
  rw [finsum_congr (n25_ja_d_P1 hq e M c), finsum_add_distrib (n25_ja_d_fin q e M (c - 1))
    ((n25_ja_d_fin q (e - 2) M c).subset fun _ hs ↦ right_ne_zero_of_mul hs), ← mul_finsum]

/-- The second Pascal rule, termwise. -/
lemma n25_ja_d_P2 {q : F} (hq : q ≠ 0) (e : ℤ) (M : ℕ) (c i : ℤ) :
    n25_ja_d q e (M + 1) c i =
      n25_ja_d q e M c i + q ^ ((M : ℤ) + 1 - c) * n25_ja_d q (e + 2) M (c - 1) i := by
  have e1 : q ^ (3 * i ^ 2 + e * i) * q ^ ((M : ℤ) + 1 - (c - 2 * i)) =
      q ^ ((M : ℤ) + 1 - c) * q ^ (3 * i ^ 2 + (e + 2) * i) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq]
    congr 1
    ring
  simp only [n25_ja_d]
  rw [n25_aG_one, show c - 1 - 2 * i = c - 2 * i - 1 by ring]
  linear_combination ((-1) ^ i * n25_aG q M (c - 2 * i - 1)) * e1

/-- (P2): `D_e(M + 1, c) = D_e(M, c) + q^{M+1−c} D_{e+2}(M, c − 1)`. -/
lemma n25_ja_D_P2 {q : F} (hq : q ≠ 0) (e : ℤ) (M : ℕ) (c : ℤ) :
    n25_ja_D q e (M + 1) c =
      n25_ja_D q e M c + q ^ ((M : ℤ) + 1 - c) * n25_ja_D q (e + 2) M (c - 1) := by
  simp only [n25_ja_D]
  rw [finsum_congr (n25_ja_d_P2 hq e M c), finsum_add_distrib (n25_ja_d_fin q e M c)
    ((n25_ja_d_fin q (e + 2) M (c - 1)).subset fun _ hs ↦ right_ne_zero_of_mul hs), ← mul_finsum]

/-- The shift `i ↦ i + 1`, termwise. -/
lemma n25_ja_d_shift {q : F} (hq : q ≠ 0) (e : ℤ) (M : ℕ) (c i : ℤ) :
    n25_ja_d q e M c (i + 1) = -(q ^ (3 + e) * n25_ja_d q (e + 6) M (c - 2) i) := by
  have e1 : q ^ (3 * (i + 1) ^ 2 + e * (i + 1)) =
      q ^ (3 + e) * q ^ (3 * i ^ 2 + (e + 6) * i) := by
    rw [← zpow_add₀ hq]
    congr 1
    ring
  simp only [n25_ja_d]
  rw [n25_a_neg_one_zpow_succ, e1, show c - 2 * (i + 1) = c - 2 - 2 * i by ring]
  ring

/-- (Sh): `D_e(M, c) = −q^{3+e} D_{e+6}(M, c − 2)`. -/
lemma n25_ja_D_shift {q : F} (hq : q ≠ 0) (e : ℤ) (M : ℕ) (c : ℤ) :
    n25_ja_D q e M c = -(q ^ (3 + e) * n25_ja_D q (e + 6) M (c - 2)) := by
  simp only [n25_ja_D]
  rw [← n25_a_finsum_shift (n25_ja_d q e M c) 1, finsum_congr (n25_ja_d_shift hq e M c),
    finsum_neg_distrib, ← mul_finsum]

/-- The reflection `i ↦ −i`, termwise. -/
lemma n25_ja_d_symm (q : F) (e : ℤ) (M : ℕ) (c i : ℤ) :
    n25_ja_d q e M c (-i) = n25_ja_d q (-e) M ((M : ℤ) - c) i := by
  simp only [n25_ja_d]
  rw [n25_a_neg_one_zpow_neg, show (M : ℤ) - c - 2 * i = (M : ℤ) - (c - 2 * -i) by ring,
    n25_aG_symm, show 3 * (-i) ^ 2 + e * -i = 3 * i ^ 2 + -e * i by ring]

/-- (Sy): `D_e(M, c) = D_{−e}(M, M − c)`. -/
lemma n25_ja_D_symm (q : F) (e : ℤ) (M : ℕ) (c : ℤ) :
    n25_ja_D q e M c = n25_ja_D q (-e) M ((M : ℤ) - c) := by
  simp only [n25_ja_D]
  rw [← n25_a_finsum_neg (n25_ja_d q e M c), finsum_congr (n25_ja_d_symm q e M c)]

/-! ## Special values -/

lemma n25_ja_D_zero (q : F) (e : ℤ) : n25_ja_D q e 0 0 = 1 := by
  rw [n25_ja_D, finsum_eq_single _ 0 fun i hi ↦ ?_]
  · simp [n25_ja_d, n25_aG]
  · rw [n25_ja_d]
    rcases lt_or_gt_of_ne hi with h | h
    · rw [n25_aG_gt q 0 (by push_cast; omega), mul_zero]
    · rw [n25_aG_neg q 0 (by omega), mul_zero]

lemma n25_ja_D_zero_neg (q : F) (e : ℤ) : n25_ja_D q e 0 (-1) = 0 := by
  rw [n25_ja_D]
  refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
  rw [n25_ja_d]
  rcases lt_or_ge (-1 - 2 * i) 0 with h | h
  · rw [n25_aG_neg q 0 h, mul_zero]
  · rw [n25_aG_gt q 0 (by push_cast; omega), mul_zero]

/-- `D_3(2N, N − 1) = 0`: the terms `i` and `−1 − i` cancel. -/
lemma n25_ja_Z (q : F) (N : ℕ) : n25_ja_D q 3 (2 * N) ((N : ℤ) - 1) = 0 := by
  rw [n25_ja_D, n25_a_fold _ (N + 1) fun i hi ↦ ?_]
  · refine sum_eq_zero fun r _ ↦ ?_
    have hG : n25_aG q (2 * N) ((N : ℤ) - 1 - 2 * (-1 - (r : ℤ))) =
        n25_aG q (2 * N) ((N : ℤ) - 1 - 2 * r) := by
      rw [← n25_aG_symm]
      congr 1
      push_cast
      ring
    have he : 3 * (-1 - (r : ℤ)) ^ 2 + 3 * (-1 - (r : ℤ)) = 3 * (r : ℤ) ^ 2 + 3 * r := by ring
    rw [n25_ja_d, n25_ja_d, hG, he, n25_a_neg_one_zpow_nat, zpow_natCast]
    ring
  · have := n25_ja_d_supp hi
    push_cast at this ⊢
    omega

/-- `X_N = D_3(2N + 1, N − 1) = −q^N D_1(2N, N)`. -/
lemma n25_ja_X {q : F} (hq : q ≠ 0) (N : ℕ) :
    n25_ja_D q 3 (2 * N + 1) ((N : ℤ) - 1) = -(q ^ N * n25_ja_D q 1 (2 * N) N) := by
  have h1 := n25_ja_D_P2 hq 3 (2 * N) ((N : ℤ) - 1)
  have h2 := n25_ja_D_shift hq (-1) (2 * N) N
  have h3 := n25_ja_D_symm q 1 (2 * N) N
  rw [n25_ja_Z, zero_add, show (3 : ℤ) + 2 = 5 by norm_num,
    show ((2 * N : ℕ) : ℤ) + 1 - ((N : ℤ) - 1) = (N : ℤ) + 2 by push_cast; ring,
    show (N : ℤ) - 1 - 1 = N - 2 by ring] at h1
  rw [show (3 : ℤ) + -1 = 2 by norm_num, show (-1 : ℤ) + 6 = 5 by norm_num] at h2
  rw [show ((2 * N : ℕ) : ℤ) - N = N by push_cast; ring] at h3
  rw [h1, h3, h2, zpow_add₀ hq, zpow_natCast]
  ring

/-! ## The closed forms -/

/-- `D_1(2N + 1, N) = D_1(2N, N) = (−q; q)_N`. -/
lemma n25_ja_UE {q : F} (hq : q ≠ 0) (N : ℕ) :
    n25_ja_D q 1 (2 * N + 1) N = (-q; q)_N ∧ n25_ja_D q 1 (2 * N) N = (-q; q)_N := by
  -- `U_N = V_N + q^N E_N`
  have hi : ∀ N : ℕ, n25_ja_D q 1 (2 * N + 1) N =
      n25_ja_D q 1 (2 * N) ((N : ℤ) - 1) + q ^ N * n25_ja_D q 1 (2 * N) N := by
    intro N
    have h3 := n25_ja_D_symm q 1 (2 * N) N
    rw [show ((2 * N : ℕ) : ℤ) - N = N by push_cast; ring] at h3
    rw [n25_ja_D_P1 hq, show (1 : ℤ) - 2 = -1 by norm_num, ← h3, zpow_natCast]
  -- `E_{N+1} = (1 + q^{N+1}) U_N`
  have hii : ∀ N : ℕ, n25_ja_D q 1 (2 * (N + 1)) ((N + 1 : ℕ) : ℤ) =
      (1 + q ^ (N + 1)) * n25_ja_D q 1 (2 * N + 1) N := by
    intro N
    have h3 := n25_ja_D_symm q 1 (2 * N + 1) N
    rw [show ((2 * N + 1 : ℕ) : ℤ) - N = ((N + 1 : ℕ) : ℤ) by push_cast; ring] at h3
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, n25_ja_D_P1 hq,
      show (1 : ℤ) - 2 = -1 by norm_num, ← h3,
      show ((N + 1 : ℕ) : ℤ) - 1 = N by push_cast; ring, zpow_natCast]
    ring
  -- `V_{N+1} = U_N + q^{N+2} X_N = U_N − q^{2N+2} E_N`
  have hiii : ∀ N : ℕ, n25_ja_D q 1 (2 * (N + 1)) (((N + 1 : ℕ) : ℤ) - 1) =
      n25_ja_D q 1 (2 * N + 1) N - q ^ (2 * (N + 1)) * n25_ja_D q 1 (2 * N) N := by
    intro N
    rw [show ((N + 1 : ℕ) : ℤ) - 1 = N by push_cast; ring,
      show 2 * (N + 1) = 2 * N + 1 + 1 by ring, n25_ja_D_P2 hq,
      show (1 : ℤ) + 2 = 3 by norm_num, n25_ja_X hq,
      show ((2 * N + 1 : ℕ) : ℤ) + 1 - N = ((N + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    ring
  induction N with
  | zero =>
    have h : n25_ja_D q 1 (2 * 0) ((0 : ℕ) : ℤ) = (-q; q)_0 := by
      rw [qPochhammer_zero, mul_zero, Nat.cast_zero, n25_ja_D_zero]
    have hV : n25_ja_D q 1 (2 * 0) (((0 : ℕ) : ℤ) - 1) = 0 := by
      rw [mul_zero, Nat.cast_zero, zero_sub, n25_ja_D_zero_neg]
    refine ⟨?_, h⟩
    rw [hi 0, hV, h, pow_zero, one_mul, zero_add]
  | succ N ih =>
    have hE : n25_ja_D q 1 (2 * (N + 1)) ((N + 1 : ℕ) : ℤ) = (-q; q)_(N + 1) := by
      rw [hii N, ih.1, qPochhammer_succ' (n := N)]
      ring
    refine ⟨?_, hE⟩
    rw [hi (N + 1), hiii N, hE, ih.1, ih.2, qPochhammer_succ' (n := N)]
    ring

/-- `D_3(2N + 1, N) = q^N (−q; q)_N`. -/
lemma n25_ja_D_three {q : F} (hq : q ≠ 0) (N : ℕ) :
    n25_ja_D q 3 (2 * N + 1) N = q ^ N * (-q; q)_N := by
  have h1 := n25_ja_D_symm q 3 (2 * N + 1) ((N : ℤ) - 1)
  have h2 := n25_ja_D_shift hq (-3) (2 * N + 1) ((N : ℤ) + 2)
  rw [show ((2 * N + 1 : ℕ) : ℤ) - ((N : ℤ) - 1) = (N : ℤ) + 2 by push_cast; ring, h2,
    show (3 : ℤ) + -3 = 0 by norm_num, zpow_zero, one_mul, show (-3 : ℤ) + 6 = 3 by norm_num,
    add_sub_cancel_right, n25_ja_X hq, (n25_ja_UE hq N).2] at h1
  exact (neg_injective h1).symm

/-! ## Folding and the Bailey pairs -/

/-- `D_e(2N + 1, N) = Σ_{r≤N} (−1)^{ι r} q^{3(ι r)²+e·ι r} [2N+1; N−r]`. -/
lemma n25_ja_fold (q : F) (e : ℤ) (N : ℕ) :
    n25_ja_D q e (2 * N + 1) N = ∑ r ∈ range (N + 1),
      (-1) ^ n25_jι r * q ^ (3 * n25_jι r ^ 2 + e * n25_jι r) *
        qChoose q (2 * N + 1) (N - r) := by
  have hsub : Function.support (n25_ja_d q e (2 * N + 1) N) ⊆
      ↑((range (N + 1)).map ⟨n25_jι, n25_ja_ι_inj⟩) := by
    intro i hi
    have h := n25_ja_d_supp hi
    push_cast at h
    rw [mem_coe, mem_map]
    rcases le_or_gt 0 i with h0 | h0
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = (k : ℤ) := ⟨i.toNat, by omega⟩
      exact ⟨2 * k, mem_range.2 (by omega), n25_ja_ι_even k⟩
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = -(k : ℤ) - 1 := ⟨(-i - 1).toNat, by omega⟩
      exact ⟨2 * k + 1, mem_range.2 (by omega), n25_ja_ι_odd k⟩
  rw [n25_ja_D, finsum_eq_sum_of_support_subset _ hsub, sum_map]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hr)
  simp only [Function.Embedding.coeFn_mk, n25_ja_d]
  congr 1
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · rw [n25_ja_ι_even, show (N : ℤ) - 2 * (k : ℤ) = ((N - 2 * k : ℕ) : ℤ) by push_cast [hr']; ring,
      n25_aG_nat]
  · rw [n25_ja_ι_odd, ← n25_aG_fold q hr']
    congr 1
    push_cast
    ring

/-- The pair `(α^{(t)}, β^{(t)})` is a Bailey pair relative to `a = q`. -/
theorem n25_j_pair {q : F} (hq : Lovejoy.Gen q) (t : ℤ) :
    Bailey.IsBaileyPair q q (n25_jα q t) (n25_jβ q t) :=
  (Lovejoy.isBaileyPair_iff hq hq.poch_qq _ _).2 fun _ ↦ rfl

/-- One step of the Bailey chain for `(α^{(t)}, β^{(t)})`:
`Σ_{j≤N} q^{j²+j} β^{(t)}_j/(q; q)_{N−j} = D_{2−t}(2N + 1, N)/(q; q)_{2N+1}`. -/
lemma n25_ja_chain {q : F} (hq : Lovejoy.Gen q) (t : ℤ) (N : ℕ) :
    ∑ j ∈ range (N + 1), q ^ (j ^ 2 + j) * n25_jβ q t j / (q; q)_(N - j) =
      n25_ja_D q (2 - t) (2 * N + 1) N / (q; q)_(2 * N + 1) := by
  have h := (Lovejoy.isBaileyPair_iff hq hq.poch_qq _ _).1
    (Lovejoy.chain hq hq.poch_qq _ _ (n25_j_pair hq t)) N
  beta_reduce at h
  have hL : ∑ j ∈ range (N + 1), q ^ (j ^ 2 + j) * n25_jβ q t j / (q; q)_(N - j) =
      ∑ j ∈ range (N + 1), q ^ j * q ^ (j ^ 2) * bInv (q; q)_(N - j) * n25_jβ q t j :=
    sum_congr rfl fun j _ ↦ by
      rw [Lovejoy.bInv_of_ne (hq.poch_q _), pow_add]
      ring
  have h1 : (1 : F) - q ≠ 0 := by simpa using hq.poch_q 1
  rw [hL, h, n25_ja_fold, sum_div]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hr)
  have hqq : (q * q; q)_(N + r) = (q; q)_(N + r + 1) / (1 - q) := by
    rw [qPochhammer_succ, eq_div_iff h1]
    ring
  have hpow : q ^ r * q ^ (r ^ 2) * q ^ (-n25_jι r ^ 2 - t * n25_jι r) =
      q ^ (3 * n25_jι r ^ 2 + (2 - t) * n25_jι r) := by
    rw [← pow_add, ← zpow_natCast q (r + r ^ 2), ← zpow_add₀ hq.ne_zero]
    congr 1
    have := n25_ja_ι_sq r
    push_cast
    linear_combination this
  have h2 := hq.poch_q (N - r)
  have h3 := hq.poch_q (N + r + 1)
  rw [← n25_a_pair_term hq.poch_q _ hr', ← hpow, n25_jα, hqq]
  field_simp

/-- The chain relation for `t = 1`:
`Σ_{j≤N} q^{j²+j} β^{(1)}_j/(q; q)_{N−j} = (−q; q)_N/(q; q)_{2N+1}`. -/
theorem n25_j_chain_one {q : F} (hq : Lovejoy.Gen q) (N : ℕ) :
    ∑ j ∈ range (N + 1), q ^ (j ^ 2 + j) * n25_jβ q 1 j / (q; q)_(N - j) =
      (-q; q)_N / (q; q)_(2 * N + 1) := by
  rw [n25_ja_chain hq 1 N, show (2 : ℤ) - 1 = 1 by norm_num, (n25_ja_UE hq.ne_zero N).1]

/-- The chain relation for `t = −1`:
`Σ_{j≤N} q^{j²+j} β^{(−1)}_j/(q; q)_{N−j} = q^N(−q; q)_N/(q; q)_{2N+1}`. -/
theorem n25_j_chain_neg {q : F} (hq : Lovejoy.Gen q) (N : ℕ) :
    ∑ j ∈ range (N + 1), q ^ (j ^ 2 + j) * n25_jβ q (-1) j / (q; q)_(N - j) =
      q ^ N * (-q; q)_N / (q; q)_(2 * N + 1) := by
  rw [n25_ja_chain hq (-1) N, show (2 : ℤ) - -1 = 3 by norm_num, n25_ja_D_three hq.ne_zero N]

end MockTheta.N25
