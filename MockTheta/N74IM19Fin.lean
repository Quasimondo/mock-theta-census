module

public import MockTheta.N25Bailey
import Mathlib.Tactic

/-!
# Finite pentagonal sums with Gaussian binomials in the base `x²`

Over a field `F`, `x ≠ 0`, with `e(k) = k(3k+1)/2` and the Gaussian binomial `[M; j]` in the base
`x²` extended by `0` to `j ∈ ℤ` (`N25.n25_aG`), let

  `T(M, c) = Σ_{k∈ℤ} (−1)^k x^{e(k)} [M; c − k]_{x²}`   (a finite sum, `n74_i_T`).

Then (`n74_i_T_main`, `n74_i_T_odd_up`)

  `T(2n, n) = (x; x²)_n`,  `T(2n+1, n) = (x; x²)_{n+1}`,
  `T(2n+1, n+1) = (x; x²)_{n+1}(1 + x^{2n+1})`.

These are the Bailey pairs behind `X₁` and `χ₁` of v111 (`MockTheta/N74IM19X.lean`).

Proof. The first Pascal rule `[N+1; j] = [N; j] + x^{2(N+1−j)}[N; j−1]`, a shift `k ↦ k − 1` and the
symmetry `[N; j] = [N; N − j]` give `T(N+1, c) = T(N, c) − x^{2(N−c)+1} T(N, N−c)`
(`n74_i_T_one`), since `e(k−1) + 2(N−c+k) = e(−k) + 2(N−c) + 1`. The second rule
`[N+1; j] = [N; j−1] + x^{2j}[N; j]` gives `T(2n+2, n+1) = T(2n+1, n)` (`n74_i_T_two`): the extra
terms `k` and `1 − k` cancel. Induction on `n`.
-/

open Finset
open scoped QTheory

@[expose] public section

namespace MockTheta.N74

open MockTheta.N25

variable {F : Type*} [Field F]

/-- `e(k) = k(3k+1)/2`. -/
def n74_i_e (k : ℤ) : ℤ := (3 * k ^ 2 + k) / 2

lemma n74_i_two_e (k : ℤ) : 2 * n74_i_e k = 3 * k ^ 2 + k := by
  apply Int.mul_ediv_cancel'
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self k
  exact ⟨k ^ 2 + t, by linear_combination ht⟩

lemma n74_i_e_nonneg (k : ℤ) : 0 ≤ n74_i_e k := by
  have := n74_i_two_e k
  rcases le_or_gt 0 k with h | h <;> nlinarith

/-- The term `(−1)^k x^{e(k)} [M; c − k]_{x²}`. -/
def n74_i_t (x : F) (M : ℕ) (c k : ℤ) : F := (-1) ^ k * x ^ n74_i_e k * n25_aG (x ^ 2) M (c - k)

/-- `T(M, c) = Σ_{k∈ℤ} (−1)^k x^{e(k)} [M; c − k]_{x²}`. -/
noncomputable def n74_i_T (x : F) (M : ℕ) (c : ℤ) : F := ∑ᶠ k : ℤ, n74_i_t x M c k

lemma n74_i_t_supp {x : F} {M : ℕ} {c k : ℤ} (h : n74_i_t x M c k ≠ 0) : c - M ≤ k ∧ k ≤ c := by
  have := n25_aG_supp (right_ne_zero_of_mul h)
  omega

lemma n74_i_t_fin (x : F) (M : ℕ) (c : ℤ) : (Function.support (n74_i_t x M c)).Finite :=
  (Set.finite_Icc (c - M) c).subset fun _ hk ↦ n74_i_t_supp hk

lemma n74_i_sq_zpow (x : F) (m : ℤ) : (x ^ 2) ^ m = x ^ (2 * m) := by
  rw [show (x ^ 2 : F) = x ^ (2 : ℤ) by norm_cast, ← zpow_mul]

lemma n74_i_m1 (k : ℤ) : (-1 : F) ^ (k + -1) = -(-1) ^ k := by
  rw [zpow_add₀ (by norm_num), zpow_neg_one, inv_neg, inv_one]
  ring

/-- The first Pascal rule: `T(N+1, c) = T(N, c) − x^{2(N−c)+1} T(N, N−c)`. -/
lemma n74_i_T_one {x : F} (hx : x ≠ 0) (N : ℕ) (c : ℤ) :
    n74_i_T x (N + 1) c = n74_i_T x N c - x ^ (2 * ((N : ℤ) - c) + 1) * n74_i_T x N (N - c) := by
  set w : ℤ → F := fun k ↦ (-1) ^ k * x ^ n74_i_e k *
    ((x ^ 2) ^ ((N : ℤ) + 1 - (c - k)) * n25_aG (x ^ 2) N (c - k - 1)) with hw
  have hterm : ∀ k, n74_i_t x (N + 1) c k = n74_i_t x N c k + w k := fun k ↦ by
    simp only [n74_i_t, hw, n25_aG_one]
    ring
  have hwfin : (Function.support w).Finite :=
    (Set.finite_Icc (c - N - 1) (c - 1)).subset fun k hk ↦ by
      have := n25_aG_supp (right_ne_zero_of_mul (right_ne_zero_of_mul hk))
      exact ⟨by omega, by omega⟩
  have hshift : ∀ k, w (k + -1) = -(x ^ (2 * ((N : ℤ) - c) + 1) * n74_i_t x N (N - c) (-k)) :=
    fun k ↦ by
      have hG : n25_aG (x ^ 2) N ((N : ℤ) - c - -k) = n25_aG (x ^ 2) N (c - (k + -1) - 1) := by
        rw [← n25_aG_symm]
        congr 1
        ring
      have he : x ^ n74_i_e (k + -1) * (x ^ 2) ^ ((N : ℤ) + 1 - (c - (k + -1))) =
          x ^ (2 * ((N : ℤ) - c) + 1) * x ^ n74_i_e (-k) := by
        rw [n74_i_sq_zpow x, ← zpow_add₀ hx, ← zpow_add₀ hx]
        congr 1
        have h1 := n74_i_two_e (k + -1)
        have h2 := n74_i_two_e (-k)
        linarith
      simp only [hw, n74_i_t, hG, n74_i_m1, n25_a_neg_one_zpow_neg]
      linear_combination (-(-1) ^ k * n25_aG (x ^ 2) N (c - (k + -1) - 1)) * he
  have hsum : ∑ᶠ k, w k = -(x ^ (2 * ((N : ℤ) - c) + 1) * n74_i_T x N (N - c)) := by
    rw [← n25_a_finsum_shift w (-1), finsum_congr hshift, finsum_neg_distrib, ← mul_finsum,
      n25_a_finsum_neg (n74_i_t x N (N - c)), n74_i_T]
  unfold n74_i_T at hsum ⊢
  rw [finsum_congr hterm, finsum_add_distrib (n74_i_t_fin x N c) hwfin, hsum]
  ring

/-- The second Pascal rule at `(2n+1, n+1)`: `T(2n+2, n+1) = T(2n+1, n)`. -/
lemma n74_i_T_two {x : F} (hx : x ≠ 0) (n : ℕ) :
    n74_i_T x (2 * n + 1 + 1) ((n : ℤ) + 1) = n74_i_T x (2 * n + 1) n := by
  set z : ℤ → F := fun k ↦ (-1) ^ k * x ^ n74_i_e k *
    ((x ^ 2) ^ ((n : ℤ) + 1 - k) * n25_aG (x ^ 2) (2 * n + 1) ((n : ℤ) + 1 - k)) with hz
  have hterm : ∀ k, n74_i_t x (2 * n + 1 + 1) ((n : ℤ) + 1) k =
      n74_i_t x (2 * n + 1) n k + z k := fun k ↦ by
    simp only [n74_i_t, hz, n25_aG_two, show (n : ℤ) + 1 - k - 1 = n - k by ring]
    ring
  have hsupp : Function.support z ⊆ ↑(Icc (-(n : ℤ)) ((n : ℤ) + 1)) := fun k hk ↦ by
    have := n25_aG_supp (right_ne_zero_of_mul (right_ne_zero_of_mul hk))
    push_cast at this
    exact mem_coe.2 (mem_Icc.2 ⟨by omega, by omega⟩)
  have hzfin : (Function.support z).Finite :=
    (Icc (-(n : ℤ)) ((n : ℤ) + 1)).finite_toSet.subset hsupp
  have hzero : ∑ᶠ k, z k = 0 := by
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    refine sum_involution (fun k _ ↦ 1 - k) (fun k _ ↦ ?_) (fun k _ _ h ↦ ?_) (fun k hk ↦ ?_)
      (fun k _ ↦ by ring)
    · have hG : n25_aG (x ^ 2) (2 * n + 1) ((n : ℤ) + 1 - (1 - k)) =
          n25_aG (x ^ 2) (2 * n + 1) ((n : ℤ) + 1 - k) := by
        rw [← n25_aG_symm]
        congr 1
        push_cast
        ring
      have hs : (-1 : F) ^ (1 - k) = -(-1) ^ k := by
        rw [show 1 - k = -k + 1 by ring, zpow_add₀ (by norm_num), zpow_one,
          n25_a_neg_one_zpow_neg]
        ring
      have he : x ^ n74_i_e (1 - k) * (x ^ 2) ^ ((n : ℤ) + 1 - (1 - k)) =
          x ^ n74_i_e k * (x ^ 2) ^ ((n : ℤ) + 1 - k) := by
        rw [n74_i_sq_zpow x, n74_i_sq_zpow x, ← zpow_add₀ hx, ← zpow_add₀ hx]
        congr 1
        have h1 := n74_i_two_e (1 - k)
        have h2 := n74_i_two_e k
        linarith
      simp only [hz, hG, hs]
      linear_combination (-(-1) ^ k * n25_aG (x ^ 2) (2 * n + 1) ((n : ℤ) + 1 - k)) * he
    · omega
    · rw [mem_Icc] at hk ⊢
      omega
  rw [n74_i_T, finsum_congr hterm, finsum_add_distrib (n74_i_t_fin x _ _) hzfin, hzero,
    add_zero, n74_i_T]

lemma n74_i_T_zero (x : F) : n74_i_T x 0 0 = 1 := by
  rw [n74_i_T, finsum_eq_single _ 0 fun k hk ↦ ?_]
  · simp [n74_i_t, n74_i_e, n25_aG]
  · rw [n74_i_t]
    rcases lt_or_gt_of_ne hk with h | h
    · rw [n25_aG_gt _ 0 (by push_cast; omega), mul_zero]
    · rw [n25_aG_neg _ 0 (by omega), mul_zero]

/-- `T(2n, n) = (x; x²)_n` and `T(2n+1, n) = (x; x²)_{n+1}`. -/
lemma n74_i_T_main {x : F} (hx : x ≠ 0) (n : ℕ) :
    n74_i_T x (2 * n) n = (x; x ^ 2)_n ∧ n74_i_T x (2 * n + 1) n = (x; x ^ 2)_(n + 1) := by
  have hB : ∀ m : ℕ, n74_i_T x (2 * m + 1) m = (1 - x ^ (2 * m + 1)) * n74_i_T x (2 * m) m :=
    fun m ↦ by
      rw [n74_i_T_one hx, show ((2 * m : ℕ) : ℤ) - m = m by push_cast; ring,
        show 2 * (m : ℤ) + 1 = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      ring
  induction n with
  | zero =>
    refine ⟨by simpa [qPochhammer_zero] using n74_i_T_zero x, ?_⟩
    rw [hB, show 2 * 0 = 0 by rfl, Nat.cast_zero, n74_i_T_zero]
    simp [qPochhammer_succ', qPochhammer_zero]
  | succ n ih =>
    have h1 : n74_i_T x (2 * (n + 1)) ((n + 1 : ℕ) : ℤ) = (x; x ^ 2)_(n + 1) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by
        push_cast; ring, n74_i_T_two hx, ih.2]
    refine ⟨h1, ?_⟩
    rw [hB, h1, qPochhammer_succ' (n := n + 1)]
    ring

/-- `T(2n+1, n+1) = (x; x²)_{n+1}(1 + x^{2n+1})`. -/
lemma n74_i_T_odd_up {x : F} (hx : x ≠ 0) (n : ℕ) :
    n74_i_T x (2 * n + 1) ((n : ℤ) + 1) = (x; x ^ 2)_(n + 1) * (1 + x ^ (2 * n + 1)) := by
  have h := n74_i_T_one hx (2 * n + 1) ((n : ℤ) + 1)
  rw [n74_i_T_two hx, show ((2 * n + 1 : ℕ) : ℤ) - ((n : ℤ) + 1) = n by push_cast; ring,
    show 2 * (n : ℤ) + 1 = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    (n74_i_T_main hx n).2] at h
  linear_combination -h

end MockTheta.N74
