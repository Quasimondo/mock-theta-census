module

public import MockTheta.N25Bailey
import Mathlib.Tactic

/-!
# A finite cubic identity with Gaussian binomials

Over a field `F`, `q ≠ 0`, with the Gaussian binomial `[N; j]` in the base `q` extended by `0` to
`j ∈ ℤ` (`N25.n25_aG`), let `t = N − 2c + 1` and

  `D(N, c) = Σ_{m∈ℤ} q^{6m²+2tm}([N; c − 3m] − [N; c − 3m − 1])`   (a finite sum, `n74_j_D`).

Then (`n74_j_D_main`)

  `D(2n, n) = qⁿ`,   `D(2n+1, n) = qⁿ`,

that is `Σ_m q^{6m²+2m}([2n; n−3m] − [2n; n−3m−1]) = qⁿ` and
`Σ_m q^{6m²+4m}([2n+1; n−3m] − [2n+1; n−3m−1]) = qⁿ`. These are the Bailey pairs relative to
`a = 1` and `a = q` with `β_n = qⁿ/(q; q)_{2n}` and `β_n = qⁿ/(q; q)_{2n+1}`
(`MockTheta/N74JPair.lean`).

Proof. The symmetry `[N; j] = [N; N − j]` gives `D(N, N + 1 − c) = −D(N, c)` (`n74_j_D_symm`).
The recurrence `D(N+1, c) = −q^{2c−N} D(N, c+1)` (`n74_j_D_rec`) is a telescoping sum: with the
first Pascal rule for `[N+1; c−3m]`, the second for `[N+1; c−3m−1]` and the relation
`[N; j](1 − q^j) = [N; j−1](1 − q^{N+1−j})` (`n74_j_rel`) the `m`-th term of the left side plus
`q^{2c−N}` times that of `D(N, c+1)` is `K(m) − K(m−1)` with
`K(m) = −q^{6m²+2(N+2−2c)m+3m+N+2−c}[N; c − 2 − 3m]` (`n74_j_term`). Induction on `n`.
-/

open Finset
open scoped QTheory

@[expose] public section

namespace MockTheta.N74

open MockTheta.N25

variable {F : Type*} [Field F]

/-- The term `q^{6m²+2tm}([N; c − 3m] − [N; c − 3m − 1])`, `t = N − 2c + 1`. -/
def n74_j_t (q : F) (N : ℕ) (c m : ℤ) : F :=
  q ^ (6 * m ^ 2 + 2 * ((N : ℤ) - 2 * c + 1) * m) *
    (n25_aG q N (c - 3 * m) - n25_aG q N (c - 3 * m - 1))

/-- `D(N, c) = Σ_{m∈ℤ} q^{6m²+2tm}([N; c − 3m] − [N; c − 3m − 1])`. -/
noncomputable def n74_j_D (q : F) (N : ℕ) (c : ℤ) : F := ∑ᶠ m : ℤ, n74_j_t q N c m

lemma n74_j_t_fin (q : F) (N : ℕ) (c : ℤ) : (Function.support (n74_j_t q N c)).Finite := by
  refine (Set.finite_Icc ((c - N - 1) / 3 - 1) (c / 3 + 1)).subset fun m hm ↦ ?_
  have h : n25_aG q N (c - 3 * m) ≠ 0 ∨ n25_aG q N (c - 3 * m - 1) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hm (by simp [n74_j_t, hc.1, hc.2])
  rcases h with h | h <;> have := n25_aG_supp h <;> exact ⟨by omega, by omega⟩

/-- `[N; j](1 − q^j) = [N; j−1](1 − q^{N+1−j})`. -/
lemma n74_j_rel (q : F) (N : ℕ) (j : ℤ) :
    n25_aG q N j * (1 - q ^ j) = n25_aG q N (j - 1) * (1 - q ^ ((N : ℤ) + 1 - j)) := by
  have h1 := n25_aG_one q N j
  have h2 := n25_aG_two q N j
  linear_combination h2 - h1

/-- The symmetry `D(N, N + 1 − c) = −D(N, c)`. -/
lemma n74_j_D_symm (q : F) (N : ℕ) (c : ℤ) :
    n74_j_D q N ((N : ℤ) + 1 - c) = -n74_j_D q N c := by
  rw [n74_j_D, n74_j_D, ← finsum_neg_distrib, ← n25_a_finsum_neg (fun m ↦ -n74_j_t q N c m)]
  refine finsum_congr fun m ↦ ?_
  have h1 : n25_aG q N ((N : ℤ) + 1 - c - 3 * m) = n25_aG q N (c - 3 * -m - 1) := by
    rw [← n25_aG_symm]; congr 1; ring
  have h2 : n25_aG q N ((N : ℤ) + 1 - c - 3 * m - 1) = n25_aG q N (c - 3 * -m) := by
    rw [← n25_aG_symm]; congr 1; ring
  have he : 6 * m ^ 2 + 2 * ((N : ℤ) - 2 * ((N : ℤ) + 1 - c) + 1) * m =
      6 * (-m) ^ 2 + 2 * ((N : ℤ) - 2 * c + 1) * (-m) := by ring
  rw [n74_j_t, n74_j_t, h1, h2, he]
  ring

/-- `K(m) = −q^{6m²+2(N+2−2c)m+3m+N+2−c}[N; c − 2 − 3m]`. -/
def n74_j_K (q : F) (N : ℕ) (c m : ℤ) : F :=
  -(q ^ (6 * m ^ 2 + 2 * ((N : ℤ) + 2 - 2 * c) * m + (3 * m + N + 2 - c)) *
    n25_aG q N (c - 2 - 3 * m))

lemma n74_j_zp {q : F} (_hq : q ≠ 0) (m : ℤ) (k : ℕ) : q ^ (m * k) = (q ^ m) ^ k := by
  rw [zpow_mul, zpow_natCast]

/-- The rational identity behind `n74_j_term`. -/
lemma n74_j_alg {b1 b0 bm1 bm2 x n C q : F} (hx : x ≠ 0) (hn : n ≠ 0) (hC : C ≠ 0) (hq : q ≠ 0)
    (Wt : F) (r1 : b1 * (1 - C * q / x ^ 3) = b0 * (1 - n * x ^ 3 / C))
    (r2 : b0 * (1 - C / x ^ 3) = bm1 * (1 - n * q * x ^ 3 / C))
    (r3 : bm1 * (1 - C / (x ^ 3 * q)) = bm2 * (1 - n * q ^ 2 * x ^ 3 / C)) :
    Wt * (b0 + n * q * x ^ 3 / C * bm1 - (bm2 + C / (x ^ 3 * q) * bm1)) +
        C ^ 2 / n * (Wt / x ^ 6 * (b1 - b0)) =
      -(Wt * (x ^ 3 * n * q ^ 2 / C) * bm2) - -(Wt * (q * C ^ 3 / (x ^ 9 * n)) * b1) := by
  have key : Wt * (b0 + n * q * x ^ 3 / C * bm1 - (bm2 + C / (x ^ 3 * q) * bm1)) +
        C ^ 2 / n * (Wt / x ^ 6 * (b1 - b0)) -
      (-(Wt * (x ^ 3 * n * q ^ 2 / C) * bm2) - -(Wt * (q * C ^ 3 / (x ^ 9 * n)) * b1)) =
      Wt * (C ^ 2 / (n * x ^ 6) * (b1 * (1 - C * q / x ^ 3) - b0 * (1 - n * x ^ 3 / C)) +
        (b0 * (1 - C / x ^ 3) - bm1 * (1 - n * q * x ^ 3 / C)) +
        (bm1 * (1 - C / (x ^ 3 * q)) - bm2 * (1 - n * q ^ 2 * x ^ 3 / C))) := by
    field_simp
    ring
  rw [sub_eq_zero.2 r1, sub_eq_zero.2 r2, sub_eq_zero.2 r3] at key
  linear_combination key

/-- The telescoping step: `t_{N+1,c}(m) + q^{2c−N} t_{N,c+1}(m) = K(m) − K(m−1)`. -/
lemma n74_j_term {q : F} (hq : q ≠ 0) (N : ℕ) (c m : ℤ) :
    n74_j_t q (N + 1) c m + q ^ (2 * c - N) * n74_j_t q N (c + 1) m =
      n74_j_K q N c m - n74_j_K q N c (m - 1) := by
  have hx0 : q ^ m ≠ 0 := zpow_ne_zero _ hq
  have hn0 : q ^ (N : ℤ) ≠ 0 := zpow_ne_zero _ hq
  have hC0 : q ^ c ≠ 0 := zpow_ne_zero _ hq
  have hq1 : q ^ (1 : ℤ) ≠ 0 := zpow_ne_zero _ hq
  -- the exponents
  have e1 : q ^ (6 * m ^ 2 + 2 * (((N + 1 : ℕ) : ℤ) - 2 * c + 1) * m) =
      q ^ (6 * m ^ 2 + 2 * ((N : ℤ) + 2 - 2 * c) * m) := by
    congr 1; push_cast; ring
  have e2 : q ^ (6 * m ^ 2 + 2 * ((N : ℤ) - 2 * (c + 1) + 1) * m) =
      q ^ (6 * m ^ 2 + 2 * ((N : ℤ) + 2 - 2 * c) * m) / (q ^ m) ^ 6 := by
    simp only [div_eq_mul_inv, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add₀ hq]
    congr 1; push_cast; ring
  have e3 : q ^ ((N : ℤ) + 1 - (c - 3 * m)) = q ^ (N : ℤ) * q ^ (1 : ℤ) * (q ^ m) ^ 3 / q ^ c := by
    simp only [div_eq_mul_inv, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add₀ hq]
    congr 1; push_cast; ring
  have e4 : q ^ (c - 3 * m - 1) = q ^ c / ((q ^ m) ^ 3 * q ^ (1 : ℤ)) := by
    simp only [div_eq_mul_inv, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add₀ hq]
    congr 1; push_cast; ring
  have e5 : q ^ (2 * c - N) = (q ^ c) ^ 2 / q ^ (N : ℤ) := by
    simp only [div_eq_mul_inv, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add₀ hq]
    congr 1; push_cast; ring
  have e6 : q ^ (6 * m ^ 2 + 2 * ((N : ℤ) + 2 - 2 * c) * m + (3 * m + N + 2 - c)) =
      q ^ (6 * m ^ 2 + 2 * ((N : ℤ) + 2 - 2 * c) * m) *
        ((q ^ m) ^ 3 * q ^ (N : ℤ) * (q ^ (1 : ℤ)) ^ 2 / q ^ c) := by
    simp only [div_eq_mul_inv, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add₀ hq]
    congr 1; push_cast; ring
  have e7 : q ^ (6 * (m - 1) ^ 2 + 2 * ((N : ℤ) + 2 - 2 * c) * (m - 1) +
      (3 * (m - 1) + N + 2 - c)) = q ^ (6 * m ^ 2 + 2 * ((N : ℤ) + 2 - 2 * c) * m) *
        (q ^ (1 : ℤ) * (q ^ c) ^ 3 / ((q ^ m) ^ 9 * q ^ (N : ℤ))) := by
    simp only [div_eq_mul_inv, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add₀ hq]
    congr 1; push_cast; ring
  -- the three relations
  have r1 := n74_j_rel q N (c + 1 - 3 * m)
  have r2 := n74_j_rel q N (c - 3 * m)
  have r3 := n74_j_rel q N (c - 3 * m - 1)
  have f1 : q ^ (c + 1 - 3 * m) = q ^ c * q ^ (1 : ℤ) / (q ^ m) ^ 3 := by
    simp only [div_eq_mul_inv, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add₀ hq]
    congr 1; push_cast; ring
  have f2 : q ^ ((N : ℤ) + 1 - (c + 1 - 3 * m)) = q ^ (N : ℤ) * (q ^ m) ^ 3 / q ^ c := by
    simp only [div_eq_mul_inv, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add₀ hq]
    congr 1; push_cast; ring
  have f3 : q ^ (c - 3 * m) = q ^ c / (q ^ m) ^ 3 := by
    simp only [div_eq_mul_inv, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add₀ hq]
    congr 1; push_cast; ring
  have f4 : q ^ ((N : ℤ) + 1 - (c - 3 * m - 1)) =
      q ^ (N : ℤ) * (q ^ (1 : ℤ)) ^ 2 * (q ^ m) ^ 3 / q ^ c := by
    simp only [div_eq_mul_inv, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add₀ hq]
    congr 1; push_cast; ring
  rw [f1, f2, show c + 1 - 3 * m - 1 = c - 3 * m by ring] at r1
  rw [f3, e3] at r2
  rw [e4, f4, show c - 3 * m - 1 - 1 = c - 2 - 3 * m by ring] at r3
  -- unfold the terms
  have g1 := n25_aG_one q N (c - 3 * m)
  have g2 := n25_aG_two q N (c - 3 * m - 1)
  rw [e3] at g1
  rw [e4, show c - 3 * m - 1 - 1 = c - 2 - 3 * m by ring] at g2
  simp only [n74_j_t, n74_j_K, e1, e2, e5, e6, e7, g1, g2,
    show c + 1 - 3 * m - 1 = c - 3 * m by ring, show c - 2 - 3 * (m - 1) = c + 1 - 3 * m by ring]
  linear_combination n74_j_alg hx0 hn0 hC0 hq1
    (q ^ (6 * m ^ 2 + 2 * ((N : ℤ) + 2 - 2 * c) * m)) r1 r2 r3

lemma n74_j_K_fin (q : F) (N : ℕ) (c : ℤ) : (Function.support (n74_j_K q N c)).Finite := by
  refine (Set.finite_Icc ((c - N - 2) / 3 - 1) (c / 3 + 1)).subset fun m hm ↦ ?_
  have h : n25_aG q N (c - 2 - 3 * m) ≠ 0 := fun h ↦ hm (by simp [n74_j_K, h])
  have := n25_aG_supp h
  exact ⟨by omega, by omega⟩

/-- The recurrence `D(N+1, c) = −q^{2c−N} D(N, c+1)`. -/
lemma n74_j_D_rec {q : F} (hq : q ≠ 0) (N : ℕ) (c : ℤ) :
    n74_j_D q (N + 1) c = -(q ^ (2 * c - N) * n74_j_D q N (c + 1)) := by
  have hK := n74_j_K_fin q N c
  have hK1 : (Function.support fun m ↦ n74_j_K q N c (m - 1)).Finite := by
    simpa [sub_eq_add_neg] using N25.n25_a_fin_shift hK 1 (-1)
  have h0 : ∑ᶠ m, (n74_j_K q N c m - n74_j_K q N c (m - 1)) = 0 := by
    rw [finsum_sub_distrib hK hK1, sub_eq_zero]
    exact (n25_a_finsum_shift (n74_j_K q N c) (-1)).symm
  have h1 : ∑ᶠ m, (n74_j_t q (N + 1) c m + q ^ (2 * c - N) * n74_j_t q N (c + 1) m) =
      n74_j_D q (N + 1) c + q ^ (2 * c - N) * n74_j_D q N (c + 1) := by
    rw [finsum_add_distrib (n74_j_t_fin q _ c)
      ((n74_j_t_fin q N (c + 1)).subset (Function.support_mul_subset_right _ _)), n74_j_D,
      n74_j_D, mul_finsum]
  rw [finsum_congr (n74_j_term hq N c), h0] at h1
  linear_combination -h1

lemma n74_j_D_zero (q : F) : n74_j_D q 0 0 = 1 := by
  rw [n74_j_D, finsum_eq_single _ 0 fun m hm ↦ ?_]
  · simp [n74_j_t, n25_aG]
  · have h1 : n25_aG q 0 (0 - 3 * m) = 0 := by
      rcases lt_or_gt_of_ne hm with h | h
      · exact n25_aG_gt _ 0 (by push_cast; omega)
      · exact n25_aG_neg _ 0 (by omega)
    have h2 : n25_aG q 0 (0 - 3 * m - 1) = 0 := by
      rcases lt_or_gt_of_ne hm with h | h
      · exact n25_aG_gt _ 0 (by push_cast; omega)
      · exact n25_aG_neg _ 0 (by omega)
    rw [n74_j_t, h1, h2, sub_zero, mul_zero]

/-- `D(2n, n) = qⁿ` and `D(2n+1, n) = qⁿ`. -/
theorem n74_j_D_main {q : F} (hq : q ≠ 0) (n : ℕ) :
    n74_j_D q (2 * n) n = q ^ n ∧ n74_j_D q (2 * n + 1) n = q ^ n := by
  have hodd : ∀ k : ℕ, n74_j_D q (2 * k + 1) k = n74_j_D q (2 * k) k := fun k ↦ by
    rw [n74_j_D_rec hq, show 2 * (k : ℤ) - ((2 * k : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero,
      one_mul, show (k : ℤ) + 1 = ((2 * k : ℕ) : ℤ) + 1 - k by push_cast; ring, n74_j_D_symm]
    ring
  induction n with
  | zero => exact ⟨by simpa using n74_j_D_zero q, by rw [hodd]; simpa using n74_j_D_zero q⟩
  | succ n ih =>
    have h : n74_j_D q (2 * (n + 1)) ((n + 1 : ℕ) : ℤ) = q ^ (n + 1) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, n74_j_D_rec hq,
        show 2 * ((n + 1 : ℕ) : ℤ) - ((2 * n + 1 : ℕ) : ℤ) = 1 by push_cast; ring, zpow_one,
        show ((n + 1 : ℕ) : ℤ) + 1 = ((2 * n + 1 : ℕ) : ℤ) + 1 - n by push_cast; ring,
        n74_j_D_symm, ih.2, pow_succ]
      ring
    exact ⟨h, by rw [hodd, h]⟩

end MockTheta.N74
