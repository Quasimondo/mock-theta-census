module

public import MockTheta.N25GTheta
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.JacobiTripleProduct.Basic
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import RogersRamanujan.RingTheory.PowerSeries.DiscreteTopology

/-!
# v235 Lemma P311 (a): the products `(q; q)_∞`, `J_{a,b}(q)` in `ℤ⟦X⟧` (helpers)

Infinite products as integer power series: the coefficient of `q^m` is that of the finite product
of the factors with index `< m` (the later factors are `≡ 1 mod q^{m+1}`):

* `n25_gEuler = (q; q)_∞ = ∏_{i≥1} (1 − q^i)` (`n25_gEuler_stable`: the coefficient of `q^m` in
  `∏_{i=1}^{N} (1 − q^i)` for every `N ≥ m`);
* `n25_gJ b a = J_{a,b}(q) = (q^a; q^b)_∞ (q^{b−a}; q^b)_∞ (q^b; q^b)_∞
  = ∏_{i≥0} (1 − q^{bi+a})(1 − q^{bi+b−a})(1 − q^{bi+b})` (`n25_gfac b a i` is the `i`-th factor;
  `n25_gJ_stable`).

By Jacobi's triple product in `ℤ⟦X⟧` (`jacobi_triple_product_hasSum'` of RogersRamanujan) they
are the theta series of `MockTheta/N25GTheta.lean`:

* `n25_gJ_eq`: `J_{a,b}(q) = Σ_{k∈ℤ} (−1)^k q^{b·k(k−1)/2 + a·k}` for `0 < a < b`;
* `n25_gEuler_eq`: `(q; q)_∞ = Σ_{k∈ℤ} (−1)^k q^{k(3k−1)/2}` (Euler's pentagonal number theorem).
-/

@[expose] public section

open Finset PowerSeries Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.N25

/-! ## Definitions -/

/-- The `i`-th factor `(1 − q^{bi+a})(1 − q^{bi+b−a})(1 − q^{bi+b})` of `J_{a,b}(q)`. -/
noncomputable def n25_gfac (b a i : ℕ) : ℤ⟦X⟧ :=
  (1 - X ^ (b * i + a)) * (1 - X ^ (b * i + (b - a))) * (1 - X ^ (b * i + b))

/-- `J_{a,b}(q) = (q^a; q^b)_∞ (q^{b−a}; q^b)_∞ (q^b; q^b)_∞` for `0 < a < b`. -/
noncomputable def n25_gJ (b a : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
  coeff m (∏ i ∈ range m, n25_gfac b a i)

/-- `(q; q)_∞ = ∏_{i≥1} (1 − q^i)`. -/
noncomputable def n25_gEuler : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
  coeff m (∏ i ∈ range m, (1 - (X : ℤ⟦X⟧) ^ (i + 1)))

/-! ## The later factors do not change the coefficient -/

lemma n25_gcoeff_mul_one_sub (P : ℤ⟦X⟧) {d e : ℕ} (h : d < e) :
    coeff d (P * (1 - X ^ e)) = coeff d P := by
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', ite_eq_right (by omega), sub_zero]

/-- The coefficient of `q^m` in `∏_{i<N} (1 − q^{i+1})` is that of `(q; q)_∞` for `N ≥ m`. -/
lemma n25_gEuler_stable {m N : ℕ} (h : m ≤ N) :
    coeff m (∏ i ∈ range N, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) = coeff m n25_gEuler := by
  rw [n25_gEuler, coeff_mk]
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hN ih => rw [prod_range_succ, n25_gcoeff_mul_one_sub _ (by omega), ih]

/-- The coefficient of `q^m` in the product of the first `N` factors is that of `J_{a,b}(q)` for
`N ≥ m`. -/
lemma n25_gJ_stable {b a : ℕ} (ha : 0 < a) (hab : a < b) {m N : ℕ} (h : m ≤ N) :
    coeff m (∏ i ∈ range N, n25_gfac b a i) = coeff m (n25_gJ b a) := by
  rw [n25_gJ, coeff_mk]
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    have hN' : N ≤ b * N := Nat.le_mul_of_pos_left N (by omega)
    rw [prod_range_succ, n25_gfac, ← mul_assoc, ← mul_assoc,
      n25_gcoeff_mul_one_sub _ (by omega), n25_gcoeff_mul_one_sub _ (by omega),
      n25_gcoeff_mul_one_sub _ (by omega), ih]

/-! ## Jacobi's triple product -/

lemma n25_gθ_term_coeff {b a : ℕ} (ha : 0 < a) (hab : a < b) (n : ℕ) (k : ℤ) :
    coeff n (C ((-1) ^ k.natAbs) * X ^ (n25_ge b a k).toNat) =
      if n25_ge b a k = n then (-1) ^ k.natAbs else 0 := by
  have h0 := (abs_nonneg k).trans (n25_ge_abs ha hab k)
  rw [coeff_C_mul, coeff_X_pow]
  by_cases hn : n25_ge b a k = n
  · rw [ite_eq_left hn, ite_eq_left (by omega), mul_one]
  · rw [ite_eq_right hn, ite_eq_right (by omega), mul_zero]

/-- **Jacobi's triple product in `ℤ⟦X⟧`**:
`(q^a; q^b)_∞ (q^{b−a}; q^b)_∞ (q^b; q^b)_∞ = Σ_{k∈ℤ} (−1)^k q^{b·k(k−1)/2 + a·k}`. -/
theorem n25_gJ_eq {b a : ℕ} (ha : 0 < a) (hab : a < b) : n25_gJ b a = n25_gθ b a := by
  have hX : IsTopologicallyNilpotent ((X : ℤ⟦X⟧) ^ b) :=
    (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow b).2 (by omega)
  have hmul : (X : ℤ⟦X⟧) ^ a * X ^ (b - a) = X ^ b := by
    rw [← pow_add]
    congr 1
    omega
  have hS := jacobi_triple_product_hasSum' hX hmul
  have hT := ((tendsto_qPochhammer_qPochhammerInf (a := (X : ℤ⟦X⟧) ^ b) hX).mul
    (tendsto_qPochhammer_qPochhammerInf (a := (X : ℤ⟦X⟧) ^ a) hX)).mul
    (tendsto_qPochhammer_qPochhammerInf (a := (X : ℤ⟦X⟧) ^ (b - a)) hX)
  ext d
  -- the theta side
  have hterm : ∀ k : ℤ, abPow (-(X : ℤ⟦X⟧) ^ a) (-X ^ (b - a)) k *
      (X ^ b) ^ k.natAbs.choose 2 = C ((-1) ^ k.natAbs) * X ^ (n25_ge b a k).toNat := fun k ↦ by
    obtain ⟨r, rfl | rfl⟩ := k.eq_nat_or_neg
    · rw [abPow_nat, Int.natAbs_natCast, n25_ge_nat, map_pow, map_neg, map_one]
      ring
    · rw [abPow_neg_nat, Int.natAbs_neg, Int.natAbs_natCast, n25_ge_neg hab.le, map_pow,
        map_neg, map_one]
      ring
  have h1 : coeff d ((X ^ b; X ^ b)_∞ * (X ^ a; X ^ b)_∞ * (X ^ (b - a); X ^ b)_∞) =
      coeff d (n25_gθ b a) := by
    rw [HasSum, PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const] at hS
    have hd := hS d
    rw [SummationFilter.unconditional_filter, eventually_atTop] at hd
    obtain ⟨s, hs⟩ := hd
    rw [← hs (s ∪ Icc (-(d : ℤ)) d) subset_union_left, map_sum, n25_gθ, coeff_mk]
    simp only [hterm, n25_gθ_term_coeff ha hab]
    refine (sum_subset subset_union_right fun k _ hk ↦ ite_eq_right fun h ↦ hk ?_).symm
    rw [mem_Icc]
    exact abs_le.1 ((n25_ge_abs ha hab k).trans h.le)
  -- the product side
  have hfac : ∀ N : ℕ, (X ^ b; X ^ b)_N * (X ^ a; X ^ b)_N * (X ^ (b - a); X ^ b)_N =
      ∏ i ∈ range N, n25_gfac b a i := fun N ↦ by
    rw [qPochhammer, qPochhammer, qPochhammer, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [n25_gfac, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    ring_nf
  have h2 : coeff d ((X ^ b; X ^ b)_∞ * (X ^ a; X ^ b)_∞ * (X ^ (b - a); X ^ b)_∞) =
      coeff d (n25_gJ b a) := by
    rw [PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const] at hT
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hT d)
    rw [← hN (max N d) (le_max_left N d), hfac, n25_gJ_stable ha hab (le_max_right N d)]
  rw [← h2, h1]

/-- **Euler's pentagonal number theorem in `ℤ⟦X⟧`**:
`(q; q)_∞ = Σ_{k∈ℤ} (−1)^k q^{k(3k−1)/2}`. -/
theorem n25_gEuler_eq : n25_gEuler = n25_gθ 3 1 := by
  rw [← n25_gJ_eq one_pos (by norm_num)]
  ext m
  have h3 : ∀ N : ℕ, ∏ i ∈ range (3 * N), (1 - (X : ℤ⟦X⟧) ^ (i + 1)) =
      ∏ i ∈ range N, n25_gfac 3 1 i := fun N ↦ by
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by ring, prod_range_succ, prod_range_succ,
        prod_range_succ, ih, prod_range_succ, n25_gfac]
      ring
  rw [← n25_gEuler_stable (show m ≤ 3 * m by omega), h3,
    n25_gJ_stable one_pos (by norm_num) le_rfl]

end MockTheta.N25
