module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic

/-!
# From formal power series identities to analytic ones

A formal power series is often known only as a coefficientwise sum `f = Σ_i p_i` of polynomials
(e.g. a `q`-series `Σ_n (q; q)_n q^{n+1} h_n(q)` in `ℤ⟦q⟧`), while its analytic value at a point
`Q` is the sum `Σ_i p_i(Q)` of the values of the terms. This file shows that the two agree, and
that the power series converges absolutely at `Q`, as soon as the double family
`(i, k) ↦ ‖[X^k] p_i‖ ‖Q‖^k` is summable:

* `hasSum_coeff_mul_pow`: for `p : ι → 𝕜[X]` and `f : 𝕜⟦X⟧` with
  `[X^k] f = Σ_i [X^k] p_i` for every `k`,
  `Σ_k ([X^k] f) Q^k = Σ_i p_i(Q)`, both sums converging, the first absolutely;
* `hasSum_coeff_mul_pow_int`: the same for `p : ι → ℤ[X]`, `f : ℤ⟦X⟧`, evaluated in `𝕜`;
* `summable_norm_coeff_mul_pow_of_le`: the summability hypothesis from a majorant
  `‖[X^k] p_i‖ ≤ [X^k] P_i` with `Σ_i P_i(r) < ∞` and `‖Q‖ ≤ r`;
* `hasSum_of_comp_two_mul`: a sum supported on the even integers, for the substitution
  `q = s²`.

Here `𝕜` is any complete normed field (e.g. `ℂ`).

Source: `MockTheta/BlrRadialBridge.lean`, `BlrRadialThm275.lean` (the step from the formal cone
sums of the BLR `k = 1` paper to their values for `|Q| < 1`), stated generally.
-/

@[expose] public section

namespace QSeries.Analytic

open Finset Polynomial

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {ι : Type*}

/-- **Formal to analytic.** If `[X^k] f = Σ_i [X^k] p_i` for every `k` and the double family
`(i, k) ↦ ‖[X^k] p_i‖ ‖Q‖^k` is summable, then `Σ_k ([X^k] f) Q^k` converges absolutely,
`Σ_i p_i(Q)` converges, and the two sums are equal. -/
theorem hasSum_coeff_mul_pow {p : ι → 𝕜[X]} {f : PowerSeries 𝕜}
    (hf : ∀ k, HasSum (fun i ↦ (p i).coeff k) (PowerSeries.coeff k f)) {Q : 𝕜}
    (hs : Summable fun x : ι × ℕ ↦ ‖(p x.1).coeff x.2‖ * ‖Q‖ ^ x.2) :
    HasSum (fun k ↦ PowerSeries.coeff k f * Q ^ k) (∑' i, (p i).eval Q) ∧
      HasSum (fun i ↦ (p i).eval Q) (∑' i, (p i).eval Q) ∧
      Summable fun k ↦ ‖PowerSeries.coeff k f * Q ^ k‖ := by
  set F : ι × ℕ → 𝕜 := fun x ↦ (p x.1).coeff x.2 * Q ^ x.2 with hF
  have hnF : ∀ x, ‖F x‖ = ‖(p x.1).coeff x.2‖ * ‖Q‖ ^ x.2 := fun x ↦ by
    simp only [hF, norm_mul, norm_pow]
  have hFn : Summable fun x ↦ ‖F x‖ := hs.congr fun x ↦ (hnF x).symm
  have hFs : Summable F := hFn.of_norm
  have hrow : ∀ i, HasSum (fun k ↦ F (i, k)) ((p i).eval Q) := fun i ↦ by
    rw [eval_eq_sum_range]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      simp only [hF, mem_range, not_lt] at hk ⊢
      rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hcol : ∀ k, HasSum (fun i ↦ F (i, k)) (PowerSeries.coeff k f * Q ^ k) :=
    fun k ↦ (hf k).mul_right (Q ^ k)
  have h1 := hFs.hasSum.prod_fiberwise hrow
  have h2 := ((Equiv.prodComm ℕ ι).hasSum_iff.mpr hFs.hasSum).prod_fiberwise hcol
  rw [← h1.tsum_eq] at h2
  refine ⟨h2, h1.summable.hasSum, ?_⟩
  -- absolute convergence: `‖[X^k] f · Q^k‖ ≤ Σ_i ‖F (i, k)‖`
  have hFn' : Summable fun x : ℕ × ι ↦ ‖F (x.2, x.1)‖ :=
    (Equiv.prodComm ℕ ι).summable_iff.mpr hFn
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hFn'.prod
  rw [← (hcol k).tsum_eq]
  exact norm_tsum_le_tsum_norm (hFn'.prod_factor k)

/-- `hasSum_coeff_mul_pow` for integer polynomials and power series, evaluated in `𝕜`. -/
theorem hasSum_coeff_mul_pow_int {p : ι → ℤ[X]} {f : PowerSeries ℤ}
    (hf : ∀ k, HasSum (fun i ↦ (p i).coeff k) (PowerSeries.coeff k f)) {Q : 𝕜}
    (hs : Summable fun x : ι × ℕ ↦ ‖(((p x.1).coeff x.2 : ℤ) : 𝕜)‖ * ‖Q‖ ^ x.2) :
    HasSum (fun k ↦ ((PowerSeries.coeff k f : ℤ) : 𝕜) * Q ^ k)
        (∑' i, (p i).eval₂ (Int.castRingHom 𝕜) Q) ∧
      HasSum (fun i ↦ (p i).eval₂ (Int.castRingHom 𝕜) Q)
        (∑' i, (p i).eval₂ (Int.castRingHom 𝕜) Q) ∧
      Summable fun k ↦ ‖((PowerSeries.coeff k f : ℤ) : 𝕜) * Q ^ k‖ := by
  have hf' : ∀ k, HasSum (fun i ↦ ((p i).map (Int.castRingHom 𝕜)).coeff k)
      (PowerSeries.coeff k (PowerSeries.map (Int.castRingHom 𝕜) f)) := fun k ↦ by
    simp only [coeff_map, PowerSeries.coeff_map]
    exact (hf k).map (Int.castAddHom 𝕜) continuous_of_discreteTopology
  have h := hasSum_coeff_mul_pow hf' (Q := Q) (by simpa only [coeff_map, eq_intCast] using hs)
  simp only [PowerSeries.coeff_map, eval_map] at h
  exact h

omit [CompleteSpace 𝕜] in
/-- **Majorants.** If `‖[X^k] p_i‖ ≤ [X^k] P_i` for real polynomials `P_i`, `Σ_i P_i(r)`
converges and `‖Q‖ ≤ r`, then `(i, k) ↦ ‖[X^k] p_i‖ ‖Q‖^k` is summable. -/
theorem summable_norm_coeff_mul_pow_of_le {p : ι → 𝕜[X]} {P : ι → ℝ[X]}
    (hP : ∀ i k, ‖(p i).coeff k‖ ≤ (P i).coeff k) {r : ℝ}
    (hPs : Summable fun i ↦ (P i).eval r) {Q : 𝕜} (hQ : ‖Q‖ ≤ r) :
    Summable fun x : ι × ℕ ↦ ‖(p x.1).coeff x.2‖ * ‖Q‖ ^ x.2 := by
  have hP0 : ∀ i k, 0 ≤ (P i).coeff k := fun i k ↦ (norm_nonneg _).trans (hP i k)
  have hfin : ∀ i, ∀ k ∉ range ((P i).natDegree + 1), ‖(p i).coeff k‖ * ‖Q‖ ^ k = 0 :=
    fun i k hk ↦ by
      have h := hP i k
      rw [show (P i).coeff k = 0 from coeff_eq_zero_of_natDegree_lt (by simp at hk; omega)] at h
      rw [norm_le_zero_iff.mp h, norm_zero, zero_mul]
  rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
  refine ⟨fun i ↦ summable_of_ne_finset_zero (hfin i), ?_⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun i ↦ ?_) hPs
  rw [tsum_eq_sum (hfin i), eval_eq_sum_range]
  refine sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul (hP i k) (pow_le_pow_left₀ (norm_nonneg _) hQ k) (by positivity) (hP0 i k)

/-- A sum supported on the even numbers: if `f (2k) = g k` and `f` vanishes at odd numbers, then
`f` and `g` have the same sum. (Used to evaluate a series in `s` with `Q = s²`.) -/
theorem hasSum_of_comp_two_mul {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f g : ℕ → α} {a : α} (h : HasSum g a) (he : ∀ k, f (2 * k) = g k)
    (ho : ∀ m, ¬ Even m → f m = 0) : HasSum f a := by
  rw [← (mul_right_injective₀ (two_ne_zero (α := ℕ))).hasSum_iff fun m hm ↦ ho m fun ⟨r, hr⟩ ↦
    hm ⟨r, by simp only; omega⟩]
  exact h.congr_fun fun k ↦ he k

end QSeries.Analytic
