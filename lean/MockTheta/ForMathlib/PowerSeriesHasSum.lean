module

public import Mathlib.RingTheory.PowerSeries.Basic
public import RogersRamanujan.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic

/-!
# Evaluating a power series where its terms tend to zero

For a power series `f` over a topological commutative ring `R` and a point `a : R`, the
statement `HasSum (fun n ↦ coeff n f * a ^ n) s` says that `f` converges at `a` with value `s`.
Mathlib's `PowerSeries.eval₂` evaluates every power series at a topologically nilpotent point;
here `a` is arbitrary and the convergence is a hypothesis, as for restricted power series. In a
nonarchimedean ring this evaluation is compatible with sums and products (the Cauchy product
formula `HasSum.mul_antidiagonal`), so identities of power series can be evaluated at every point
where the series involved converge.

## Main results

* `PowerSeries.hasSum_coeff_mul_pow_mul`: if `f` and `g` converge at `a` to `s` and `t`, then
  `f * g` converges at `a` to `s * t` (nonarchimedean `R`).
* `PowerSeries.hasSum_coeff_mul_pow_add`, `_sub`, `_neg`, `_C`, `_X`, `_C_mul`:
  the other ring operations.
* `PowerSeries.hasSum_coeff_rescale_mul_pow_iff`: `rescale b f` converges at `a` iff `f`
  converges at `b * a`, with the same value.

This file is written to be independent of the rest of the project (a candidate for upstreaming).
-/

@[expose] public section

open Finset Filter Topology

namespace PowerSeries

variable {R : Type*} [CommRing R] [TopologicalSpace R]

theorem hasSum_coeff_mul_pow_add [IsTopologicalAddGroup R] {f g : R⟦X⟧} {a s t : R}
    (hf : HasSum (fun n ↦ coeff n f * a ^ n) s) (hg : HasSum (fun n ↦ coeff n g * a ^ n) t) :
    HasSum (fun n ↦ coeff n (f + g) * a ^ n) (s + t) := by
  simpa [add_mul] using hf.add hg

theorem hasSum_coeff_mul_pow_neg [IsTopologicalAddGroup R] {f : R⟦X⟧} {a s : R}
    (hf : HasSum (fun n ↦ coeff n f * a ^ n) s) :
    HasSum (fun n ↦ coeff n (-f) * a ^ n) (-s) := by
  simpa [neg_mul] using hf.neg

theorem hasSum_coeff_mul_pow_sub [IsTopologicalAddGroup R] {f g : R⟦X⟧} {a s t : R}
    (hf : HasSum (fun n ↦ coeff n f * a ^ n) s) (hg : HasSum (fun n ↦ coeff n g * a ^ n) t) :
    HasSum (fun n ↦ coeff n (f - g) * a ^ n) (s - t) := by
  simpa [sub_mul] using hf.sub hg

theorem hasSum_coeff_mul_pow_C (c a : R) : HasSum (fun n ↦ coeff n (C c) * a ^ n) c := by
  convert hasSum_single (f := fun n ↦ coeff n (C c) * a ^ n) 0 fun n hn ↦ by simp [coeff_C, hn]
  simp

theorem hasSum_coeff_mul_pow_one (a : R) : HasSum (fun n ↦ coeff n (1 : R⟦X⟧) * a ^ n) 1 := by
  simpa using hasSum_coeff_mul_pow_C (1 : R) a

theorem hasSum_coeff_mul_pow_X (a : R) : HasSum (fun n ↦ coeff n (X : R⟦X⟧) * a ^ n) a := by
  convert hasSum_single (f := fun n ↦ coeff n (X : R⟦X⟧) * a ^ n) 1 fun n hn ↦ by
    simp [coeff_X, hn]
  simp

theorem hasSum_coeff_mul_pow_C_mul [IsTopologicalRing R] {f : R⟦X⟧} {a s : R} (c : R)
    (hf : HasSum (fun n ↦ coeff n f * a ^ n) s) :
    HasSum (fun n ↦ coeff n (C c * f) * a ^ n) (c * s) := by
  simpa [coeff_C_mul, mul_assoc] using hf.mul_left c

/-- `rescale b f` converges at `a` exactly when `f` converges at `b * a`, with the same value. -/
theorem hasSum_coeff_rescale_mul_pow_iff {f : R⟦X⟧} {a b s : R} :
    HasSum (fun n ↦ coeff n (rescale b f) * a ^ n) s ↔
      HasSum (fun n ↦ coeff n f * (b * a) ^ n) s := by
  simp only [coeff_rescale, mul_pow]
  exact Eq.to_iff (congrArg (HasSum · s) (funext fun n ↦ by ring))

/-- **Evaluation is multiplicative** in a nonarchimedean ring: if `f` and `g` converge at `a`
to `s` and `t`, then `f * g` converges at `a` to `s * t`. -/
theorem hasSum_coeff_mul_pow_mul [NonarchimedeanRing R] {f g : R⟦X⟧} {a s t : R}
    (hf : HasSum (fun n ↦ coeff n f * a ^ n) s) (hg : HasSum (fun n ↦ coeff n g * a ^ n) t) :
    HasSum (fun n ↦ coeff n (f * g) * a ^ n) (s * t) := by
  convert hf.mul_antidiagonal hg using 2 with n
  rw [coeff_mul, sum_mul]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [mem_antidiagonal] at hx
  rw [← hx, pow_add]
  ring

end PowerSeries
