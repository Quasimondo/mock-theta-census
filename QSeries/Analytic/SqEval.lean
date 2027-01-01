module

public import QSeries.Analytic.FormalToAnalytic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# Evaluating a power series in `s` as a series in `Q = s²`

Formal `q`-series are often written in the variable `s = Q^{1/2}` although only even powers of
`s` occur. For `f ∈ 𝕜⟦s⟧`, `SqEv f Q v` says: the odd coefficients of `f` vanish and
`Σ_k [s^{2k}]f · Q^k = v` (a `HasSum`), so `v` is the value at `Q` of `f` read as a series in
`Q = s²`; no square root of `Q` is chosen. The predicate is compatible with sums, differences,
scalars and the multiplication by `s^{2j}` (`SqEv.add`, `SqEv.sub`, `SqEv.C_mul`,
`SqEv.X_pow_mul`), holds for polynomials in `s²` (`SqEv.eval₂`), has unique values
(`SqEv.unique`), and gives the evaluation at any `s` with `s² = Q` (`SqEv.hasSum_sq`).

Here `𝕜` is any commutative topological ring (Hausdorff for the uniqueness).
-/

@[expose] public section

namespace QSeries.Analytic

open PowerSeries

variable {𝕜 : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]

/-- `f ∈ 𝕜⟦s⟧` has only even powers of `s`, and as a series in `Q = s²` its sum at `Q` is `v`:
`Σ_k [s^{2k}]f · Q^k = v`. -/
def SqEv (f : 𝕜⟦X⟧) (Q v : 𝕜) : Prop :=
  (∀ m, ¬ Even m → coeff m f = 0) ∧ HasSum (fun k : ℕ ↦ coeff (2 * k) f * Q ^ k) v

namespace SqEv

variable {f g : 𝕜⟦X⟧} {Q v w : 𝕜}

/-- The value is the sum of the series in `Q`. -/
theorem tsum_eq [T2Space 𝕜] (h : SqEv f Q v) : ∑' k : ℕ, coeff (2 * k) f * Q ^ k = v :=
  h.2.tsum_eq

/-- The value is unique. -/
theorem unique [T2Space 𝕜] (h : SqEv f Q v) (h' : SqEv f Q w) : v = w := h.2.unique h'.2

theorem congr (h : SqEv f Q v) (hv : v = w) : SqEv f Q w := hv ▸ h

theorem of_eq (h : SqEv f Q v) (hf : f = g) : SqEv g Q v := hf ▸ h

/-- Evaluation at a square root `s` of `Q`: `Σ_m [s^m]f · s^m = v`. -/
theorem hasSum_sq {s : 𝕜} (h : SqEv f (s ^ 2) v) : HasSum (fun m : ℕ ↦ coeff m f * s ^ m) v :=
  hasSum_of_comp_two_mul h.2 (fun k ↦ by rw [pow_mul]) fun m hm ↦ by rw [h.1 m hm, zero_mul]

/-- The constant `c`. -/
theorem C (c Q : 𝕜) : SqEv (PowerSeries.C c : 𝕜⟦X⟧) Q c := by
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · have h0 : m ≠ 0 := by rintro rfl; exact hm ⟨0, rfl⟩
    simp only [coeff_C, h0, ↓reduceIte]
  · convert hasSum_ite_eq (0 : ℕ) c using 2 with k
    rcases k with _ | k
    · simp
    · simp only [coeff_C, show 2 * (k + 1) ≠ 0 by omega, show k + 1 ≠ 0 by omega, ↓reduceIte,
        zero_mul]

theorem zero (Q : 𝕜) : SqEv (0 : 𝕜⟦X⟧) Q 0 := by simpa using C (0 : 𝕜) Q

theorem one (Q : 𝕜) : SqEv (1 : 𝕜⟦X⟧) Q 1 := by simpa using C (1 : 𝕜) Q

variable [IsTopologicalRing 𝕜]

theorem add (hf : SqEv f Q v) (hg : SqEv g Q w) : SqEv (f + g) Q (v + w) := by
  refine ⟨fun m hm ↦ by rw [map_add, hf.1 m hm, hg.1 m hm, add_zero], ?_⟩
  simpa only [map_add, add_mul] using hf.2.add hg.2

/-- Multiplication by a scalar. -/
theorem C_mul (c : 𝕜) (hf : SqEv f Q v) : SqEv (PowerSeries.C c * f) Q (c * v) := by
  refine ⟨fun m hm ↦ by rw [coeff_C_mul, hf.1 m hm, mul_zero], ?_⟩
  simpa only [coeff_C_mul, mul_assoc] using hf.2.mul_left c

theorem neg (hf : SqEv f Q v) : SqEv (-f) Q (-v) := by
  have h := C_mul (-1) hf
  rwa [map_neg, map_one, neg_one_mul, neg_one_mul] at h

theorem sub (hf : SqEv f Q v) (hg : SqEv g Q w) : SqEv (f - g) Q (v - w) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Multiplication by `s^{2j} = Q^j`. -/
theorem X_pow_mul (j : ℕ) (hf : SqEv f Q v) : SqEv (X ^ (2 * j) * f) Q (Q ^ j * v) := by
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · rw [coeff_X_pow_mul']
    split_ifs with h
    · exact hf.1 _ fun ⟨r, hr⟩ ↦ hm ⟨r + j, by omega⟩
    · rfl
  · rw [← (add_left_injective j).hasSum_iff fun k hk ↦ ?_]
    · convert hf.2.mul_left (Q ^ j) using 2 with k
      simp only [Function.comp_apply]
      simp only [coeff_X_pow_mul', show 2 * j ≤ 2 * (k + j) by omega, ↓reduceIte,
        show 2 * (k + j) - 2 * j = 2 * k by omega, pow_add]
      ring
    · have h : ¬ 2 * j ≤ 2 * k := fun h ↦ hk ⟨k - j, by simp only; omega⟩
      simp only [coeff_X_pow_mul', h, ↓reduceIte, zero_mul]

/-- A polynomial `p` in `s²`: its value at `Q` is `p(Q)`. The coefficients are taken along a ring
homomorphism `φ` (e.g. `ℤ → ℂ`). -/
theorem eval₂ {S : Type*} [CommRing S] (φ : S →+* 𝕜) (p : Polynomial S) (Q : 𝕜) :
    SqEv (p.eval₂ ((PowerSeries.C : 𝕜 →+* 𝕜⟦X⟧).comp φ) (X ^ 2)) Q (p.eval₂ φ Q) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, Polynomial.eval₂_add]; exact hp.add hq
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, ← pow_mul, RingHom.comp_apply]
    have h := (C (φ a) Q).X_pow_mul n
    rwa [mul_comm, mul_comm (Q ^ n)] at h

end SqEv

end QSeries.Analytic
