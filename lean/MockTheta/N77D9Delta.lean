module

public import QSeries.Identities.RootPochSum
public import MockTheta.N6V251A
public import MockTheta.N75ET194
public import MockTheta.R187C
import Mathlib.Tactic

/-!
# v187 Observation M72 at even order: `Σ_{i<M}(−ζ; ζ)_i = −σ(ζ)/2` and `Δ_e` through Cohen's `σ`

At a primitive root `ζ` of even order `N = 2M` the unsigned sum of v187 §4 is a value of Cohen's
`σ(q) = 1 + Σ_{n≥0}(−1)^n q^{n+1}(q; q)_n` (whose terms with `n ≥ N` vanish at `ζ`):

  `Σ_{i<M} (−ζ; ζ)_i = −σ^{(N)}(ζ)/2`        (`n77_d9_sum_eq_neg_sigma`),

from `Σ_{n<N}(x; ζ)_n = Σ_{k<N} ζ^{−k}(ζ; ζ)_{N−1−k}x^k` at `x = −ζ`
(`QSeries.Identities.RootPochSum`). So `Δ_e = −2(−1)^{M+k}(−ζ; ζ)_{M−1}σ(ζ)` (`e = 2k + 1`), and at
`ζ = e(−1/N)`, with Lemma P183 (c), `Δ_e = −2(−1)^{M+k}M^{1/2}e(−(M−1)/8)·σ(e(−1/N))`
(`n77_d9_Delta_sigma`). The size `Σ_{i<M}(−ζ; ζ)_i ≈ N/√2` of the text is thereby the size
`|σ(e(−1/N))| ≈ √2·N` of a quantum modular form; it is not derived here.
-/

@[expose] public section

open Finset Complex
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N6 MockTheta.N75 MockTheta.RK QSeries.Identities.RootPochSum

/-- At a primitive root of order `2M`: `Σ_{i<M} (−ζ; ζ)_i = −σ^{(2M)}(ζ)/2`, with
`σ^{(K)}(q) = 1 + Σ_{n<K}(−1)^n q^{n+1}(q; q)_n` (`N6.n6_sigM`). -/
theorem n77_d9_sum_eq_neg_sigma {ζ : ℂ} {M : ℕ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ∑ i ∈ range M, qPochhammer (-ζ) ζ i = -n6_sigM ζ (2 * M) / 2 := by
  have h := two_sum_neg_poch_eq_neg_sigma hζ hM
  unfold n6_sigM
  linear_combination h / 2

/-- **v187 Observation M72**, `Δ_e` at even order through Cohen's `σ`: at a primitive root `ζ`
of order `N = 2M`, `Σ_{i<M}(−ζ; ζ)_i = −σ(ζ)/2` and `Δ_e = −2(−1)^{M+k}(−ζ; ζ)_{M−1}σ(ζ)`
(`e = 2k + 1`); at `ζ = e(−1/N)`: `Δ_e = −2(−1)^{M+k}M^{1/2}e(−(M−1)/8)σ(ζ)`.

Scope: `Δ_e = N75.n75_e_Delta ζ M k`, `σ(ζ) = N6.n6_sigM ζ (2M)` (Cohen's `σ` truncated at
`n < N`; the terms with `n ≥ N` vanish at `ζ`). This is the exact form of the unsigned sum
`Σ_{i<M}(−ζ; ζ)_i` that the text has only numerically; not formalised: its size `N/√2`
(the size of `σ(e(−1/N))`, a quantum modular form), hence `Δ_{−1} ~ −2wN^{3/2}e^{iπN/3}` and
`Δ_e = ±2NΨ(ζ)(1 + O(N^{−1/2}))` at even `N`, and the tables.
(Reduction for Observation M72 of v187; untagged, not a clause of the text.) -/
theorem n77_d9_Delta_sigma :
    (∀ {ζ : ℂ} {M : ℕ}, IsPrimitiveRoot ζ (2 * M) → 0 < M →
      ∑ i ∈ range M, qPochhammer (-ζ) ζ i = -n6_sigM ζ (2 * M) / 2) ∧
    (∀ {ζ : ℂ} {M : ℕ}, IsPrimitiveRoot ζ (2 * M) → 0 < M → ∀ k : ℤ,
      n75_e_Delta ζ M k =
        -2 * (-1) ^ ((M : ℤ) + k) * qPochhammer (-ζ) ζ (M - 1) * n6_sigM ζ (2 * M)) ∧
    ∀ {M : ℕ}, 0 < M → ∀ k : ℤ,
      n75_e_Delta (cexp (-(2 * Real.pi * I) / (2 * M))) M k =
        -2 * (-1) ^ ((M : ℤ) + k) * (Real.sqrt M : ℂ) *
          cexp (2 * Real.pi * I * (-((M : ℂ) - 1) / 8)) *
          n6_sigM (cexp (-(2 * Real.pi * I) / (2 * M))) (2 * M) := by
  have hD : ∀ {ζ : ℂ} {M : ℕ}, IsPrimitiveRoot ζ (2 * M) → 0 < M → ∀ k : ℤ,
      n75_e_Delta ζ M k =
        -2 * (-1) ^ ((M : ℤ) + k) * qPochhammer (-ζ) ζ (M - 1) * n6_sigM ζ (2 * M) := by
    intro ζ M hζ hM k
    rw [n75_e_Delta, n77_d9_sum_eq_neg_sigma hζ hM]
    ring
  refine ⟨fun hζ hM ↦ n77_d9_sum_eq_neg_sigma hζ hM, hD, fun {M} hM k ↦ ?_⟩
  have hζ : IsPrimitiveRoot (cexp (-(2 * Real.pi * I) / (2 * M))) (2 * M) := by
    have h := Complex.isPrimitiveRoot_exp (2 * M) (by omega)
    have h2 := h.inv
    rw [← Complex.exp_neg] at h2
    convert h2 using 2
    push_cast
    ring
  rw [hD hζ hM k]
  have hP : qPochhammer (-cexp (-(2 * Real.pi * I) / (2 * M))) (cexp (-(2 * Real.pi * I) / (2 * M)))
      (M - 1) = ∏ j ∈ range (M - 1), (1 + cexp (-(2 * Real.pi * I) / (2 * M)) ^ (j + 1)) := by
    unfold qPochhammer
    refine prod_congr rfl fun j _ ↦ ?_
    ring
  rw [hP, rk_P183c_value hM]
  ring

end MockTheta.N77
