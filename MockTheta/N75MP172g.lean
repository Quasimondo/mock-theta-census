module

public import MockTheta.N75MP172f
import Mathlib.Tactic

/-!
# v178 Lemma P172 (b), (c), and (d) up to a power of `t`

The combining statement of Lemma P172 (b), (c) for `D_r(k) = (−e^{−Ntk}q^{r+1}; q)_∞/(−q; q)_∞`
(`n75_m_D`), together with the fact that `D_r` is entire; (d) is proved in the weaker form
`n75_m_P172d`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ}

/-- **Lemma P172 (b), (c) of v178.** `D_r(k) = (−e^{−Ntk}q^{r+1}; q)_∞/(−q; q)_∞` is entire in
`k`; (b) `D_r(k) = 1/(−q)_{Nk+r}` for integers `k` with `Nk + r ≥ 0`, and
`D_r(k) = 2q^{−j(j−1)/2}(−q)_{j−1}` if `Nk + r = −j < 0`; (c) for `κ = Re k ≥ −J − ½`:
`|D_r(k)| ≤ (C/t^p)·exp((π²/6 − Re Li₂(e^{−U⁺−iΘ}))/(N²t))`, `U⁺ = max(N²tκ, 0)`,
`Θ = N²t|Im k|`.

Scope: `ζ` a primitive root of unity of even order `N = 2M`, `q = ζe^{−t}`, `0 ≤ r < N`;
in (c) `0 < t ≤ 1` and `π²/6 − Re Li₂(e^{−U−iΘ})` is `n75_R U Θ`. Hypotheses that differ: (c)
holds for all `Θ`, not only `Θ ≤ 2π`. Not formalised: (a) (done separately as `n75_j_P172a`),
and (d) as stated: `n75_m_P172d` proves, for `Θ ≤ 2π`,
`|D_r(−J − ½ + iτ)| ≤ C·(t^J/t^p)·(1 + |τ|)^J·e^{(πΘ/2−Θ²/4)/(N²t)}` with some `p` independent
of `J`, in place of `C·t^{J−1}·…`; this suffices for Theorem 181 (`n75_m_thm181`).
[formalises: v178 Lemma P172 (b and c)] -/
theorem n75_m_P172 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ t : ℝ, 0 < t → ∀ r : ℕ, Differentiable ℂ (n75_m_D M ζ t r)) ∧
    (∀ t : ℝ, 0 < t → ∀ (r : ℕ) (k : ℤ) (m : ℕ), 2 * (M : ℤ) * k + r = m →
      n75_m_D M ζ t r k = 1 / qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) m) ∧
    (∀ t : ℝ, 0 < t → ∀ (r : ℕ) (k : ℤ) (j : ℕ), 0 < j → 2 * (M : ℤ) * k + r = -(j : ℤ) →
      n75_m_D M ζ t r k = 2 * ((ζ * cexp (-(t : ℂ))) ^ (j * (j - 1) / 2))⁻¹ *
        qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) (j - 1)) ∧
    (∀ J : ℕ, ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r : ℕ, r < 2 * M →
      ∀ k : ℂ, -(J : ℝ) - 1 / 2 ≤ k.re →
      ‖n75_m_D M ζ t r k‖ ≤ C / t ^ p * Real.exp (n75_R (max ((2 * M : ℝ) ^ 2 * t * k.re) 0)
        ((2 * M : ℝ) ^ 2 * t * |k.im|) / ((2 * M : ℝ) ^ 2 * t))) :=
  ⟨fun _ ht r ↦ n75_m_D_diff hζ hM ht r,
    fun _ ht _ _ _ hk ↦ n75_m_D_nonneg hζ hM ht hk,
    fun _ ht _ _ _ hj hk ↦ n75_m_D_neg hζ hM ht hj hk,
    n75_m_P172c hζ hM⟩

end MockTheta.N75
