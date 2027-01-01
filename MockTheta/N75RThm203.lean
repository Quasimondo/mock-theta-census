module

public import MockTheta.N75RLamC
import Mathlib.Tactic

/-!
# v193 Theorem 203 and Corollary 54: the whole-tag theorems
-/

@[expose] public section

open Filter Topology Finset Complex QSeries.Analytic
open scoped Real Nat ComplexConjugate

noncomputable section

namespace MockTheta.N75

/-- **Theorem 203** of v193 (whole). For `ζ = e(−h/N)`, `N, h ≥ 1`, `y = N/h`: the series of `Λ`
converges and the radial limit satisfies `Ψ(ζ)ζ^{1/24} = −2e^{iπ/4}(y/3)^{1/2}𝒢(N, h) + Λ(y)`;
at `e(h/N)` the limit is the complex conjugate. `Λ` is analytic on `y > 0`, and
`Λ(y) ~ (2/π)Σ_m (2m − 1)!!L_{2m+1}(3i/(2πy))^m` with remainder `O(y^{−J})` after `J` terms;
the first three terms are `2/3 + (5πi/54)y^{−1} − (17π²/432)y^{−2}`.

Scope: `Ψ = n75_Psi`, `𝒢 = n75_calG`, `Λ = n75_Lam`, `e^{w²}erfc(w) = erfcx w`;
`L_{2m+1} = n75_r_Lc m` is the limit of the partial sums of `Σ_{k≥1} sin(πk/3)/k^{2m+1}`, the
`m`-th term is `n75_r_lamCoef m y`. "Analytic" is `AnalyticAt ℝ` at each `y > 0` (via a holomorphic
extension to a disc around `y`); the remainder bound is stated for `y ≥ 1`
(`n75_r_Lam_expansion_pos`: for all `y > 0` when `J ≥ 1`). The conjugate roots are stated as
the conjugate of the limit at `e(−h/N)`, with `t ↦ ζ̄e^{−t}`.
[formalises: v193 Theorem 203] -/
theorem n75_r_thm203 :
    (∀ N h : ℕ, 0 < N → 0 < h →
      ((∃ L, Tendsto (fun K ↦ ∑ k ∈ range K, n75_sk k * erfcx (n75_wk ((N : ℝ) / h) k)) atTop
        (𝓝 L)) ∧
      Tendsto (fun t : ℝ ↦ n75_Psi (cexp (-(2 * π * I * h / N)) * (Real.exp (-t) : ℂ)))
        (𝓝[>] 0)
        (𝓝 ((-2 * cexp (π * I / 4) * ((√((N : ℝ) / h / 3) : ℝ) : ℂ) * n75_calG N h +
          n75_Lam ((N : ℝ) / h)) / cexp (-(2 * π * I * h / (24 * N)))))) ∧
      Tendsto (fun t : ℝ ↦ n75_Psi (cexp (2 * π * I * h / N) * (Real.exp (-t) : ℂ))) (𝓝[>] 0)
        (𝓝 (conj ((-2 * cexp (π * I / 4) * ((√((N : ℝ) / h / 3) : ℝ) : ℂ) * n75_calG N h +
          n75_Lam ((N : ℝ) / h)) / cexp (-(2 * π * I * h / (24 * N))))))) ∧
    (∀ y : ℝ, 0 < y → AnalyticAt ℝ n75_Lam y) ∧
    (∀ m : ℕ, Tendsto (fun K ↦ ∑ k ∈ range K, n75_sk k / ((k : ℂ) + 1) ^ (2 * m + 1)) atTop
      (𝓝 (n75_r_Lc m))) ∧
    (∀ J : ℕ, ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
      ‖n75_Lam y - ∑ m ∈ range J, n75_r_lamCoef m y‖ ≤ C / y ^ J) ∧
    (∀ y : ℝ, 0 < y → n75_r_lamCoef 0 y = 2 / 3 ∧ n75_r_lamCoef 1 y = 5 * π * I / 54 / y ∧
      n75_r_lamCoef 2 y = -(17 * π ^ 2 / 432) / y ^ 2) :=
  ⟨fun _ _ hN hh ↦ ⟨n75_thm203 hN hh, n75_r_thm203_conj hN hh⟩,
    fun _ hy ↦ n75_r_Lam_analyticAt hy, n75_r_Lc_tendsto, n75_r_Lam_expansion,
    fun y hy ↦ ⟨n75_r_lamCoef_zero y, n75_r_lamCoef_one hy, n75_r_lamCoef_two hy⟩⟩

/-- **Corollary 54 (a)** of v193 (whole): `𝒢(N, 1) = (√3/6)e(N/6)(2 + (−1)^N)`, the radial limit
`Ψ(e(−1/N))e(−1/(24N)) = −(1/3)(2 + (−1)^N)e^{iπ/4}N^{1/2}e^{iπN/3} + Λ(N)`, and
`Ψ(e(−1/N))e(−1/(24N)) = −(1/3)(2 + (−1)^N)e^{iπ/4}N^{1/2}e^{iπN/3} + 2/3 + (5πi/54)N^{−1}
+ O(N^{−2})` with a constant uniform in `N ≥ 1`.

Scope: as `n75_r_thm203` with `h = 1`; `O(N^{−2})` as an explicit bound `C/N²`, for any `X`
that is the radial limit (it exists by `n75_cor54a`).
[formalises: v193 Corollary 54 (a)] -/
theorem n75_r_cor54a :
    (∀ N : ℕ, 0 < N →
      n75_calG N 1 = ((√3 / 6 : ℝ) : ℂ) * cexp (π * I * N / 3) * (2 + (-1) ^ N) ∧
      Tendsto (fun t : ℝ ↦ n75_Psi (cexp (-(2 * π * I / N)) * cexp (-(t : ℂ)))) (𝓝[>] 0)
        (𝓝 ((-(1 / 3) * (2 + (-1) ^ N) * cexp (π * I / 4) * ((√(N : ℝ) : ℝ) : ℂ) *
          cexp (π * I * N / 3) + n75_Lam N) / cexp (-(2 * π * I / (24 * N)))))) ∧
    ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ X : ℂ,
      Tendsto (fun t : ℝ ↦ n75_Psi (cexp (-(2 * π * I / N)) * cexp (-(t : ℂ)))) (𝓝[>] 0)
        (𝓝 X) →
      ‖X * cexp (-(2 * π * I / (24 * N))) -
          (-(1 / 3) * (2 + (-1) ^ N) * cexp (π * I / 4) * ((√(N : ℝ) : ℝ) : ℂ) *
            cexp (π * I * N / 3)) - 2 / 3 - 5 * π * I / 54 / N‖ ≤ C / (N : ℝ) ^ 2 :=
  ⟨fun _ hN ↦ n75_cor54a hN, n75_r_cor54a_expansion⟩

/-- **Corollary 54** of v193 (whole): (a) as `n75_r_cor54a`; (b) for `N = 2M`,
`Σ_{i<M}(−1)^i(−ζ; ζ)_i = ½ζ^{−1/24}[−e^{iπ/4}N^{1/2}e^{iπN/3} + Λ(N)]`; (c) for `N` odd,
`Σ_{i<N}(−1)^i(−ζ; ζ)_i = (3/2)ζ^{−1/24}[−(1/3)e^{iπ/4}N^{1/2}e^{iπN/3} + Λ(N)]`, `ζ = e(−1/N)`.

Scope: as `n75_r_cor54a`, `n75_cor54b`, `n75_cor54c` (the latter two from Theorems 199, 200 of
v191, formalised); `ζ^{−1/24} = e(1/(24N))`.
[formalises: v193 Corollary 54] -/
theorem n75_r_cor54 :
    ((∀ N : ℕ, 0 < N →
      n75_calG N 1 = ((√3 / 6 : ℝ) : ℂ) * cexp (π * I * N / 3) * (2 + (-1) ^ N) ∧
      Tendsto (fun t : ℝ ↦ n75_Psi (cexp (-(2 * π * I / N)) * cexp (-(t : ℂ)))) (𝓝[>] 0)
        (𝓝 ((-(1 / 3) * (2 + (-1) ^ N) * cexp (π * I / 4) * ((√(N : ℝ) : ℝ) : ℂ) *
          cexp (π * I * N / 3) + n75_Lam N) / cexp (-(2 * π * I / (24 * N)))))) ∧
    ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ X : ℂ,
      Tendsto (fun t : ℝ ↦ n75_Psi (cexp (-(2 * π * I / N)) * cexp (-(t : ℂ)))) (𝓝[>] 0)
        (𝓝 X) →
      ‖X * cexp (-(2 * π * I / (24 * N))) -
          (-(1 / 3) * (2 + (-1) ^ N) * cexp (π * I / 4) * ((√(N : ℝ) : ℝ) : ℂ) *
            cexp (π * I * N / 3)) - 2 / 3 - 5 * π * I / 54 / N‖ ≤ C / (N : ℝ) ^ 2) ∧
    (∀ M : ℕ, 0 < M →
      ∑ i ∈ range M, (-1) ^ i *
        qPochhammer (-cexp (-(2 * π * I / (2 * M : ℕ)))) (cexp (-(2 * π * I / (2 * M : ℕ)))) i =
      1 / 2 * cexp (2 * π * I / (24 * (2 * M : ℕ))) *
        (-cexp (π * I / 4) * ((√((2 * M : ℕ) : ℝ) : ℝ) : ℂ) * cexp (π * I * (2 * M : ℕ) / 3) +
          n75_Lam (2 * M : ℕ))) ∧
    (∀ N : ℕ, Odd N →
      ∑ i ∈ range N, (-1) ^ i *
        qPochhammer (-cexp (-(2 * π * I / N))) (cexp (-(2 * π * I / N))) i =
      3 / 2 * cexp (2 * π * I / (24 * N)) *
        (-(1 / 3) * cexp (π * I / 4) * ((√(N : ℝ) : ℝ) : ℂ) * cexp (π * I * N / 3) +
          n75_Lam N)) :=
  ⟨n75_r_cor54a, fun _ hM ↦ n75_cor54b hM, fun _ hN ↦ n75_cor54c hN⟩

end MockTheta.N75
