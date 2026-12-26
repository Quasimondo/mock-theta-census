module

public import MockTheta.N77C9M72
public import MockTheta.N77C9Odd
import Mathlib.Tactic

/-!
# v187 Observation M72: all clauses but the numerical ones

Combines `n77_h8_obsM72` (the value and size of `Ψ` at even order, `4Ψ°V_{±1}°` at odd order)
with `n77_c9_prod_rel35` (`4Ψ°V_e°` for `e = 3, 5`) and the even-order results of
`N77C9Delta.lean`, `N77C9M72.lean` (the size of `Δ_e` and of `Σ_{i<M}(−ζ; ζ)_i`).
-/

@[expose] public section

open Filter Topology Finset Complex
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.RK MockTheta.N75 MockTheta.N6

/-- **v187 Observation M72**. At `ζ = e(−1/N)`, `w = e^{iπ/4}`:
(1) the radial limit of `Ψ` at a primitive root of even order `N = 2M` is
`Ψ(ζ) = 2Σ_{i<M}(−1)^i(−ζ; ζ)_i`; (2) at even `N`, `Ψ(ζ) = −wN^{1/2}e^{iπN/3} + 2/3 + O(N^{−1/2})`;
(3) at odd `N = 2M + 1 ≥ 257`, `4Ψ°V_e° = −(−1)^{(e+1)/2}·2NΨ°·(1 + O(N^{−1/2}))` for
`e = −1, 1, 3, 5` (explicit constants `128, 130, 220, 230`); at even `N = 2M`:
(4) exactly `Δ_e = (−1)^{(e+1)/2}·2N·(Ψ(ζ) − R)` with `R = Σ_{k<M}Π_{j≤k}(−ζ^j/(1 + ζ^j))`
(`e = 2k + 1`); (5) `Δ₋₁ = −2wN^{3/2}e^{iπN/3} + O(N^{1/2})`; (6) `Δ_e = (−1)^{(e+1)/2}·2NΨ(ζ)·
(1 + O(N^{−1/2}))`; (7) `Σ_{i<M}(−ζ; ζ)_i = (N/√2)e(−N/48) + O(1)`, so the unsigned sum has size
`N/√2`, and Cohen's `σ(e(−1/N)) = −√2N·e(−N/48) + O(1)`.

Scope: `Ψ = n75_Psi`, `V_e° = rk_Vo ζ N k` (`e = 2k − 1`), `Δ_e = n75_e_Delta ζ M k`
(`e = 2k + 1`), `σ = N6.n6_sigM ζ (2M)`, `R = n77_c9_R M`. Stronger than the text: `O(N^{1/2})`
in (5) (the text: `1 + o(1)`), and (4) is exact. The asymptotic constants are not explicit except
in (3). Not formalised: the tables and the numerical checks (the values at `N = 40, …, 6402`,
"to 0.0004 at `N = 6400`; within 0.12 from `N = 40` on", the mean `0.99991 − 0.00042i` of
`Δ_e/(2NΨ)` over `N = 192, …, 238` and its oscillating part, the Richardson checks of `Ψ`).
[formalises: v187 Observation M72 (all but the tables and the numerical checks)] -/
theorem n77_c9_obsM72 :
    (∀ {M : ℕ} {ζ : ℂ}, IsPrimitiveRoot ζ (2 * M) → 0 < M →
      Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0)
        (𝓝 (2 * ∑ i ∈ range M, (-1) ^ i * qPochhammer (-ζ) ζ i))) ∧
    (∃ C : ℝ, ∀ M : ℕ, 0 < M →
      ‖2 * ∑ i ∈ range M, (-1) ^ i * qPochhammer (-cexp (-(2 * Real.pi * I / (2 * M : ℕ))))
          (cexp (-(2 * Real.pi * I / (2 * M : ℕ)))) i -
        (-cexp (Real.pi * I / 4) * ((√((2 * M : ℕ) : ℝ) : ℝ) : ℂ) *
          cexp (Real.pi * I * (2 * M : ℕ) / 3) + 2 / 3)‖ ≤ C / √((2 * M : ℕ) : ℝ)) ∧
    (∀ M : ℕ, 128 ≤ M →
      ‖4 * n75_Psi (n77_ll_zeta (2 * M + 1)) * rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 0 +
          2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ ≤
        128 / √((2 * M + 1 : ℕ) : ℝ) *
          ‖2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ ∧
      ‖4 * n75_Psi (n77_ll_zeta (2 * M + 1)) * rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 1 -
          2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ ≤
        130 / √((2 * M + 1 : ℕ) : ℝ) *
          ‖2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ ∧
      ‖4 * n75_Psi (n77_ll_zeta (2 * M + 1)) * rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 2 +
          2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ ≤
        220 / √((2 * M + 1 : ℕ) : ℝ) *
          ‖2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ ∧
      ‖4 * n75_Psi (n77_ll_zeta (2 * M + 1)) * rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 3 -
          2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ ≤
        230 / √((2 * M + 1 : ℕ) : ℝ) *
          ‖2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖) ∧
    (∀ M : ℕ, 0 < M → ∀ k : ℤ,
      n75_e_Delta (cexp (-(2 * π * I) / (2 * M))) M k =
        -(2 * (2 * M : ℕ)) * (-1) ^ k * (2 * ∑ i ∈ range M, (-1) ^ i *
          qPochhammer (-cexp (-(2 * π * I) / (2 * M))) (cexp (-(2 * π * I) / (2 * M))) i -
          n77_c9_R M)) ∧
    (∃ C : ℝ, ∀ M : ℕ, 0 < M →
      ‖n75_e_Delta (cexp (-(2 * π * I) / (2 * M))) M (-1) -
          (-2 * cexp (π * I / 4) * (((2 * M : ℕ) * √((2 * M : ℕ) : ℝ) : ℝ) : ℂ) *
            cexp (π * I * (2 * M : ℕ) / 3))‖ ≤ C * √((2 * M : ℕ) : ℝ)) ∧
    (∃ C : ℝ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∀ k : ℤ,
      ‖n75_e_Delta (cexp (-(2 * π * I) / (2 * M))) M k -
          (-1) ^ (k + 1) * (2 * (2 * M : ℕ)) * (2 * ∑ i ∈ range M, (-1) ^ i *
            qPochhammer (-cexp (-(2 * π * I) / (2 * M))) (cexp (-(2 * π * I) / (2 * M))) i)‖ ≤
        C / √((2 * M : ℕ) : ℝ) * ‖2 * ((2 * M : ℕ) : ℂ) * (2 * ∑ i ∈ range M, (-1) ^ i *
            qPochhammer (-cexp (-(2 * π * I) / (2 * M))) (cexp (-(2 * π * I) / (2 * M))) i)‖) ∧
    (∃ C : ℝ, ∀ M : ℕ, 0 < M →
      ‖∑ i ∈ range M,
          qPochhammer (-cexp (-(2 * π * I) / (2 * M))) (cexp (-(2 * π * I) / (2 * M))) i -
        (((2 * M : ℕ) / √2 : ℝ) : ℂ) * cexp (-(2 * π * I * (2 * M : ℕ) / 48))‖ ≤ C) ∧
    (∃ C : ℝ, ∀ M : ℕ, 0 < M →
      ‖n6_sigM (cexp (-(2 * π * I) / (2 * M))) (2 * M) +
        ((√2 * (2 * M : ℕ) : ℝ) : ℂ) * cexp (-(2 * π * I * (2 * M : ℕ) / 48))‖ ≤ C) := by
  obtain ⟨h1, h2, h3⟩ := n77_h8_obsM72
  refine ⟨h1, h2, fun M hM ↦ ⟨(h3 M hM).1, (h3 M hM).2, (n77_c9_prod_rel35 M hM).1,
    (n77_c9_prod_rel35 M hM).2⟩, fun M hM k ↦ n77_c9_Delta_eq hM k, n77_c9_Delta_m1,
    n77_c9_Delta_rel, n77_c9_A_size, n77_c9_sigma_size⟩

end MockTheta.N77
