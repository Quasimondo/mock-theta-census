module

public import MockTheta.N65DT110c
import Mathlib.Tactic

/-!
# v102 Theorem 110 (whole) and Lemma P81

Combines `MockTheta.N60.n60_theorem110` ((a) and the first statement of (b)) with the two
displayed formulas of (b) (`n65d_b1`, `n65d_b2`), part (c) term by term for every `k`
(`n65d_c_general`), the case `k = 2` with the kernel `𝒦_{2,ℓ}` (`n65d_k2`), the equivalence
with Observation M11 for `k = 2`, and the residues of the `k = 2` integrand (`n65d_residue`).
-/

@[expose] public section

open Complex Filter Topology Finset Metric QSeries.Analytic MockTheta.N60
open MockTheta.V152 (nN cN chiR extD)
open scoped Real

noncomputable section

namespace MockTheta.N65

variable {q : ℂ}

/-- **Lemma P81** of v102: for `|Q| < r < 1` and every `g` continuous on `|t| = r`,
`L[g] = −(Q)∞²·(1/2πi)∮_{|t|=r} θ(t²)/θ(t)²·g(t) dt`, where
`L[g] = Σ_{a,B≥1} Q^{aB}g_{a+B−1} − Σ_{a,B≤0} Q^{aB}g_{a+B−1}`.

Scope: over `ℂ`, `0 < |Q| < 1`; `g_s = (1/2πi)∮_{|t|=r} g(t)t^{−s−1}dt` (`n65d_coef`), which
for `g` holomorphic on `0 < |t| < 1` (the hypothesis of the text) are its Laurent coefficients,
so the statement is the text's for such `g` and holds more generally; Kronecker's identity is
`QSeries.AppellLerch.hasSum_kronecker` (via `n60g_kronecker`).
[formalises: v102 Lemma P81] -/
theorem n65d_lemmaP81 (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1) {g : ℂ → ℂ}
    (hg : ContinuousOn g (sphere 0 r)) :
    n65d_L q r g = -qPochhammerInf q q ^ 2 * ((2 * π * I)⁻¹ *
      ∮ t in C(0, r), n65d_kq q t * g t) :=
  n65d_P81 hq0 hqr hr hg

/-- **Theorem 110** of v102. (a) and the first statement of (b) as in `n60_theorem110`:
`u_j = (1/2πi)∮_{|t|=r} Φ_j(t) dt`, the poles and residues of `Φ_j`, and for a polynomial `p`
the residues of `Φ_p` and `Σ_κ p_κu_{−κ} = (1/2πi)∮ Φ_p dt`. (b) for `|Q| < r < 1`:
`(1/(Q)_c)Σ_{j≤c}(−1)ʲ[c; j]Q^{j(j−1)/2+(1−m)j}u_{j−c} =
½(Q)∞(Q^c/(Q)_c)L[t^{−c}(tQ^{−m}; Q)_m/(tQ^{c−m}; Q)∞]` for `c ≥ m ≥ 0`, and
`(1/(Q)_c)Σ_{j≤c}(−1)ʲ[c; j]Q^{j(j−1)/2+(1−m)j+j−c−1}u_{j−c−1} =
½(Q)∞(1/(Q)_c)L[t^{−c−1}(tQ^{1−m}; Q)_c/(t; Q)∞]`. (c) Term by term in the sums over the
tuples of v101 §1, `R_{k,ℓ} = ½(Q)∞Σ Q^{e₀+c}Π[…](1/(Q)_c)L[…]` and
`R^{(3)}_{k,ℓ} = −½(Q)∞Σ Q^{e₀′}Π[…](1/(Q)_c)L[…]`; for `k = 2` the series `𝒦_{2,ℓ}` converges
uniformly on the circle and `R_{2,ℓ} = ½(Q)∞L[𝒦_{2,ℓ}] =
−½(Q)∞³(1/2πi)∮ θ(t²)/θ(t)²𝒦_{2,ℓ}(t)dt`; so Observation M11 for `k = 2`
(`R_{2,ℓ} = T` with `T = −Q^{Q(a)}N_a^−`) is equivalent to the statement that this integral is
`T`; and the residue of the integrand at `t = Q^{n+1}` is `Q^{−n(n+1)}(Q)ₙH_n(2, ℓ; 0; 1/Q)`.

Scope: over `ℂ`, `0 < |Q| < 1`, `u_j = n60g_u` (the right side of Lemma P80), `θ = n60g_th`;
`L` is taken with the Laurent coefficients on the circle `|t| = r` (`n65d_L`), which for the
functions here (holomorphic on `|Q| < |t| < 1`) are the coefficients of the text; `R_{k,ℓ}`,
`R^{(3)}_{k,ℓ}` are the analytic sums of v101 §1 (`n65d_R`, `n65d_R3`, `k = K + 2`, each a `tsum`
over the tuples, with `0` for tuples with `c < 0`), and (c) for general `k` is the identity of
these `tsum`s term by term (their convergence, Theorem 141 of v145, is not used); the second
formula of (b) is proved for every `c, m ≥ 0`; `χ = [ℓ > 1]` (`= ℓ − 1` for `ℓ = 1, 2`). The
cone sum `−Q^{Q(a)}N_a^−` is not defined analytically here: the equivalence with M11 is stated
for an arbitrary value `T` (M11 itself is formalised over formal Laurent series in
`MockTheta.V152.observationM11`); residues are limits of `(t − t₀)·(integrand)`, and
`H_n(2, ℓ; 0; 1/Q)` is `n65d_H2 Q⁻¹ χ n` with the Gaussian binomials as quotients of
`(Q⁻¹; Q⁻¹)_N`.
[formalises: v102 Theorem 110] -/
theorem n65d_theorem110 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ((∀ r : ℝ, ‖q‖ < r → r < 1 → ∀ j : ℤ,
      n60g_u q j = (2 * π * I)⁻¹ * ∮ t in C(0, r), n60g_Phi q j t) ∧
    (∀ j : ℤ, MeromorphicOn (n60g_Phi q j) {0}ᶜ ∧
      ∀ t : ℂ, t ≠ 0 → (∀ k : ℤ, t ≠ q ^ k) → DifferentiableAt ℂ (n60g_Phi q j) t) ∧
    (∀ (j : ℤ) (n : ℕ),
      Tendsto (fun t ↦ (t - q ^ (n + 1)) * n60g_Phi q j t) (𝓝[≠] (q ^ (n + 1)))
        (𝓝 (q ^ (j * n) * q ^ (-((n : ℤ) * (n + 1))) * qPochhammer q q n)) ∧
      q ^ (j * n) * q ^ (-((n : ℤ) * (n + 1))) * qPochhammer q q n ≠ 0) ∧
    (∀ (j : ℤ) (m : ℕ), ∃ L : ℂ,
      Tendsto (fun t ↦ (t - (q ^ m)⁻¹) ^ 2 * n60g_Phi q j t) (𝓝[≠] ((q ^ m)⁻¹)) (𝓝 L)) ∧
    ∀ p : Polynomial ℂ,
      (∀ n : ℕ, Tendsto (fun t ↦ (t - q ^ (n + 1)) * n60g_Phip q p t) (𝓝[≠] (q ^ (n + 1)))
        (𝓝 (p.eval (q ^ n)⁻¹ * q ^ (-((n : ℤ) * (n + 1))) * qPochhammer q q n))) ∧
      ∀ r : ℝ, ‖q‖ < r → r < 1 →
        ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n60g_u q (-(i : ℤ)) =
          (2 * π * I)⁻¹ * ∮ t in C(0, r), n60g_Phip q p t) ∧
    (∀ r : ℝ, ‖q‖ < r → r < 1 →
      (∀ c m : ℕ, m ≤ c → n65d_S1 q c m =
        1 / 2 * qPochhammerInf q q * (q ^ c / qPochhammer q q c) * n65d_L q r (n65d_g1 q c m)) ∧
      (∀ c m : ℕ, n65d_S3 q c m =
        1 / 2 * qPochhammerInf q q * (qPochhammer q q c)⁻¹ * n65d_L q r (n65d_g3 q c m)) ∧
      (∀ K' ℓ : ℕ,
        n65d_R q K' ℓ = 1 / 2 * qPochhammerInf q q * ∑' d : Fin (K' + 1) → ℕ,
          q ^ (n65d_e0 ℓ 0 K' (extD d) + cN ℓ 0 (extD d) K') * n65d_P q ℓ 0 K' (extD d) *
            (if 0 ≤ cN ℓ 0 (extD d) K' then
              (qPochhammer q q (cN ℓ 0 (extD d) K').toNat)⁻¹ *
                n65d_L q r (n65d_g1 q (cN ℓ 0 (extD d) K').toNat (nN (extD d) K')) else 0) ∧
        n65d_R3 q K' ℓ = -(1 / 2 * qPochhammerInf q q * ∑' d : Fin (K' + 1) → ℕ,
          q ^ n65d_e0 ℓ 1 K' (extD d) * n65d_P q ℓ 1 K' (extD d) *
            (if 0 ≤ cN ℓ 1 (extD d) K' then
              (qPochhammer q q (cN ℓ 1 (extD d) K').toNat)⁻¹ *
                n65d_L q r (n65d_g3 q (cN ℓ 1 (extD d) K').toNat (nN (extD d) K')) else 0))) ∧
      ∀ ℓ : ℕ,
        ((∃ M : ℕ → ℝ, Summable M ∧ ∀ m : ℕ, ∀ t ∈ sphere (0 : ℂ) r,
          ‖n65d_Kt q (n65d_chi ℓ) m t‖ ≤ M m) ∧
        n65d_R q 0 ℓ = 1 / 2 * qPochhammerInf q q * n65d_L q r (n65d_K q (n65d_chi ℓ)) ∧
        1 / 2 * qPochhammerInf q q * n65d_L q r (n65d_K q (n65d_chi ℓ)) =
          -(1 / 2) * qPochhammerInf q q ^ 3 *
            ((2 * π * I)⁻¹ * ∮ t in C(0, r), n65d_kq q t * n65d_K q (n65d_chi ℓ) t)) ∧
        ∀ T : ℂ, n65d_R q 0 ℓ = T ↔ -(1 / 2) * qPochhammerInf q q ^ 3 *
          ((2 * π * I)⁻¹ * ∮ t in C(0, r), n65d_kq q t * n65d_K q (n65d_chi ℓ) t) = T) ∧
    ∀ χ n : ℕ,
      Tendsto (fun t ↦ (t - q ^ (n + 1)) *
          (-(1 / 2) * qPochhammerInf q q ^ 3 * (n65d_kq q t * n65d_K q χ t)))
        (𝓝[≠] (q ^ (n + 1)))
        (𝓝 (q ^ (-((n : ℤ) * (n + 1))) * qPochhammer q q n * n65d_H2 q⁻¹ χ n)) := by
  refine ⟨n60_theorem110 hq0 hq, fun r hqr hr ↦ ⟨fun c m hmc ↦ n65d_S1_eq hq0 hqr hr hmc,
    fun c m ↦ n65d_S3_eq hq0 hqr hr c m, fun K' ℓ ↦ n65d_c_general hq0 hqr hr K' ℓ,
    fun ℓ ↦ ⟨n65d_k2 hq0 hqr hr ℓ, fun T ↦ ?_⟩⟩, fun χ n ↦ n65d_residue hq0 hq χ n⟩
  obtain ⟨_, h1, h2⟩ := n65d_k2 hq0 hqr hr ℓ
  rw [h1, h2]

end MockTheta.N65
